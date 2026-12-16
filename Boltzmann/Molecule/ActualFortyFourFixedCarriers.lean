module

public import Boltzmann.Molecule.ActualFourComponentFullCarriers
public import Boltzmann.Molecule.FixedEndMarkEndpoints
public import Boltzmann.Molecule.Definition73FixedPhaseFiber
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The actual whole-{44} fixed carrier after marking the two free ends


Locked Definition8.11(5), printed71, and Proposition9.3(3), printed78/83.
Degree four at BOTH exhaustive original atoms rules out every fixed port.
Nonempty-end arity then rules out every original fixed edge. Fullness is
proved, not added. Empty edges are retained and need not be absent.
Marking the two distinct original edges therefore leaves exactly those
two fixed coordinates. Their ordered native chart reads the same labels
and preserves ordinary volume with scalar one in every dimension.

This is a carrier/volume theorem. Admissibility of the selected free ends,
the marked {33A} shape, singular-source disintegration and the inner
estimate are separate. No arbitrary singular fiber is inferred here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFortyFourFixedCarriers

open Classical MeasureTheory

noncomputable section

/-- Original whole-{44} shape proves fullness, retaining empty edges. -/
theorem full_of_whole_shape (M : RawIncidence) (path : M.LinePathWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (shape : M.PieceIsFortyFour Finset.univ Finset.univ) : M.IsFull := by
  obtain ⟨first, last, _different, atoms, _bond, firstDegree, lastDegree⟩ := shape
  have degree (atom : M.Atom) : M.pieceDegree Finset.univ Finset.univ atom = 4 := by
    have member : atom ∈ ({first, last} : Finset M.Atom) := by
      rw [← atoms]
      exact Finset.mem_univ atom
    simp only [Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with rfl | rfl
    · exact firstDegree
    · exact lastDegree
  have noFixedPorts (atom : M.Atom) :
      M.fixedPiecePortsAt Finset.univ Finset.univ atom = ∅ := by
    apply Finset.card_eq_zero.mp
    have balance := M.pieceDegree_add_card_fixedPiecePortsAt top bottom
      Finset.univ Finset.univ atom
    have four := degree atom
    omega
  apply M.isFull_iff_no_fixedEnd.mpr
  intro edge fixed
  have arity := path.nonemptyEndArity edge .fixed fixed
  obtain ⟨port, member⟩ := Finset.card_pos.mp
    (by omega : 0 < (M.portsOfEdge edge).card)
  have edgeRead := (M.mem_portsOfEdge edge port).mp member
  have fixedPort : port ∈ M.fixedPiecePortsAt Finset.univ Finset.univ (M.portAtom port) := by
    rw [M.mem_fixedPiecePortsAt,
      M.piecePortForm_of_inside (M.segmentIntact_univ _) (M.segmentIntact_univ _)]
    exact ⟨rfl, by rw [edgeRead]; exact fixed⟩
  rw [noFixedPorts] at fixedPort
  exact Finset.notMem_empty port fixedPort

/-- Every fixed edge after marking is exactly a selected original label. -/
theorem marked_fixed_iff (M : RawIncidence) (path : M.LinePathWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (shape : M.PieceIsFortyFour Finset.univ Finset.univ)
    (first last edge : M.Edge) :
    edge ∈ (M.withFixedEndMarks {first, last}).fixedEndEdges ↔
      edge = first ∨ edge = last := by
  have noFixed := M.isFull_iff_no_fixedEnd.mp (full_of_whole_shape M path top bottom shape)
  refine ((M.withFixedEndMarks {first, last}).mem_fixedEndEdges edge).trans ?_
  change (if edge ∈ ({first, last} : Finset M.Edge) then
    EdgeForm.nonemptyEnd EndStatus.fixed else M.edgeForm edge) = .nonemptyEnd .fixed ↔ _
  by_cases member : edge ∈ ({first, last} : Finset M.Edge)
  · have selected : edge = first ∨ edge = last := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using member
    simp [member, selected]
  · have notSelected : ¬ (edge = first ∨ edge = last) := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using member
    simp [member, noFixed edge, notSelected]

private def fixedSlotEquiv (M : RawIncidence) (path : M.LinePathWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (shape : M.PieceIsFortyFour Finset.univ Finset.univ)
    (first last : M.Edge) (different : first ≠ last) :
    Fin 2 ≃ Definition73FixedEdge (M.withFixedEndMarks {first, last}) := by
  let left : Definition73FixedEdge (M.withFixedEndMarks {first, last}) :=
    ⟨first, (marked_fixed_iff M path top bottom shape first last first).mpr (Or.inl rfl)⟩
  let right : Definition73FixedEdge (M.withFixedEndMarks {first, last}) :=
    ⟨last, (marked_fixed_iff M path top bottom shape first last last).mpr (Or.inr rfl)⟩
  have distinct : left ≠ right := fun equal => different (congrArg Subtype.val equal)
  exact Equiv.ofBijective (fun slot : Fin 2 => if slot = 0 then left else right)
    ⟨by intro a b equal; fin_cases a <;> fin_cases b <;> simp_all,
      by
      intro edge
      rcases (marked_fixed_iff M path top bottom shape first last edge.val).mp edge.property with
        leftEqual | rightEqual
      · exact ⟨0, by simpa only [ite_true] using (Subtype.ext leftEqual.symm : left = edge)⟩
      · exact ⟨1, by simpa only [show (1 : Fin 2) ≠ 0 from by decide, ite_false]
          using (Subtype.ext rightEqual.symm : right = edge)⟩⟩

/-- The exact marked ALL-fixed configuration is the ordered original pair. -/
def fixedPairChart (M : RawIncidence) (path : M.LinePathWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (shape : M.PieceIsFortyFour Finset.univ Finset.univ)
    (first last : M.Edge) (different : first ≠ last) (d : ℕ) :
    Definition73FixedPhaseConfiguration d (M.withFixedEndMarks {first, last}) ≃ᵐ
      PhasePoint d × PhasePoint d :=
  (MeasurableEquiv.piCongrLeft
    (fun _ : Definition73FixedEdge (M.withFixedEndMarks {first, last}) => PhasePoint d)
    (fixedSlotEquiv M path top bottom shape first last different)).symm.trans
      (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => PhasePoint d))

/-- Reading the chart recovers the two literal original edge phases. -/
theorem fixedPairChart_restrict (M : RawIncidence) (path : M.LinePathWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (shape : M.PieceIsFortyFour Finset.univ Finset.univ)
    (first last : M.Edge) (different : first ≠ last) (d : ℕ)
    (phases : Definition73AllEdgePhaseConfiguration d M) :
    fixedPairChart M path top bottom shape first last different d
      (definition73RestrictFixedPhase d (M.withFixedEndMarks {first, last}) phases) =
      (phases first, phases last) := rfl

/-- Native marked boundary volume is EXACT ordinary phase-pair volume. -/
theorem measurePreserving_fixedPairChart (M : RawIncidence) (path : M.LinePathWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (shape : M.PieceIsFortyFour Finset.univ Finset.univ)
    (first last : M.Edge) (different : first ≠ last) (d : ℕ) :
    MeasurePreserving (fixedPairChart M path top bottom shape first last different d)
      (volume : Measure (Definition73FixedPhaseConfiguration d (M.withFixedEndMarks {first, last})))
      ((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  have reindex := (volume_measurePreserving_piCongrLeft
    (fun _ : Definition73FixedEdge (M.withFixedEndMarks {first, last}) => PhasePoint d)
    (fixedSlotEquiv M path top bottom shape first last different)).symm
      (MeasurableEquiv.piCongrLeft
        (fun _ : Definition73FixedEdge (M.withFixedEndMarks {first, last}) => PhasePoint d)
        (fixedSlotEquiv M path top bottom shape first last different))
  exact (volume_preserving_piFinTwo (fun _ : Fin 2 => PhasePoint d)).comp reindex

end

end Boltzmann.Molecule.ActualFortyFourFixedCarriers
