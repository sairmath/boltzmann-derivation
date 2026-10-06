module

public import Boltzmann.Molecule.Section14OriginalTreeCoordinates
public import Boltzmann.Molecule.Definition73FixedTopContactSupport
public import Boltzmann.Estimates.Section14MaxwellianBalance

/-!
# Equation (14.9) at every original tree top input

The actual chart in (14.7) separates exactly the fixed root and one free
top per original atom. Every-input backward contact support and literal
top readback supply local energy on that same fiber. The existing whole-
end telescope then gives the paper's energy decomposition at EVERY root
and free-top tuple, without restricting an ambient almost-everywhere law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory RetainedFixedTopDisintegration
open RegularJointBackwardAssembly BackwardRawTopReadback
open scoped BigOperators

noncomputable section

private theorem split_top_energy {M : RawIncidence} {d : ℕ}
    (path : M.LinePathWellFormed) (fixedCard : Fintype.card (FixedTopEdge M) = 1)
    (index : M.Atom ≃ ComplementTopLine path) (z : PhasePoint d)
    (free : M.Atom → PhasePoint d) :
    let top := (topSplit path).symm ((fun _ => z),
      MeasurableEquiv.piCongrLeft (fun _ : ComplementTopLine path => PhasePoint d) index free)
    (∑ edge ∈ M.topEndEdges, ‖(top (M.lineOfEdge edge)).2‖ ^ 2) =
      ‖z.2‖ ^ 2 + ∑ atom : M.Atom, ‖(free atom).2‖ ^ 2 := by
  dsimp only
  let other := MeasurableEquiv.piCongrLeft
    (fun _ : ComplementTopLine path => PhasePoint d) index free
  let top := (topSplit path).symm ((fun _ => z), other)
  have readers := (topSplit path).apply_symm_apply ((fun _ => z), other)
  rw [topSplit_apply] at readers
  have fixedRead (line : FixedTopLine path) : top line.1 = z := by
    have atLine := congrFun (congrArg Prod.fst readers)
      ⟨path.lineEnds.topEndOf line.1, line.2⟩
    simpa only [path.lineEnds.lineOfEdge_topEndOf] using atLine
  have otherRead (line : ComplementTopLine path) : top line.1 = other line :=
    congrFun (congrArg Prod.snd readers) line
  have fixedLineCard : Fintype.card (FixedTopLine path) = 1 :=
    (Fintype.card_congr (fixedTopLineEquiv path)).trans fixedCard
  have fixedSum : (∑ line : FixedTopLine path, ‖(top line.1).2‖ ^ 2) = ‖z.2‖ ^ 2 := by
    simp only [fixedRead, Finset.sum_const, Finset.card_univ, fixedLineCard, one_smul]
  have freeSum : (∑ line : ComplementTopLine path, ‖(top line.1).2‖ ^ 2) =
      ∑ atom : M.Atom, ‖(free atom).2‖ ^ 2 := by
    simp only [otherRead]
    rw [← index.sum_comp (fun line => ‖(other line).2‖ ^ 2)]
    congr 1
    funext atom
    dsimp only [other]
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
  have partition := Fintype.sum_subtype_add_sum_subtype
    (fun line : M.Line => (path.lineEnds.topEndOf line).1 ∈ M.fixedEndEdges)
    (fun line => ‖(top line).2‖ ^ 2)
  have endSum : (∑ edge ∈ M.topEndEdges, ‖(top (M.lineOfEdge edge)).2‖ ^ 2) =
      ∑ line : M.Line, ‖(top line).2‖ ^ 2 := by
    letI : Fintype M.TopEnd := Finset.fintypeCoeSort M.topEndEdges
    have reindex := path.lineEnds.lineEquivTopEnd.symm.sum_comp
      (fun line => ‖(top line).2‖ ^ 2)
    have coeSum : (∑ edge : M.TopEnd, ‖(top (M.lineOfEdge edge.1)).2‖ ^ 2) =
        ∑ edge ∈ M.topEndEdges, ‖(top (M.lineOfEdge edge)).2‖ ^ 2 :=
      by
        change (∑ edge : ↥M.topEndEdges, ‖(top (M.lineOfEdge edge.1)).2‖ ^ 2) = _
        exact Finset.sum_coe_sort M.topEndEdges (fun edge => ‖(top (M.lineOfEdge edge)).2‖ ^ 2)
    exact coeSum.symm.trans reindex
  exact endSum.trans (partition.symm.trans (congrArg₂ (· + ·) fixedSum freeSum))

namespace LabeledMolecule

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)
  (allDescendants : M.data.incidence.descendantsOf
    (M.section14RootAtom uniqueRoot connected hasAtom) = Finset.univ)
  (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)

/-- The original complete top tuple assembled from the fixed root and
exactly one free phase per original tree atom. -/
def section14OriginalTreeTopInput {d : ℕ} (z : PhasePoint d)
    (free : M.data.incidence.Atom → PhasePoint d) :
    Definition73LinePhaseConfiguration d
      (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence :=
  (topSplit (M.section14RootBoundary uniqueRoot connected hasAtom).wellFormed.linePathWellFormed).symm
    ((fun _ => z), M.section14OriginalTreeFreeTopPhaseEquiv
      uniqueRoot connected hasAtom allDescendants rhoZero d free)

/-- The actual full top energy is exactly the root energy plus one free
top energy for each original atom; no top coordinate is omitted. -/
theorem section14OriginalTreeTopInput_energy {d : ℕ} (z : PhasePoint d)
    (free : M.data.incidence.Atom → PhasePoint d) :
    let B := M.section14RootBoundary uniqueRoot connected hasAtom
    let top := M.section14OriginalTreeTopInput uniqueRoot connected hasAtom allDescendants rhoZero z free
    (∑ edge ∈ B.data.incidence.topEndEdges, ‖(top (B.data.incidence.lineOfEdge edge)).2‖ ^ 2) =
      ‖z.2‖ ^ 2 + ∑ atom : M.data.incidence.Atom, ‖(free atom).2‖ ^ 2 := by
  let B := M.section14RootBoundary uniqueRoot connected hasAtom
  let original := M.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine uniqueRoot)
  let root : FixedTopEdge B.data.incidence :=
    ⟨⟨original.1, (M.section14RootBoundary_isEndOnSide_iff
      uniqueRoot connected hasAtom .top original.1).mpr original.2⟩,
      (B.data.incidence.mem_fixedEndEdges _).mpr
        ((M.section14RootBoundary_fixed_iff uniqueRoot connected hasAtom original.1).mpr rfl)⟩
  letI : Unique (FixedTopEdge B.data.incidence) :=
    { default := root
      uniq := by
        intro edge
        apply Subtype.ext
        apply Subtype.ext
        exact (M.section14RootBoundary_fixed_iff uniqueRoot connected hasAtom edge.1.1).mp
          ((B.data.incidence.mem_fixedEndEdges _).mp edge.2) }
  exact split_top_energy B.wellFormed.linePathWellFormed Fintype.card_unique
    (M.section14OriginalTreeFreeTopLineEquiv uniqueRoot connected hasAtom allDescendants rhoZero) z free

/-- At EACH supplied root and free-top tuple, the actual backward raw
fiber has bottom energy equal to the literal root-plus-free-top energy.
The support and conservation facts are produced from the existing kernel. -/
theorem section14_ae_backward_originalTree_energy {d : ℕ}
    (schedule : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomLinearization)
    (presentations : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positiveEpsilon : 0 < epsilon) (z : PhasePoint d)
    (free : M.data.incidence.Atom → PhasePoint d) :
    let B := M.section14RootBoundary uniqueRoot connected hasAtom
    ∀ᵐ state ∂backwardRegularStateKernel schedule B.wellFormed.linePathWellFormed presentations epsilon
      (M.section14OriginalTreeTopInput uniqueRoot connected hasAtom allDescendants rhoZero z free),
      (∑ edge ∈ B.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) =
        ‖z.2‖ ^ 2 + ∑ atom : M.data.incidence.Atom, ‖(free atom).2‖ ^ 2 := by
  dsimp only
  let B := M.section14RootBoundary uniqueRoot connected hasAtom
  let path := B.wellFormed.linePathWellFormed
  let top := M.section14OriginalTreeTopInput uniqueRoot connected hasAtom allDescendants rhoZero z free
  filter_upwards [FixedTopContactSupport.backwardRegularStateKernel_ae_contact
    schedule path presentations positiveEpsilon top,
    backwardRegularStateKernel_ae_originalTop schedule path presentations epsilon top] with state contact readback
  have energy := ActualWholeEndEnergyBalance.sum_topEnd_energy_eq_sum_bottomEnd_energy
    B.data.incidence path presentations (fun edge => (state.1 edge).2)
    (fun atom => ActualRegularLocalEnergy.local_energy_eq_of_regularContact
      (presentations atom) epsilon state (contact atom))
  have atEnd (edge : B.data.incidence.TopEnd) : state.1 edge.1 = top (B.data.incidence.lineOfEdge edge.1) := by
    have atLine := congrFun readback (B.data.incidence.lineOfEdge edge.1)
    change state.1 (path.lineEnds.topEndOf (B.data.incidence.lineOfEdge edge.1)).1 = _ at atLine
    rw [path.lineEnds.topEndOf_lineOfEdge] at atLine
    exact atLine
  calc
    _ = ∑ edge ∈ B.data.incidence.topEndEdges, ‖(state.1 edge).2‖ ^ 2 := energy.symm
    _ = ∑ edge ∈ B.data.incidence.topEndEdges, ‖(top (B.data.incidence.lineOfEdge edge)).2‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro edge member
      rw [atEnd ⟨edge, member⟩]
    _ = _ := M.section14OriginalTreeTopInput_energy uniqueRoot connected hasAtom allDescendants rhoZero z free

/-- Equation (14.9) with the ACTUAL fixed root and atom-indexed free top
phases, under every original backward fiber. -/
theorem section14_ae_backward_originalTree_equation149 {d L : ℕ} (positiveLayers : 0 < L)
    (schedule : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomLinearization)
    (presentations : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positiveEpsilon : 0 < epsilon) (beta : ℝ) (previous : ℕ) (z : PhasePoint d)
    (free : M.data.incidence.Atom → PhasePoint d) :
    let B := M.section14RootBoundary uniqueRoot connected hasAtom
    ∀ᵐ state ∂backwardRegularStateKernel schedule B.wellFormed.linePathWellFormed presentations epsilon
      (M.section14OriginalTreeTopInput uniqueRoot connected hasAtom allDescendants rhoZero z free),
      Boltzmann.layerBeta L beta previous *
          (∑ edge ∈ B.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) =
        section14IntermediateBeta L beta previous * ‖z.2‖ ^ 2 +
          beta / (40 * L) * (∑ edge ∈ B.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) +
          section14IntermediateBeta L beta previous *
            ∑ atom : M.data.incidence.Atom, ‖(free atom).2‖ ^ 2 := by
  filter_upwards [M.section14_ae_backward_originalTree_energy uniqueRoot connected hasAtom
    allDescendants rhoZero schedule presentations positiveEpsilon z free] with state energy
  rw [section14IntermediateBeta_eq_previous_sub positiveLayers]
  rw [energy]
  ring

end LabeledMolecule

end

end Boltzmann.Molecule
