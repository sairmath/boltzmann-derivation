module

public import Boltzmann.Molecule.Core
public import Boltzmann.Molecule.Definition73EdgeOutputDecomposition
public import Boltzmann.Molecule.Definition73FixedPhaseFiber
public import Boltzmann.Molecule.Definition73SharedBondReadAfterWrite
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Native original incoming mixed fixed-boundary pair



Locked arXiv:2408.07818v3, Definition 7.3, printed pages 64--65,
and Proposition 9.3(1), complete printed pages 78--79.

The ORIGINAL fixed labels are exactly F.top0 and G.bottom1. The ordered
phase chart reads those literal labels and preserves native ALL-fixed
volume with scalar one. Their distinctness follows from the fixed
nonempty top-end incidence and the impossibility of a bottom-side
incidence at that same end; no distinctness or cardinality premise is
supplied.

The intended incoming mixed O geometry motivates the file name but no
atom kind, bond, exhaustiveness, no-empty, radius or dimension hypothesis
is needed for this boundary-only result. In particular, G.bottom1 is not
retagged or replaced by G.top1. There is no source identity, physical
fiber claim, or ambient-AE input restriction here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.IncomingOMixedFixedPairVolume

open Classical MeasureTheory

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (F G : data.incidence.Atom)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (fixed_shape : ∀ edge : data.incidence.Edge,
    edge ∈ data.incidence.fixedEndEdges ↔
      edge = (presentations F).topEdgeAtSlot 0 ∨
      edge = (presentations G).bottomEdgeAtSlot 1)

private def fixedSlotEquiv : Fin 2 ≃ Definition73FixedEdge data.incidence := by
  let first : Definition73FixedEdge data.incidence :=
    ⟨(presentations F).topEdgeAtSlot 0, (fixed_shape _).mpr (Or.inl rfl)⟩
  let second : Definition73FixedEdge data.incidence :=
    ⟨(presentations G).bottomEdgeAtSlot 1, (fixed_shape _).mpr (Or.inr rfl)⟩
  have distinct : first ≠ second := by
    intro equal
    have same : first.val = second.val := congrArg Subtype.val equal
    have form := (data.incidence.mem_fixedEndEdges first.val).mp first.property
    have endMember := (data.incidence.mem_endEdges first.val).mpr (Or.inr (Or.inl form))
    have top : data.incidence.IsTopEnd first.val := by
      exact (data.incidence.isTopEnd_iff _).mpr
        ⟨endMember, Or.inr ⟨(presentations F).topPortAtSlot 0,
          (data.incidence.mem_portsOfEdge _ _).mpr rfl,
          ((data.incidence.mem_topPortsAt F _).mp
            ((presentations F).topPortAtSlot_mem 0)).2⟩⟩
    have nonempty : data.incidence.edgeForm first.val ≠ .emptyEnd := by
      rw [form]
      simp
    have incidence := (presentations G).bottomEdgeAtSlot_incidence (1 : Fin 2)
    change data.incidence.EdgeAtAtomOnSide G .bottom second.val at incidence
    rw [← same] at incidence
    exact wellFormed.linePathWellFormed.not_edgeAtAtomOnSide_bottom_of_topEnd
      top nonempty G incidence
  exact Equiv.ofBijective (fun slot : Fin 2 => if slot = 0 then first else second)
    ⟨by
      intro left right equal
      fin_cases left <;> fin_cases right <;> simp_all,
      by
      intro edge
      rcases (fixed_shape edge.val).mp edge.property with left | right
      · exact ⟨0, by simpa only [ite_true] using (Subtype.ext left.symm : first = edge)⟩
      · exact ⟨1, by simpa only [show (1 : Fin 2) ≠ 0 from by decide, ite_false]
          using (Subtype.ext right.symm : second = edge)⟩⟩

/-- Exact ordered coordinates on the ORIGINAL mixed ALL-fixed carrier. -/
def fixedPairChart (d : ℕ) :
    Definition73FixedPhaseConfiguration d data.incidence ≃ᵐ PhasePoint d × PhasePoint d :=
  (MeasurableEquiv.piCongrLeft
    (fun _ : Definition73FixedEdge data.incidence => PhasePoint d)
    (fixedSlotEquiv data wellFormed F G presentations fixed_shape)).symm.trans
      (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => PhasePoint d))

/-- The first coordinate is F.top0 and the second is G.bottom1. -/
theorem fixedPairChart_apply (d : ℕ)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence) :
    fixedPairChart data wellFormed F G presentations fixed_shape d fixed =
      (fixed ⟨(presentations F).topEdgeAtSlot 0, (fixed_shape _).mpr (Or.inl rfl)⟩,
        fixed ⟨(presentations G).bottomEdgeAtSlot 1, (fixed_shape _).mpr (Or.inr rfl)⟩) := rfl

/-- Restriction of original phases gives the same two literal edge reads. -/
theorem fixedPairChart_restrict (d : ℕ)
    (phases : Definition73AllEdgePhaseConfiguration d data.incidence) :
    fixedPairChart data wellFormed F G presentations fixed_shape d
        (definition73RestrictFixedPhase d data.incidence phases) =
      (phases ((presentations F).topEdgeAtSlot 0),
        phases ((presentations G).bottomEdgeAtSlot 1)) := rfl

/-- Native original ALL-fixed volume is the ordered native phase product,
with coefficient one, including dimension zero. -/
theorem measurePreserving_fixedPairChart (d : ℕ) :
    MeasurePreserving (fixedPairChart data wellFormed F G presentations fixed_shape d)
      (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
      ((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  have reindex := (volume_measurePreserving_piCongrLeft
    (fun _ : Definition73FixedEdge data.incidence => PhasePoint d)
    (fixedSlotEquiv data wellFormed F G presentations fixed_shape)).symm
      (MeasurableEquiv.piCongrLeft
        (fun _ : Definition73FixedEdge data.incidence => PhasePoint d)
        (fixedSlotEquiv data wellFormed F G presentations fixed_shape))
  exact (volume_preserving_piFinTwo (fun _ : Fin 2 => PhasePoint d)).comp reindex

end

end Boltzmann.Molecule.IncomingOMixedFixedPairVolume
