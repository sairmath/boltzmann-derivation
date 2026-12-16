module

public import Boltzmann.Molecule.Definition93OrientedOriginalTopComplement
public import Boltzmann.Molecule.Definition73FixedPhaseFiber

/-!
# Native original fixed-boundary pair volume

Locked arXiv:2408.07818v3, Definition 7.3
and Proposition 9.3(1), printed pages 64--65 and 78--79.

The original fixed parameter carrier is exactly F.bottom0 and the supplied
G top slot. These edges are distinct by their actual nonempty end incidence,
not by an extra cardinality or distinctness premise. The resulting chart
reads those literal coordinates and preserves native volume with scalar one.
It does not change fixed flags or silently condition a singular source.

This identifies the original boundary volume relevant to an eventual output
essential-supremum comparison. It is not itself a source disintegration,
an input ambient-AE restriction, or permission to substitute a boundary-AE
identity into another singular kernel. No contact, radius, dimension,
no-empty, atom count or source identity assumption is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedOriginalFixedPairVolume

open Classical MeasureTheory OrientedOriginalTopComplement

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (F G : data.incidence.Atom)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (other : Fin 2)
  (fixed_shape : ∀ edge : data.incidence.Edge,
    edge ∈ data.incidence.fixedEndEdges ↔
      edge = (presentations F).bottomEdgeAtSlot 0 ∨
      edge = (presentations G).topEdgeAtSlot other)

private def fixedSlotEquiv : Fin 2 ≃ Definition73FixedEdge data.incidence := by
  let first : Definition73FixedEdge data.incidence :=
    ⟨(presentations F).bottomEdgeAtSlot 0, (fixed_shape _).mpr (Or.inl rfl)⟩
  let second : Definition73FixedEdge data.incidence :=
    ⟨(presentations G).topEdgeAtSlot other, (fixed_shape _).mpr (Or.inr rfl)⟩
  have distinct : first ≠ second := by
    intro equal
    have same := congrArg Subtype.val equal
    have top := ((fixed_top_iff data wellFormed F G presentations other fixed_shape _).mpr rfl).1
    have form := (data.incidence.mem_fixedEndEdges _).mp second.property
    have nonempty : data.incidence.edgeForm second.val ≠ .emptyEnd := by
      rw [form]
      simp
    have incidence := (presentations F).bottomEdgeAtSlot_incidence (0 : Fin 2)
    change first.val = second.val at same
    change data.incidence.EdgeAtAtomOnSide F .bottom first.val at incidence
    rw [same] at incidence
    exact wellFormed.linePathWellFormed.not_edgeAtAtomOnSide_bottom_of_topEnd
      top nonempty F incidence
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

/-- The exact ordered original boundary, without a cardinality-only choice. -/
def fixedPairChart (d : ℕ) :
    Definition73FixedPhaseConfiguration d data.incidence ≃ᵐ PhasePoint d × PhasePoint d :=
  (MeasurableEquiv.piCongrLeft
    (fun _ : Definition73FixedEdge data.incidence => PhasePoint d)
    (fixedSlotEquiv data wellFormed F G presentations other fixed_shape)).symm.trans
      (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => PhasePoint d))

/-- Both coordinates read the original fixed edges, in the paper's order. -/
theorem fixedPairChart_apply (d : ℕ)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence) :
    fixedPairChart data wellFormed F G presentations other fixed_shape d fixed =
      (fixed ⟨(presentations F).bottomEdgeAtSlot 0, (fixed_shape _).mpr (Or.inl rfl)⟩,
        fixed ⟨(presentations G).topEdgeAtSlot other, (fixed_shape _).mpr (Or.inr rfl)⟩) := rfl

/-- The original all-fixed reader becomes exactly the two literal edge reads. -/
theorem fixedPairChart_restrict (d : ℕ)
    (phases : Definition73AllEdgePhaseConfiguration d data.incidence) :
    fixedPairChart data wellFormed F G presentations other fixed_shape d
        (definition73RestrictFixedPhase d data.incidence phases) =
      (phases ((presentations F).bottomEdgeAtSlot 0),
        phases ((presentations G).topEdgeAtSlot other)) := rfl

/-- Native ALL-fixed volume is the two phase volumes with coefficient one.
This is an ordinary boundary chart, not a claim about singular source fibers. -/
theorem measurePreserving_fixedPairChart (d : ℕ) :
    MeasurePreserving (fixedPairChart data wellFormed F G presentations other fixed_shape d)
      (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
      ((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  have reindex := (volume_measurePreserving_piCongrLeft
    (fun _ : Definition73FixedEdge data.incidence => PhasePoint d)
    (fixedSlotEquiv data wellFormed F G presentations other fixed_shape)).symm
      (MeasurableEquiv.piCongrLeft
        (fun _ : Definition73FixedEdge data.incidence => PhasePoint d)
        (fixedSlotEquiv data wellFormed F G presentations other fixed_shape))
  exact (volume_preserving_piFinTwo (fun _ : Fin 2 => PhasePoint d)).comp reindex

end

end Boltzmann.Molecule.OrientedOriginalFixedPairVolume
