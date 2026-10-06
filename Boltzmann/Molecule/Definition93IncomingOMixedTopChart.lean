module

public import Boltzmann.Molecule.Core
public import Boltzmann.Molecule.Definition73BackwardRawTopReadback
public import Boltzmann.Molecule.Definition73EdgeOutputDecomposition
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Native three-top chart for the incoming mixed-fixed O orientation



Locked arXiv:2408.07818v3, Definition 7.3 and Proposition 9.3(1),
printed pages 64--65 and 78--79.

When G.top0 is the unique bond, two exhaustive distinct atoms and the
absence of empty ends imply that the original top ends are exactly
F.top0, F.top1 and G.top1. Their actual native line-phase carrier is
identified with three PhasePoint coordinates, with scalar-one volume.
The final pointwise identity reads these same phases from the complete
original raw state through the existing originalTopReader.

The intended mixed application fixes F.top0 and G.bottom1 and has G = O.
Neither fixed flags nor atom kinds are needed for this chart. In particular
G.bottom1 is not retagged as a top end, and no arbitrary-state equality
between G.top1 and G.bottom1 is claimed. The actual O-source readback,
the separate ALL-fixed chart and the backward joint law can subsequently
use these coordinates without a new coordinate-alignment premise.
No source law, contact condition, time reversal or analytic gain is proved
or assumed here. The selected incident F.bottom slot is also unnecessary.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.IncomingOMixedTopChart

open Classical MeasureTheory

noncomputable section

private theorem top_slot_isTopEnd_of_nonbond
    (data : MoleculeData)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (atom : data.incidence.Atom) (slot : Fin 2)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (nonbond : data.incidence.edgeForm ((presentations atom).topEdgeAtSlot slot) ≠ .bond) :
    data.incidence.IsTopEnd ((presentations atom).topEdgeAtSlot slot) := by
  have endMember : (presentations atom).topEdgeAtSlot slot ∈ data.incidence.endEdges := by
    rw [data.incidence.mem_endEdges]
    cases form : data.incidence.edgeForm ((presentations atom).topEdgeAtSlot slot) with
    | bond => exact False.elim (nonbond form)
    | nonemptyEnd status => cases status <;> simp
    | emptyEnd => exact False.elim (noEmpty _ form)
  exact (data.incidence.isTopEnd_iff _).mpr
    ⟨endMember, Or.inr ⟨(presentations atom).topPortAtSlot slot,
      (data.incidence.mem_portsOfEdge _ _).mpr rfl,
      ((data.incidence.mem_topPortsAt atom _).mp
        ((presentations atom).topPortAtSlot_mem slot)).2⟩⟩

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (F G : data.incidence.Atom) (different : F ≠ G)
  (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (bond : data.incidence.Edge)
  (bondForm : data.incidence.edgeForm bond = .bond)
  (uniqueBond : ∀ edge : data.incidence.Edge,
    data.incidence.edgeForm edge = .bond → edge = bond)
  (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
  (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)

include wellFormed different exhaustive bondForm uniqueBond secondBond noEmpty

/-- Exact original top-end classification, independent of fixed flags and
the F.bottom slot incident to the unique bond. -/
theorem top_end_iff (edge : data.incidence.Edge) :
    data.incidence.IsTopEnd edge ↔
      edge = (presentations F).topEdgeAtSlot 0 ∨
      edge = (presentations F).topEdgeAtSlot 1 ∨
      edge = (presentations G).topEdgeAtSlot 1 := by
  constructor
  · intro top
    have topData := (data.incidence.isTopEnd_iff edge).mp top
    rcases topData.2 with empty | ⟨port, member, side⟩
    · exact False.elim (noEmpty edge empty)
    · have incident := (data.incidence.mem_portsOfEdge edge port).mp member
      rcases exhaustive (data.incidence.portAtom port) with first | second
      · rcases (presentations F).top_exhaustive port
          ((data.incidence.mem_topPortsAt F port).mpr ⟨first, side⟩) with zero | one
        · exact Or.inl (incident.symm.trans (congrArg data.incidence.portEdge zero))
        · exact Or.inr (Or.inl (incident.symm.trans (congrArg data.incidence.portEdge one)))
      · rcases (presentations G).top_exhaustive port
          ((data.incidence.mem_topPortsAt G port).mpr ⟨second, side⟩) with zero | one
        · have sameEdge : edge = (presentations G).topEdgeAtSlot 0 :=
            incident.symm.trans (congrArg data.incidence.portEdge zero)
          have incompatible := (data.incidence.mem_endEdges edge).mp topData.1
          rw [sameEdge, secondBond, bondForm] at incompatible
          simp at incompatible
        · exact Or.inr (Or.inr (incident.symm.trans (congrArg data.incidence.portEdge one)))
  · rintro (rfl | rfl | rfl)
    · apply top_slot_isTopEnd_of_nonbond data presentations F 0 noEmpty
      intro form
      have same : (F, (0 : Fin 2)) = (G, (0 : Fin 2)) :=
        RawIncidence.definition73TopEdgeAtSlot_injective
          wellFormed.linePathWellFormed presentations
          ((uniqueBond _ form).trans secondBond.symm)
      exact different (congrArg Prod.fst same)
    · apply top_slot_isTopEnd_of_nonbond data presentations F 1 noEmpty
      intro form
      have same : (F, (1 : Fin 2)) = (G, (0 : Fin 2)) :=
        RawIncidence.definition73TopEdgeAtSlot_injective
          wellFormed.linePathWellFormed presentations
          ((uniqueBond _ form).trans secondBond.symm)
      exact different (congrArg Prod.fst same)
    · apply top_slot_isTopEnd_of_nonbond data presentations G 1 noEmpty
      intro form
      have slots : (1 : Fin 2) = 0 :=
        (presentations G).topEdgeAtSlot_injective wellFormed.linePathWellFormed
          ((uniqueBond _ form).trans secondBond.symm)
      norm_num at slots

private def topSlotEquiv : Fin 3 ≃ data.incidence.TopEnd := by
  let first : data.incidence.TopEnd :=
    ⟨(presentations F).topEdgeAtSlot 0,
      (top_end_iff data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty _).mpr (Or.inl rfl)⟩
  let second : data.incidence.TopEnd :=
    ⟨(presentations F).topEdgeAtSlot 1,
      (top_end_iff data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty _).mpr (Or.inr (Or.inl rfl))⟩
  let last : data.incidence.TopEnd :=
    ⟨(presentations G).topEdgeAtSlot 1,
      (top_end_iff data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty _).mpr (Or.inr (Or.inr rfl))⟩
  have first_second : first ≠ second := by
    intro same
    have slots : (0 : Fin 2) = 1 :=
      (presentations F).topEdgeAtSlot_injective wellFormed.linePathWellFormed
        (congrArg Subtype.val same)
    norm_num at slots
  have first_last : first ≠ last := by
    intro same
    have owners : (F, (0 : Fin 2)) = (G, (1 : Fin 2)) :=
      RawIncidence.definition73TopEdgeAtSlot_injective
        wellFormed.linePathWellFormed presentations (congrArg Subtype.val same)
    exact different (congrArg Prod.fst owners)
  have second_last : second ≠ last := by
    intro same
    have owners : (F, (1 : Fin 2)) = (G, (1 : Fin 2)) :=
      RawIncidence.definition73TopEdgeAtSlot_injective
        wellFormed.linePathWellFormed presentations (congrArg Subtype.val same)
    exact different (congrArg Prod.fst owners)
  exact Equiv.ofBijective
    (fun slot : Fin 3 => if slot = 0 then first else if slot = 1 then second else last)
    ⟨by
      intro left right same
      fin_cases left <;> fin_cases right <;> simp_all,
      by
      intro edge
      rcases (top_end_iff data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty edge.val).mp edge.property with
        firstCase | secondCase | lastCase
      · exact ⟨0, by simpa only [ite_true] using
          (Subtype.ext firstCase.symm : first = edge)⟩
      · exact ⟨1, by simpa only [show (1 : Fin 3) ≠ 0 from by decide, ite_false, ite_true]
          using (Subtype.ext secondCase.symm : second = edge)⟩
      · exact ⟨2, by simpa only [show (2 : Fin 3) ≠ 0 from by decide,
          show (2 : Fin 3) ≠ 1 from by decide, ite_false]
          using (Subtype.ext lastCase.symm : last = edge)⟩⟩

/-- The actual native line-phase chart ordered by the original top ends
F.top0, F.top1, G.top1. No original fixed label is changed. -/
def originalTopTripleChart (d : ℕ) :
    Definition73LinePhaseConfiguration d data.incidence ≃ᵐ
      PhasePoint d × (PhasePoint d × PhasePoint d) :=
  (MeasurableEquiv.piCongrLeft (fun _ : data.incidence.Line => PhasePoint d)
    ((topSlotEquiv data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty).trans
        wellFormed.linePathWellFormed.lineEnds.lineEquivTopEnd.symm)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => PhasePoint d) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (PhasePoint d))
        (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => PhasePoint d))))

/-- The chart reads the lines ending at precisely the three original tops. -/
theorem originalTopTripleChart_apply (d : ℕ)
    (top : Definition73LinePhaseConfiguration d data.incidence) :
    originalTopTripleChart data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty d top =
      (top (data.incidence.lineOfEdge ((presentations F).topEdgeAtSlot 0)),
       (top (data.incidence.lineOfEdge ((presentations F).topEdgeAtSlot 1)),
        top (data.incidence.lineOfEdge ((presentations G).topEdgeAtSlot 1)))) := rfl

/-- Every native triple is recovered at its three literal original top lines. -/
theorem originalTopTripleChart_symm_apply (d : ℕ)
    (phases : PhasePoint d × (PhasePoint d × PhasePoint d)) :
    let top := (originalTopTripleChart data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond secondBond noEmpty d).symm phases
    (top (data.incidence.lineOfEdge ((presentations F).topEdgeAtSlot 0)),
     (top (data.incidence.lineOfEdge ((presentations F).topEdgeAtSlot 1)),
      top (data.incidence.lineOfEdge ((presentations G).topEdgeAtSlot 1)))) = phases := by
  let chart := originalTopTripleChart data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty d
  exact (originalTopTripleChart_apply data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty d (chart.symm phases)).symm.trans
      (chart.apply_symm_apply phases)

/-- Native original line-phase volume is three native PhasePoint volumes
with scalar one, including zero dimension. -/
theorem measurePreserving_originalTopTripleChart (d : ℕ) :
    MeasurePreserving
      (originalTopTripleChart data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty d)
      (volume : Measure (Definition73LinePhaseConfiguration d data.incidence))
      ((volume : Measure (PhasePoint d)).prod
        ((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d)))) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  have reindex := (volume_measurePreserving_piCongrLeft
    (fun _ : data.incidence.Line => PhasePoint d)
    ((topSlotEquiv data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty).trans
        wellFormed.linePathWellFormed.lineEnds.lineEquivTopEnd.symm)).symm
      (MeasurableEquiv.piCongrLeft (fun _ : data.incidence.Line => PhasePoint d)
        ((topSlotEquiv data wellFormed F G different exhaustive presentations
          bond bondForm uniqueBond secondBond noEmpty).trans
            wellFormed.linePathWellFormed.lineEnds.lineEquivTopEnd.symm))
  have split := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => PhasePoint d) 0
  have pair := (MeasurePreserving.id (volume : Measure (PhasePoint d))).prod
    (volume_preserving_piFinTwo (fun _ : Fin 2 => PhasePoint d))
  exact pair.comp (split.comp reindex)

/-- The chart of the actual original top reader is the literal original
phase triple for every full raw state, without a support or source premise. -/
theorem originalTopTripleChart_originalTopReader (d : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    originalTopTripleChart data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty d
      (BackwardRawTopReadback.originalTopReader wellFormed.linePathWellFormed state) =
      (state.1 ((presentations F).topEdgeAtSlot 0),
       (state.1 ((presentations F).topEdgeAtSlot 1),
        state.1 ((presentations G).topEdgeAtSlot 1))) := by
  have read (edge : data.incidence.TopEnd) :
      BackwardRawTopReadback.originalTopReader wellFormed.linePathWellFormed state
          (data.incidence.lineOfEdge edge.val) = state.1 edge.val := by
    change state.1 (wellFormed.linePathWellFormed.lineEnds.topEndOf
      (data.incidence.lineOfEdge edge.val)).val = state.1 edge.val
    rw [wellFormed.linePathWellFormed.lineEnds.topEndOf_lineOfEdge]
  rw [originalTopTripleChart_apply]
  exact Prod.ext
    (read ⟨(presentations F).topEdgeAtSlot 0,
      (top_end_iff data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty _).mpr (Or.inl rfl)⟩)
    (Prod.ext
      (read ⟨(presentations F).topEdgeAtSlot 1,
        (top_end_iff data wellFormed F G different exhaustive presentations
          bond bondForm uniqueBond secondBond noEmpty _).mpr (Or.inr (Or.inl rfl))⟩)
      (read ⟨(presentations G).topEdgeAtSlot 1,
        (top_end_iff data wellFormed F G different exhaustive presentations
          bond bondForm uniqueBond secondBond noEmpty _).mpr (Or.inr (Or.inr rfl))⟩))

end

end Boltzmann.Molecule.IncomingOMixedTopChart
