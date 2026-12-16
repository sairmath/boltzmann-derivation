module

public import Boltzmann.Molecule.Definition93OutgoingTwoAtomBottomCarriers
public import Boltzmann.Molecule.Definition93OrientedOriginalFixedPairVolume

/-!
# Native three-bottom chart for the outgoing mixed-fixed O orientation

Locked arXiv:2408.07818v3, Definition 7.3 and Proposition 9.3(1),
printed pages 64--65 and 78--79.

For the outgoing bond F.top(slot) = G.bottom0, the original bottom ends
are exactly F.bottom0, F.bottom1 and G.bottom1. This classification and
their scalar-one native phase-volume chart need only the unique bond at
G.bottom0, two exhaustive distinct atoms and the explicit absence of empty
ends. In particular G.bottom1 is proved nonbond by actual slot injectivity;
it is not assumed fixed, nor is any original fixed flag changed.

The intended mixed-fixed application has G = O and original fixed ends
F.bottom0 and G.top1. Neither extra condition is necessary for this carrier
result. The existing original fixedPairChart at top slot 1 still reads
F.bottom0 and G.top1. Identifying G.top1 with G.bottom1 requires the actual
O-source support law, and is not an arbitrary-state claim made here.
No source factorization, contact condition or analytic estimate is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingOMixedBottomChart

open Classical MeasureTheory

noncomputable section

private theorem bottom_edges_ne_of_atoms_ne
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (first second : Fin 2) :
    (presentations F).bottomEdgeAtSlot first ≠
      (presentations G).bottomEdgeAtSlot second := by
  intro same
  have firstPort := (data.incidence.mem_bottomPortsAt F _).mp
    ((presentations F).bottomPortAtSlot_mem first)
  have secondPort := (data.incidence.mem_bottomPortsAt G _).mp
    ((presentations G).bottomPortAtSlot_mem second)
  have ports := wellFormed.linePathWellFormed.eq_port_of_same_edge_on_side
    same firstPort.2 secondPort.2
  exact different (firstPort.1.symm.trans
    ((congrArg data.incidence.portAtom ports).trans secondPort.1))

private theorem bottom_slot_isBottomEnd_of_nonbond
    (data : MoleculeData)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (atom : data.incidence.Atom) (slot : Fin 2)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (nonbond : data.incidence.edgeForm ((presentations atom).bottomEdgeAtSlot slot) ≠ .bond) :
    data.incidence.IsBottomEnd ((presentations atom).bottomEdgeAtSlot slot) := by
  have endMember : (presentations atom).bottomEdgeAtSlot slot ∈ data.incidence.endEdges := by
    rw [data.incidence.mem_endEdges]
    cases form : data.incidence.edgeForm ((presentations atom).bottomEdgeAtSlot slot) with
    | bond => exact False.elim (nonbond form)
    | nonemptyEnd status => cases status <;> simp
    | emptyEnd => exact False.elim (noEmpty _ form)
  exact (data.incidence.isBottomEnd_iff _).mpr
    ⟨endMember, Or.inr ⟨(presentations atom).bottomPortAtSlot slot,
      (data.incidence.mem_portsOfEdge _ _).mpr rfl,
      ((data.incidence.mem_bottomPortsAt atom _).mp
        ((presentations atom).bottomPortAtSlot_mem slot)).2⟩⟩

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (F G : data.incidence.Atom) (different : F ≠ G)
  (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (bond : data.incidence.Edge)
  (bondForm : data.incidence.edgeForm bond = .bond)
  (uniqueBond : ∀ edge : data.incidence.Edge,
    data.incidence.edgeForm edge = .bond → edge = bond)
  (secondBond : (presentations G).bottomEdgeAtSlot 0 = bond)
  (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)

include wellFormed different exhaustive bondForm uniqueBond secondBond noEmpty

/-- Exact original bottom-end classification, independent of fixed flags.
The last bottom end is derived from the bond's opposite G bottom slot. -/
theorem bottom_end_iff (edge : data.incidence.Edge) :
    data.incidence.IsBottomEnd edge ↔
      edge = (presentations F).bottomEdgeAtSlot 0 ∨
      edge = (presentations F).bottomEdgeAtSlot 1 ∨
      edge = (presentations G).bottomEdgeAtSlot 1 := by
  constructor
  · intro bottom
    have bottomData := (data.incidence.isBottomEnd_iff edge).mp bottom
    rcases bottomData.2 with empty | ⟨port, member, side⟩
    · exact False.elim (noEmpty edge empty)
    · have incident := (data.incidence.mem_portsOfEdge edge port).mp member
      rcases exhaustive (data.incidence.portAtom port) with first | second
      · rcases (presentations F).bottom_exhaustive port
          ((data.incidence.mem_bottomPortsAt F port).mpr ⟨first, side⟩) with zero | one
        · exact Or.inl (incident.symm.trans (congrArg data.incidence.portEdge zero))
        · exact Or.inr (Or.inl (incident.symm.trans (congrArg data.incidence.portEdge one)))
      · rcases (presentations G).bottom_exhaustive port
          ((data.incidence.mem_bottomPortsAt G port).mpr ⟨second, side⟩) with zero | one
        · have sameEdge : edge = (presentations G).bottomEdgeAtSlot 0 :=
            incident.symm.trans (congrArg data.incidence.portEdge zero)
          have incompatible := (data.incidence.mem_endEdges edge).mp bottomData.1
          rw [sameEdge, secondBond, bondForm] at incompatible
          simp at incompatible
        · exact Or.inr (Or.inr (incident.symm.trans (congrArg data.incidence.portEdge one)))
  · rintro (rfl | rfl | rfl)
    · apply bottom_slot_isBottomEnd_of_nonbond data presentations F 0 noEmpty
      intro form
      exact bottom_edges_ne_of_atoms_ne data wellFormed F G different presentations 0 0
        ((uniqueBond _ form).trans secondBond.symm)
    · apply bottom_slot_isBottomEnd_of_nonbond data presentations F 1 noEmpty
      intro form
      exact bottom_edges_ne_of_atoms_ne data wellFormed F G different presentations 1 0
        ((uniqueBond _ form).trans secondBond.symm)
    · apply bottom_slot_isBottomEnd_of_nonbond data presentations G 1 noEmpty
      intro form
      have slots : (1 : Fin 2) = 0 :=
        (presentations G).bottomEdgeAtSlot_injective wellFormed.linePathWellFormed
          ((uniqueBond _ form).trans secondBond.symm)
      norm_num at slots

private def bottomSlotEquiv : Fin 3 ≃ data.incidence.BottomEnd := by
  let first : data.incidence.BottomEnd :=
    ⟨(presentations F).bottomEdgeAtSlot 0,
      (bottom_end_iff data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty _).mpr (Or.inl rfl)⟩
  let second : data.incidence.BottomEnd :=
    ⟨(presentations F).bottomEdgeAtSlot 1,
      (bottom_end_iff data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty _).mpr (Or.inr (Or.inl rfl))⟩
  let last : data.incidence.BottomEnd :=
    ⟨(presentations G).bottomEdgeAtSlot 1,
      (bottom_end_iff data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty _).mpr (Or.inr (Or.inr rfl))⟩
  have first_second : first ≠ second := by
    intro same
    have slots : (0 : Fin 2) = 1 :=
      (presentations F).bottomEdgeAtSlot_injective wellFormed.linePathWellFormed
        (congrArg Subtype.val same)
    norm_num at slots
  have first_last : first ≠ last := by
    intro same
    exact bottom_edges_ne_of_atoms_ne data wellFormed F G different presentations 0 1
      (congrArg Subtype.val same)
  have second_last : second ≠ last := by
    intro same
    exact bottom_edges_ne_of_atoms_ne data wellFormed F G different presentations 1 1
      (congrArg Subtype.val same)
  exact Equiv.ofBijective
    (fun slot : Fin 3 => if slot = 0 then first else if slot = 1 then second else last)
    ⟨by
      intro left right same
      fin_cases left <;> fin_cases right <;> simp_all,
      by
      intro edge
      rcases (bottom_end_iff data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty edge.val).mp edge.property with
        firstCase | secondCase | lastCase
      · exact ⟨0, by simpa only [ite_true] using
          (Subtype.ext firstCase.symm : first = edge)⟩
      · exact ⟨1, by simpa only [show (1 : Fin 3) ≠ 0 from by decide, ite_false, ite_true]
          using (Subtype.ext secondCase.symm : second = edge)⟩
      · exact ⟨2, by simpa only [show (2 : Fin 3) ≠ 0 from by decide,
          show (2 : Fin 3) ≠ 1 from by decide, ite_false]
          using (Subtype.ext lastCase.symm : last = edge)⟩⟩

/-- The original three-bottom phase chart, in the literal order
F.bottom0, F.bottom1, G.bottom1. No fixed or top coordinate is retagged. -/
def originalBottomTripleChart (d : ℕ) :
    Definition73BottomEndPhaseConfiguration d data.incidence ≃ᵐ
      PhasePoint d × (PhasePoint d × PhasePoint d) :=
  (MeasurableEquiv.piCongrLeft (fun _ : data.incidence.BottomEnd => PhasePoint d)
    (bottomSlotEquiv data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => PhasePoint d) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (PhasePoint d))
        (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => PhasePoint d))))

/-- The chart reads exactly the three named original bottom phases. -/
theorem originalBottomTripleChart_apply (d : ℕ)
    (bottom : Definition73BottomEndPhaseConfiguration d data.incidence) :
    originalBottomTripleChart data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty d bottom =
      (bottom ⟨(presentations F).bottomEdgeAtSlot 0,
        (bottom_end_iff data wellFormed F G different exhaustive presentations
          bond bondForm uniqueBond secondBond noEmpty _).mpr (Or.inl rfl)⟩,
       (bottom ⟨(presentations F).bottomEdgeAtSlot 1,
        (bottom_end_iff data wellFormed F G different exhaustive presentations
          bond bondForm uniqueBond secondBond noEmpty _).mpr (Or.inr (Or.inl rfl))⟩,
        bottom ⟨(presentations G).bottomEdgeAtSlot 1,
        (bottom_end_iff data wellFormed F G different exhaustive presentations
          bond bondForm uniqueBond secondBond noEmpty _).mpr (Or.inr (Or.inr rfl))⟩)) := rfl

/-- Every supplied triple is recovered at the actual original bottom
labels, including the nonfixed G.bottom1 in the mixed-fixed application. -/
theorem originalBottomTripleChart_symm_apply (d : ℕ)
    (phases : PhasePoint d × (PhasePoint d × PhasePoint d)) :
    let bottom := (originalBottomTripleChart data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond secondBond noEmpty d).symm phases
    (bottom ⟨(presentations F).bottomEdgeAtSlot 0,
      (bottom_end_iff data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty _).mpr (Or.inl rfl)⟩,
     (bottom ⟨(presentations F).bottomEdgeAtSlot 1,
      (bottom_end_iff data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty _).mpr (Or.inr (Or.inl rfl))⟩,
      bottom ⟨(presentations G).bottomEdgeAtSlot 1,
      (bottom_end_iff data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty _).mpr (Or.inr (Or.inr rfl))⟩)) = phases := by
  let chart := originalBottomTripleChart data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty d
  exact (originalBottomTripleChart_apply data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty d (chart.symm phases)).symm.trans
      (chart.apply_symm_apply phases)

/-- Native original bottom volume becomes three native PhasePoint volumes
with scalar one, including zero dimension. This is not a source-law claim. -/
theorem measurePreserving_originalBottomTripleChart (d : ℕ) :
    MeasurePreserving
      (originalBottomTripleChart data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty d)
      (volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence))
      ((volume : Measure (PhasePoint d)).prod
        ((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d)))) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  have reindex := (volume_measurePreserving_piCongrLeft
    (fun _ : data.incidence.BottomEnd => PhasePoint d)
    (bottomSlotEquiv data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty)).symm
      (MeasurableEquiv.piCongrLeft (fun _ : data.incidence.BottomEnd => PhasePoint d)
        (bottomSlotEquiv data wellFormed F G different exhaustive presentations
          bond bondForm uniqueBond secondBond noEmpty))
  have split := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => PhasePoint d) 0
  have pair := (MeasurePreserving.id (volume : Measure (PhasePoint d))).prod
    (volume_preserving_piFinTwo (fun _ : Fin 2 => PhasePoint d))
  exact pair.comp (split.comp reindex)

end

end Boltzmann.Molecule.OutgoingOMixedBottomChart
