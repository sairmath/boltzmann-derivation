module

public import Boltzmann.Molecule.Definition93IncomingOMixedTopChart
public import Boltzmann.Molecule.Definition93OutgoingTwoAtomSchedule

/-!
# Actual dependent pair readers for the incoming mixed orientation



Locked arXiv:2408.07818v3, Definition 7.3 and Proposition 9.3(1),
printed pages 64--65 and complete printed pages 78--79.

The literal bond F.bottom(slot)=G.top0 forces the original schedule G,F.
The native original top chart reads F.top0, F.top1 and G.top1 as the
supplied ordered phases. Its actual last-step pair is therefore (z1,z2).
After the literal F owner-line updates, the actual first-step pair is
(bottomF[slot],z7), with z7 proved untouched by BOTH updates.

The intended mixed source fixes F.top0/G.bottom1 and has G=O. This
pointwise coordinate result needs neither fixed flags nor atom kinds;
in particular it does not identify G.bottom1 with G.top1 on arbitrary
states or retag that original fixed end. Both bond slots are retained.
No contact, source law, alignment, measure, positivity or AE premise is
assumed, and no phase other than the two explicit owner updates is changed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.IncomingOMixedActualPairReadback

open Classical MeasureTheory
open IncomingOMixedTopChart BackwardPrefixSuccessor
open OrientedTwoAtomSchedule

noncomputable section

/-- The original schedule and both actual backward pair inputs are read
pointwise from the native three-top chart and the literal F line update. -/
theorem schedule_and_actual_pair_readbacks
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot slot = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (phases : PhasePoint d × (PhasePoint d × PhasePoint d)) :
    let two := atomCount_eq_two F G different exhaustive
    let first := Fin.cast two.symm (0 : Fin 2)
    let last := Fin.cast two.symm (1 : Fin 2)
    let owners := actualBottomOwnerPair schedule presentations last
    let top := (originalTopTripleChart data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond secondBond noEmpty d).symm phases
    schedule.atomAt first = G ∧ schedule.atomAt last = F ∧
      actualTopOutputPair schedule presentations last top = (phases.1, phases.2.1) ∧
      ∀ bottomF : PhasePoint d × PhasePoint d,
        actualTopOutputPair schedule presentations first
          (Function.update (Function.update top owners.1 bottomF.1) owners.2 bottomF.2) =
          (definition73PhasePairAtSlot bottomF slot, phases.2.2) := by
  let hp := wellFormed.linePathWellFormed
  let two := atomCount_eq_two F G different exhaustive
  let first := Fin.cast two.symm (0 : Fin 2)
  let last := Fin.cast two.symm (1 : Fin 2)
  let owners := actualBottomOwnerPair schedule presentations last
  let top := (originalTopTripleChart data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty d).symm phases
  have scheduled : schedule.atomAt first = G ∧ schedule.atomAt last = F := by
    fin_cases slot
    · have actual := OutgoingTwoAtomSchedule.schedule_indices_and_atoms
        hp schedule G F different.symm (fun atom => (exhaustive atom).symm)
        presentations 0 (secondBond.trans firstBond.symm)
      exact ⟨actual.2.2.1, actual.2.2.2⟩
    · have actual := OrientedTwoAtomSchedule.schedule_indices_and_atoms
        hp schedule F G different exhaustive presentations 0
        (secondBond.trans firstBond.symm)
      exact ⟨actual.2.2.1, actual.2.2.2⟩
  have firstAtom : schedule.atomAt first = G := scheduled.1
  have lastAtom : schedule.atomAt last = F := scheduled.2
  have reads := originalTopTripleChart_symm_apply data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty d phases
  have readFirst : top (data.incidence.lineOfEdge ((presentations F).topEdgeAtSlot 0)) =
      phases.1 :=
    congrArg (fun triple : PhasePoint d × (PhasePoint d × PhasePoint d) => triple.1) reads
  have readSecond : top (data.incidence.lineOfEdge ((presentations F).topEdgeAtSlot 1)) =
      phases.2.1 :=
    congrArg (fun triple : PhasePoint d × (PhasePoint d × PhasePoint d) => triple.2.1) reads
  have readLast : top (data.incidence.lineOfEdge ((presentations G).topEdgeAtSlot 1)) =
      phases.2.2 :=
    congrArg (fun triple : PhasePoint d × (PhasePoint d × PhasePoint d) => triple.2.2) reads
  have ownerFirst : owners.1 =
      data.incidence.lineOfEdge ((presentations F).topEdgeAtSlot 0) := by
    change data.incidence.lineOfEdge
      (data.incidence.portEdge (presentations (schedule.atomAt last)).bottomFirst) = _
    rw [lastAtom]
    exact (presentations F).first_serial.2.2
  have ownerSecond : owners.2 =
      data.incidence.lineOfEdge ((presentations F).topEdgeAtSlot 1) := by
    change data.incidence.lineOfEdge
      (data.incidence.portEdge (presentations (schedule.atomAt last)).bottomSecond) = _
    rw [lastAtom]
    exact (presentations F).second_serial.2.2
  let lastLine := data.incidence.lineOfEdge ((presentations G).topEdgeAtSlot 1)
  have topF (index : Fin 2) :
      data.incidence.IsTopEnd ((presentations F).topEdgeAtSlot index) := by
    fin_cases index
    · exact (top_end_iff data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty _).mpr (Or.inl rfl)
    · exact (top_end_iff data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty _).mpr (Or.inr (Or.inl rfl))
  have topG : data.incidence.IsTopEnd ((presentations G).topEdgeAtSlot 1) :=
    (top_end_iff data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty _).mpr (Or.inr (Or.inr rfl))
  have lastLine_ne (index : Fin 2) :
      lastLine ≠ data.incidence.lineOfEdge ((presentations F).topEdgeAtSlot index) := by
    intro equal
    let firstEnd : data.incidence.TopEnd :=
      ⟨(presentations F).topEdgeAtSlot index, topF index⟩
    let lastEnd : data.incidence.TopEnd :=
      ⟨(presentations G).topEdgeAtSlot 1, topG⟩
    have sameTop := congrArg hp.lineEnds.topEndOf equal
    change hp.lineEnds.topEndOf (data.incidence.lineOfEdge lastEnd.val) =
      hp.lineEnds.topEndOf (data.incidence.lineOfEdge firstEnd.val) at sameTop
    rw [hp.lineEnds.topEndOf_lineOfEdge lastEnd,
      hp.lineEnds.topEndOf_lineOfEdge firstEnd] at sameTop
    have sameEdges : (presentations G).topEdgeAtSlot 1 =
        (presentations F).topEdgeAtSlot index :=
      congrArg (fun edge : data.incidence.TopEnd => edge.val) sameTop
    have sameOwners : (G, (1 : Fin 2)) = (F, index) :=
      RawIncidence.definition73TopEdgeAtSlot_injective hp presentations sameEdges
    exact different (congrArg Prod.fst sameOwners).symm
  have sharedOwner : (actualBottomOwnerPair schedule presentations first).1 =
      if slot = 0 then owners.1 else owners.2 := by
    fin_cases slot
    · change data.incidence.lineOfEdge
        (data.incidence.portEdge (presentations (schedule.atomAt first)).bottomFirst) =
        data.incidence.lineOfEdge
          (data.incidence.portEdge (presentations (schedule.atomAt last)).bottomFirst)
      rw [firstAtom, lastAtom]
      exact (presentations G).first_serial.2.2.trans
        (congrArg data.incidence.lineOfEdge (secondBond.trans firstBond.symm))
    · change data.incidence.lineOfEdge
        (data.incidence.portEdge (presentations (schedule.atomAt first)).bottomFirst) =
        data.incidence.lineOfEdge
          (data.incidence.portEdge (presentations (schedule.atomAt last)).bottomSecond)
      rw [firstAtom, lastAtom]
      exact (presentations G).first_serial.2.2.trans
        (congrArg data.incidence.lineOfEdge (secondBond.trans firstBond.symm))
  have remainingOwner : (actualBottomOwnerPair schedule presentations first).2 = lastLine := by
    change data.incidence.lineOfEdge
      (data.incidence.portEdge (presentations (schedule.atomAt first)).bottomSecond) = lastLine
    rw [firstAtom]
    exact (presentations G).second_serial.2.2
  have ownersDistinct : owners.1 ≠ owners.2 :=
    actualBottomOwnerPair_distinct schedule hp presentations last
  change schedule.atomAt first = G ∧ schedule.atomAt last = F ∧
    actualTopOutputPair schedule presentations last top = (phases.1, phases.2.1) ∧
    ∀ bottomF : PhasePoint d × PhasePoint d,
      actualTopOutputPair schedule presentations first
        (Function.update (Function.update top owners.1 bottomF.1) owners.2 bottomF.2) =
        (definition73PhasePairAtSlot bottomF slot, phases.2.2)
  refine ⟨firstAtom, lastAtom, ?_, ?_⟩
  · change (top owners.1, top owners.2) = (phases.1, phases.2.1)
    rw [ownerFirst, ownerSecond]
    exact Prod.ext readFirst readSecond
  · intro bottomF
    unfold actualTopOutputPair
    apply Prod.ext
    · rw [sharedOwner]
      fin_cases slot
      · change (Function.update (Function.update top owners.1 bottomF.1)
          owners.2 bottomF.2) owners.1 = bottomF.1
        exact congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1)
          (LiveLineJointReversal.update_pair owners.1 owners.2 ownersDistinct top bottomF)
      · change (Function.update (Function.update top owners.1 bottomF.1)
          owners.2 bottomF.2) owners.2 = bottomF.2
        exact congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2)
          (LiveLineJointReversal.update_pair owners.1 owners.2 ownersDistinct top bottomF)
    · rw [remainingOwner]
      exact (LiveLineJointReversal.update_spectator owners.1 owners.2 top bottomF lastLine
        (by rw [ownerFirst]; exact lastLine_ne 0)
        (by rw [ownerSecond]; exact lastLine_ne 1)).trans readLast

end

end Boltzmann.Molecule.IncomingOMixedActualPairReadback
