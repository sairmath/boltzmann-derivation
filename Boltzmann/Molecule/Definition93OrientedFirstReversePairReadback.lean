module

public import Boltzmann.Molecule.Definition93OrientedTopAssemblyReadback
public import Boltzmann.Molecule.Definition73LiveLineJointReversal

/-!
# The first reverse input after the actual last-line update

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79: the literal j=2 dependency underlying (9.26).

In the explicit orientation G.top0 = F.bottom1, the actual last F update
writes its second recovered bottom phase to the SAME line consumed by the
first G reverse step. The other G line has the original fixed top G.top1.
Its fixed-top status makes it distinct from both original complementary F
lines, so the literal update leaves its supplied fixed phase unchanged.

This proves the exact ordered input pair for EVERY proposed recovered F
pair. The update is the existing nested Function.update reader of the
actual reverse live kernel, on the FULL original line configuration. No
line is discarded, no contact or almost-everywhere hypothesis is needed,
and no C/O kind, positivity, source identity or native cut law is assumed.
The reversed G order would require a separately ordered statement; no
unproved pair permutation is used here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedFirstReversePairReadback

open Classical
open RetainedFixedTopDisintegration OrientedOriginalTopComplement
open OrientedTwoAtomSchedule OrientedTopAssemblyReadback BackwardPrefixSuccessor

noncomputable section

/-- Exact original G input after the actual F reverse-map update:
the SAME second F bottom phase and the SAME supplied original fixed top. -/
theorem actualTopOutputPair_first_after_last_update
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ original : data.incidence.Atom, original = F ∨ original = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (fixed : FixedTopPhase d data.incidence)
    (topF bottomF : PhasePoint d × PhasePoint d) :
    let two := atomCount_eq_two F G different exhaustive
    let first := Fin.cast two.symm (0 : Fin 2)
    let last := Fin.cast two.symm (1 : Fin 2)
    let chart := complementTopPairChart data wellFormed F G different exhaustive presentations
      0 1 bond bondForm uniqueBond secondBond fixed_shape noEmpty d
    let top := (topSplit wellFormed.linePathWellFormed).symm (fixed, chart.symm topF)
    let owners := actualBottomOwnerPair schedule presentations last
    let previous := Function.update (Function.update top owners.1 bottomF.1) owners.2 bottomF.2
    let fixedG : FixedTopEdge data.incidence :=
      ⟨⟨(presentations G).topEdgeAtSlot 1,
        ((fixed_top_iff data wellFormed F G presentations 1 fixed_shape _).mpr rfl).1⟩,
        ((fixed_top_iff data wellFormed F G presentations 1 fixed_shape _).mpr rfl).2⟩
    actualTopOutputPair schedule presentations first previous = (bottomF.2, fixed fixedG) := by
  let hp := wellFormed.linePathWellFormed
  let two := atomCount_eq_two F G different exhaustive
  let first := Fin.cast two.symm (0 : Fin 2)
  let last := Fin.cast two.symm (1 : Fin 2)
  let chart := complementTopPairChart data wellFormed F G different exhaustive presentations
    0 1 bond bondForm uniqueBond secondBond fixed_shape noEmpty d
  let top := (topSplit hp).symm (fixed, chart.symm topF)
  let owners := actualBottomOwnerPair schedule presentations last
  let previous := Function.update (Function.update top owners.1 bottomF.1) owners.2 bottomF.2
  let fixedG : FixedTopEdge data.incidence :=
    ⟨⟨(presentations G).topEdgeAtSlot 1,
      ((fixed_top_iff data wellFormed F G presentations 1 fixed_shape _).mpr rfl).1⟩,
      ((fixed_top_iff data wellFormed F G presentations 1 fixed_shape _).mpr rfl).2⟩
  let fixedLine := data.incidence.lineOfEdge ((presentations G).topEdgeAtSlot 1)
  let complement := complementTopLineEquiv data wellFormed F G different exhaustive presentations
    0 1 bond bondForm uniqueBond secondBond fixed_shape noEmpty
  have scheduleRead := schedule_indices_and_atoms hp schedule F G different exhaustive
    presentations 0 (secondBond.trans firstBond.symm)
  have firstAtom : schedule.atomAt first = G := scheduleRead.2.2.1
  have lastAtom : schedule.atomAt last = F := scheduleRead.2.2.2
  have fixedLineFixed : (hp.lineEnds.topEndOf fixedLine).val ∈ data.incidence.fixedEndEdges := by
    change (hp.lineEnds.topEndOf (data.incidence.lineOfEdge fixedG.val.val)).val ∈
      data.incidence.fixedEndEdges
    rw [hp.lineEnds.topEndOf_lineOfEdge fixedG.val]
    exact fixedG.property
  have fixed_not_complement (index : Fin 2) : fixedLine ≠ (complement index).val := by
    intro equal
    apply (complement index).property
    rw [← equal]
    exact fixedLineFixed
  have ownerFirst : owners.1 = (complement 0).val := by
    change data.incidence.lineOfEdge
      (data.incidence.portEdge (presentations (schedule.atomAt last)).bottomFirst) = _
    rw [lastAtom]
    exact (presentations F).first_serial.2.2.trans
      (complementTopLineEquiv_val data wellFormed F G different exhaustive presentations
        0 1 bond bondForm uniqueBond secondBond fixed_shape noEmpty 0).symm
  have ownerSecond : owners.2 = (complement 1).val := by
    change data.incidence.lineOfEdge
      (data.incidence.portEdge (presentations (schedule.atomAt last)).bottomSecond) = _
    rw [lastAtom]
    exact (presentations F).second_serial.2.2.trans
      (complementTopLineEquiv_val data wellFormed F G different exhaustive presentations
        0 1 bond bondForm uniqueBond secondBond fixed_shape noEmpty 1).symm
  have sharedOwner : (actualBottomOwnerPair schedule presentations first).1 = owners.2 := by
    change data.incidence.lineOfEdge
      (data.incidence.portEdge (presentations (schedule.atomAt first)).bottomFirst) =
      data.incidence.lineOfEdge
        (data.incidence.portEdge (presentations (schedule.atomAt last)).bottomSecond)
    rw [firstAtom, lastAtom]
    exact (presentations G).first_serial.2.2.trans
      (congrArg data.incidence.lineOfEdge (secondBond.trans firstBond.symm))
  have remainingOwner : (actualBottomOwnerPair schedule presentations first).2 = fixedLine := by
    change data.incidence.lineOfEdge
      (data.incidence.portEdge (presentations (schedule.atomAt first)).bottomSecond) = fixedLine
    rw [firstAtom]
    exact (presentations G).second_serial.2.2
  have fixedRead : top fixedLine = fixed fixedG :=
    (assembled_top_readbacks data wellFormed F G different exhaustive presentations
      0 1 bond bondForm uniqueBond secondBond fixed_shape noEmpty fixed topF).2
  change actualTopOutputPair schedule presentations first previous = (bottomF.2, fixed fixedG)
  unfold actualTopOutputPair
  apply Prod.ext
  · rw [sharedOwner]
    change Function.update (Function.update top owners.1 bottomF.1) owners.2 bottomF.2 owners.2 = _
    simp only [Function.update_self]
  · rw [remainingOwner]
    exact (LiveLineJointReversal.update_spectator owners.1 owners.2 top bottomF fixedLine
      (by rw [ownerFirst]; exact fixed_not_complement 0)
      (by rw [ownerSecond]; exact fixed_not_complement 1)).trans fixedRead

end

end Boltzmann.Molecule.OrientedFirstReversePairReadback
