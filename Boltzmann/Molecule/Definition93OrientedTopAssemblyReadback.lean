module

public import Boltzmann.Molecule.Definition93OrientedOriginalTopComplement
public import Boltzmann.Molecule.Definition93OrientedTwoAtomSchedule
public import Boltzmann.Molecule.Definition73BackwardPrefixSuccessor

/-!
# Literal original-top readback after native pair assembly

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79: an exact pointwise coordinate prerequisite for (9.26).

Assemble the ORIGINAL top-line tuple through the existing `topSplit` and
the proved original complementary-pair chart. At EVERY supplied fixed-top
tuple and ordered pair, its two F top readers return precisely that pair,
while the literal fixed G top returns its supplied original fixed value.
The actual scheduled last-step top-output reader has that same pair, by
the proved G=0/F=1 order and the original serial line identities.

No additional coordinate chart, default phase, almost-everywhere argument,
measure identity, atom-kind restriction or positivity premise is used.
The original fixed F bottom is not conditioned by this retained-TOP
assembly. Singular source/cut composition remains a separate obligation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedTopAssemblyReadback

open Classical
open RetainedFixedTopDisintegration OrientedOriginalTopComplement
open OrientedTwoAtomSchedule BackwardPrefixSuccessor

noncomputable section

variable {d : ℕ}
  (data : MoleculeData) (wellFormed : data.WellFormed)
  (F G : data.incidence.Atom) (different : F ≠ G)
  (exhaustive : ∀ original : data.incidence.Atom, original = F ∨ original = G)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (slot other : Fin 2) (bond : data.incidence.Edge)
  (bondForm : data.incidence.edgeForm bond = .bond)
  (uniqueBond : ∀ edge : data.incidence.Edge,
    data.incidence.edgeForm edge = .bond → edge = bond)
  (secondBond : (presentations G).topEdgeAtSlot slot = bond)
  (fixed_shape : ∀ edge : data.incidence.Edge,
    edge ∈ data.incidence.fixedEndEdges ↔
      edge = (presentations F).bottomEdgeAtSlot 0 ∨
      edge = (presentations G).topEdgeAtSlot other)
  (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)

/-- Pointwise readback of both complementary coordinates and the SAME
literal supplied original fixed-top coordinate. -/
theorem assembled_top_readbacks
    (fixed : FixedTopPhase d data.incidence) (topF : PhasePoint d × PhasePoint d) :
    let chart := complementTopPairChart data wellFormed F G different exhaustive presentations
      slot other bond bondForm uniqueBond secondBond fixed_shape noEmpty d
    let top := (topSplit wellFormed.linePathWellFormed).symm (fixed, chart.symm topF)
    let fixedG : FixedTopEdge data.incidence :=
      ⟨⟨(presentations G).topEdgeAtSlot other,
        ((fixed_top_iff data wellFormed F G presentations other fixed_shape _).mpr rfl).1⟩,
        ((fixed_top_iff data wellFormed F G presentations other fixed_shape _).mpr rfl).2⟩
    (top (data.incidence.lineOfEdge ((presentations F).topEdgeAtSlot 0)),
      top (data.incidence.lineOfEdge ((presentations F).topEdgeAtSlot 1))) = topF ∧
      top (data.incidence.lineOfEdge ((presentations G).topEdgeAtSlot other)) = fixed fixedG := by
  let chart := complementTopPairChart data wellFormed F G different exhaustive presentations
    slot other bond bondForm uniqueBond secondBond fixed_shape noEmpty d
  let complement := chart.symm topF
  let top := (topSplit wellFormed.linePathWellFormed).symm (fixed, complement)
  let fixedG : FixedTopEdge data.incidence :=
    ⟨⟨(presentations G).topEdgeAtSlot other,
      ((fixed_top_iff data wellFormed F G presentations other fixed_shape _).mpr rfl).1⟩,
      ((fixed_top_iff data wellFormed F G presentations other fixed_shape _).mpr rfl).2⟩
  change (top (data.incidence.lineOfEdge ((presentations F).topEdgeAtSlot 0)),
    top (data.incidence.lineOfEdge ((presentations F).topEdgeAtSlot 1))) = topF ∧
    top (data.incidence.lineOfEdge ((presentations G).topEdgeAtSlot other)) = fixed fixedG
  have split := (topSplit (d := d) wellFormed.linePathWellFormed).apply_symm_apply
    (fixed, complement)
  rw [topSplit_apply] at split
  have complementRead (line : ComplementTopLine wellFormed.linePathWellFormed) :
      top line.val = complement line :=
    congrFun (congrArg Prod.snd split) line
  have pairRead := chart.apply_symm_apply topF
  change complementTopPairChart data wellFormed F G different exhaustive presentations
    slot other bond bondForm uniqueBond secondBond fixed_shape noEmpty d complement = topF at pairRead
  rw [complementTopPairChart_apply] at pairRead
  constructor
  · have zeroRead := complementRead
      (complementTopLineEquiv data wellFormed F G different exhaustive presentations
        slot other bond bondForm uniqueBond secondBond fixed_shape noEmpty 0)
    have oneRead := complementRead
      (complementTopLineEquiv data wellFormed F G different exhaustive presentations
        slot other bond bondForm uniqueBond secondBond fixed_shape noEmpty 1)
    rw [complementTopLineEquiv_val] at zeroRead oneRead
    exact (Prod.ext zeroRead oneRead).trans pairRead
  · exact congrFun (congrArg Prod.fst split) fixedG

/-- The EXISTING last reverse-step reader sees exactly the supplied F
pair. Its bottom-line owners are identified with the corresponding F top
lines by the original ordered presentation, not by an alignment premise. -/
theorem actualTopOutputPair_assembled_last
    (schedule : data.incidence.Definition73AtomLinearization)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (fixed : FixedTopPhase d data.incidence) (topF : PhasePoint d × PhasePoint d) :
    let two := atomCount_eq_two F G different exhaustive
    let chart := complementTopPairChart data wellFormed F G different exhaustive presentations
      slot other bond bondForm uniqueBond secondBond fixed_shape noEmpty d
    let top := (topSplit wellFormed.linePathWellFormed).symm (fixed, chart.symm topF)
    actualTopOutputPair schedule presentations (Fin.cast two.symm (1 : Fin 2)) top = topF := by
  let two := atomCount_eq_two F G different exhaustive
  let chart := complementTopPairChart data wellFormed F G different exhaustive presentations
    slot other bond bondForm uniqueBond secondBond fixed_shape noEmpty d
  let top := (topSplit wellFormed.linePathWellFormed).symm (fixed, chart.symm topF)
  have lastAtom : schedule.atomAt (Fin.cast two.symm (1 : Fin 2)) = F :=
    (schedule_indices_and_atoms wellFormed.linePathWellFormed schedule F G different exhaustive
      presentations slot (secondBond.trans firstBond.symm)).2.2.2
  have readers := (assembled_top_readbacks data wellFormed F G different exhaustive
    presentations slot other bond bondForm uniqueBond secondBond fixed_shape noEmpty fixed topF).1
  change actualTopOutputPair schedule presentations (Fin.cast two.symm (1 : Fin 2)) top = topF
  unfold actualTopOutputPair actualBottomOwnerPair
  rw [lastAtom]
  change (top (data.incidence.lineOfEdge (data.incidence.portEdge (presentations F).bottomFirst)),
    top (data.incidence.lineOfEdge (data.incidence.portEdge (presentations F).bottomSecond))) = topF
  rw [(presentations F).first_serial.2.2, (presentations F).second_serial.2.2]
  exact readers

end

end Boltzmann.Molecule.OrientedTopAssemblyReadback
