module

public import Boltzmann.Molecule.Definition93OriginalTwoTopComplementChart
public import Boltzmann.Molecule.Definition93OriginalTwoTopFixedPairVolume
public import Boltzmann.Molecule.Definition93TwoAtomBackwardPairExpansion
public import Boltzmann.Molecule.Definition93OutgoingTwoAtomSchedule

/-!
# Original two-fixed-top source at the serial first F branch



Locked arXiv:2408.07818v3, Proposition 9.3(1), printed pages 78--79.
The ORIGINAL fixed ends are F.top0 and G.top1, and the ORIGINAL unique
bond is G.top0 = F.bottom0. Neither the fixed flags, ordered branches,
atom kinds nor the supplied schedule are changed.

The sole complementary original top is F.top1. Its native phase is the
second coordinate of the actual F backward input, whose first coordinate
is the supplied F.top0. The literal update of F's FIRST owner gives G
the dependent input (backF.bottom0, supplied G.top1). Owner distinctness
is derived from line-path well-formedness; G.top1 is proved unchanged by
both owner updates. The complete original terminal decoder retains every
edge, both signed clocks, and the SAME arbitrary nonnegative joint test.

This algebraic source identity allows either original atom kind and any
real epsilon or natural dimension. In the physical regular {33A} case,
an O atom with this serial fixed-end/bond pair is excluded by regularity;
the theorem does not invent such a regularity assumption or an analytic
gain for that excluded case. It is not a molecule-wide reversal, a
fixed-flag retagging, or a complete Proposition 9.3 bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalTwoTopSerialActualPairSource

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration OriginalTwoTopComplementChart
open OriginalTwoTopFixedPairVolume OrientedTwoAtomSchedule
open BackwardPrefixBase BackwardPrefixSuccessor TwoAtomBackwardPairExpansion
open RegularJointBackwardAssembly TerminalFixedTopRawSurface CollisionJointReversal
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem actual_pair_readbacks
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ original : data.incidence.Atom, original = F ∨ original = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 0 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (fixed : FixedTopPhase d data.incidence) (phase : PhasePoint d) :
    let two := atomCount_eq_two F G different exhaustive
    let first := Fin.cast two.symm (0 : Fin 2)
    let last := Fin.cast two.symm (1 : Fin 2)
    let owners := actualBottomOwnerPair schedule presentations last
    let fixedF : FixedTopEdge data.incidence :=
      ⟨⟨(presentations F).topEdgeAtSlot 0,
        fixedEnd_isTopEnd data F G presentations fixed_shape _
          ((fixed_shape _).mpr (Or.inl rfl))⟩, (fixed_shape _).mpr (Or.inl rfl)⟩
    let fixedG : FixedTopEdge data.incidence :=
      ⟨⟨(presentations G).topEdgeAtSlot 1,
        fixedEnd_isTopEnd data F G presentations fixed_shape _
          ((fixed_shape _).mpr (Or.inr rfl))⟩, (fixed_shape _).mpr (Or.inr rfl)⟩
    let top := (topSplit wellFormed.linePathWellFormed).symm (fixed, fun _ => phase)
    actualTopOutputPair schedule presentations last top = (fixed fixedF, phase) ∧
      ∀ bottomF : PhasePoint d × PhasePoint d,
        actualTopOutputPair schedule presentations first
          (Function.update (Function.update top owners.1 bottomF.1) owners.2 bottomF.2) =
          (bottomF.1, fixed fixedG) := by
  let hp := wellFormed.linePathWellFormed
  let two := atomCount_eq_two F G different exhaustive
  let first := Fin.cast two.symm (0 : Fin 2)
  let last := Fin.cast two.symm (1 : Fin 2)
  let owners := actualBottomOwnerPair schedule presentations last
  let fixedF : FixedTopEdge data.incidence :=
    ⟨⟨(presentations F).topEdgeAtSlot 0,
      fixedEnd_isTopEnd data F G presentations fixed_shape _
        ((fixed_shape _).mpr (Or.inl rfl))⟩, (fixed_shape _).mpr (Or.inl rfl)⟩
  let fixedG : FixedTopEdge data.incidence :=
    ⟨⟨(presentations G).topEdgeAtSlot 1,
      fixedEnd_isTopEnd data F G presentations fixed_shape _
        ((fixed_shape _).mpr (Or.inr rfl))⟩, (fixed_shape _).mpr (Or.inr rfl)⟩
  let top := (topSplit hp).symm (fixed, fun _ => phase)
  let complement := complementTopLineEquiv data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond fixed_shape noEmpty
  let fixedLine := data.incidence.lineOfEdge ((presentations G).topEdgeAtSlot 1)
  have scheduleRead := OutgoingTwoAtomSchedule.schedule_indices_and_atoms
    hp schedule G F different.symm (fun original => (exhaustive original).symm)
    presentations 0 (secondBond.trans firstBond.symm)
  have firstAtom : schedule.atomAt first = G := scheduleRead.2.2.1
  have lastAtom : schedule.atomAt last = F := scheduleRead.2.2.2
  have split := (topSplit (d := d) hp).apply_symm_apply
    (fixed, (fun _ : ComplementTopLine hp => phase))
  rw [topSplit_apply] at split
  have firstFixedRead : top (data.incidence.lineOfEdge fixedF.val.val) = fixed fixedF :=
    congrFun (congrArg Prod.fst split) fixedF
  have lastFixedRead : top fixedLine = fixed fixedG :=
    congrFun (congrArg Prod.fst split) fixedG
  have complementRead : top (complement ()).val = phase :=
    congrFun (congrArg Prod.snd split) (complement ())
  have ownerFirst : owners.1 = data.incidence.lineOfEdge fixedF.val.val := by
    change data.incidence.lineOfEdge
      (data.incidence.portEdge (presentations (schedule.atomAt last)).bottomFirst) = _
    rw [lastAtom]
    exact (presentations F).first_serial.2.2
  have ownerSecond : owners.2 = (complement ()).val := by
    change data.incidence.lineOfEdge
      (data.incidence.portEdge (presentations (schedule.atomAt last)).bottomSecond) = _
    rw [lastAtom]
    exact (presentations F).second_serial.2.2.trans
      (complementTopLineEquiv_val data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond fixed_shape noEmpty).symm
  have fixedLine_ne_first : fixedLine ≠ data.incidence.lineOfEdge fixedF.val.val := by
    intro equal
    have sameTop := congrArg hp.lineEnds.topEndOf equal
    change hp.lineEnds.topEndOf (data.incidence.lineOfEdge fixedG.val.val) =
      hp.lineEnds.topEndOf (data.incidence.lineOfEdge fixedF.val.val) at sameTop
    rw [hp.lineEnds.topEndOf_lineOfEdge fixedG.val,
      hp.lineEnds.topEndOf_lineOfEdge fixedF.val] at sameTop
    have same : (G, (1 : Fin 2)) = (F, (0 : Fin 2)) :=
      RawIncidence.definition73TopEdgeAtSlot_injective hp presentations
        (congrArg Subtype.val sameTop)
    exact different (congrArg Prod.fst same).symm
  have fixedLineFixed : (hp.lineEnds.topEndOf fixedLine).val ∈
      data.incidence.fixedEndEdges := by
    change (hp.lineEnds.topEndOf (data.incidence.lineOfEdge fixedG.val.val)).val ∈ _
    rw [hp.lineEnds.topEndOf_lineOfEdge fixedG.val]
    exact fixedG.property
  have fixedLine_ne_second : fixedLine ≠ (complement ()).val := by
    intro equal
    apply (complement ()).property
    rw [← equal]
    exact fixedLineFixed
  have ownersDistinct : owners.1 ≠ owners.2 :=
    actualBottomOwnerPair_distinct schedule hp presentations last
  have sharedOwner : (actualBottomOwnerPair schedule presentations first).1 = owners.1 := by
    change data.incidence.lineOfEdge
      (data.incidence.portEdge (presentations (schedule.atomAt first)).bottomFirst) =
      data.incidence.lineOfEdge
        (data.incidence.portEdge (presentations (schedule.atomAt last)).bottomFirst)
    rw [firstAtom, lastAtom]
    exact (presentations G).first_serial.2.2.trans
      (congrArg data.incidence.lineOfEdge (secondBond.trans firstBond.symm))
  have remainingOwner : (actualBottomOwnerPair schedule presentations first).2 = fixedLine := by
    change data.incidence.lineOfEdge
      (data.incidence.portEdge (presentations (schedule.atomAt first)).bottomSecond) = fixedLine
    rw [firstAtom]
    exact (presentations G).second_serial.2.2
  change actualTopOutputPair schedule presentations last top = (fixed fixedF, phase) ∧
    ∀ bottomF : PhasePoint d × PhasePoint d,
      actualTopOutputPair schedule presentations first
        (Function.update (Function.update top owners.1 bottomF.1) owners.2 bottomF.2) =
        (bottomF.1, fixed fixedG)
  constructor
  · change (top owners.1, top owners.2) = (fixed fixedF, phase)
    rw [ownerFirst, ownerSecond]
    exact Prod.ext firstFixedRead complementRead
  · intro bottomF
    unfold actualTopOutputPair
    apply Prod.ext
    · rw [sharedOwner]
      have readFirst := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1)
        (LiveLineJointReversal.update_pair owners.1 owners.2 ownersDistinct top bottomF)
      exact readFirst
    · rw [remainingOwner]
      exact (LiveLineJointReversal.update_spectator owners.1 owners.2 top bottomF fixedLine
        (by rw [ownerFirst]; exact fixedLine_ne_first)
        (by rw [ownerSecond]; exact fixedLine_ne_second)).trans lastFixedRead

/-- At the literal serial F.bottom0/G.top0 bond, the original two-fixed-TOP
source is one native complementary phase followed by the actual F and G
backward laws. G receives the recovered FIRST F phase, not an independent
coordinate. The full original decoder, test and signed clocks are unchanged. -/
theorem lintegral_retainedFixedTopKernel_two_contact_pair
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ original : data.incidence.Atom, original = F ∨ original = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 0 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization) (epsilon : ℝ)
    (fixed : FixedTopPhase d data.incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    let two := atomCount_eq_two F G different exhaustive
    let first := Fin.cast two.symm (0 : Fin 2)
    let last := Fin.cast two.symm (1 : Fin 2)
    let firstOwners := actualBottomOwnerPair schedule presentations first
    let lastOwners := actualBottomOwnerPair schedule presentations last
    let fixedF : FixedTopEdge data.incidence :=
      ⟨⟨(presentations F).topEdgeAtSlot 0,
        fixedEnd_isTopEnd data F G presentations fixed_shape _
          ((fixed_shape _).mpr (Or.inl rfl))⟩, (fixed_shape _).mpr (Or.inl rfl)⟩
    let fixedG : FixedTopEdge data.incidence :=
      ⟨⟨(presentations G).topEdgeAtSlot 1,
        fixedEnd_isTopEnd data F G presentations fixed_shape _
          ((fixed_shape _).mpr (Or.inr rfl))⟩, (fixed_shape _).mpr (Or.inr rfl)⟩
    let backward : AtomKind → Kernel (PhasePoint d × PhasePoint d)
        (ℝ × (PhasePoint d × PhasePoint d)) :=
      fun kind => match kind with
      | .C => reverseContactKernel d epsilon
      | .O => (definition73RegularContactKernel d .O).comap
          (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
          (measurable_const.prodMk measurable_id)
    (∫⁻ state, Q state ∂retainedFixedTopKernel schedule wellFormed.linePathWellFormed
      presentations epsilon fixed) =
      ∫⁻ phase : PhasePoint d,
        let top := (topSplit wellFormed.linePathWellFormed).symm (fixed, fun _ => phase)
        ∫⁻ backF : ℝ × (PhasePoint d × PhasePoint d),
          let previous := Function.update (Function.update top lastOwners.1 backF.2.1)
            lastOwners.2 backF.2.2
          ∫⁻ backG : ℝ × (PhasePoint d × PhasePoint d),
            Q (terminalRawChart schedule wellFormed.linePathWellFormed presentations last two.symm
              (definition73GrowingHistoryAppend 1
                (definition73GrowingHistoryAppend 0
                  (backwardZeroHistory wellFormed.linePathWellFormed
                    (Function.update (Function.update previous firstOwners.1 backG.2.1)
                      firstOwners.2 backG.2.2),
                    ((backF.2.1, fixed fixedG), backG.1)),
                  ((fixed fixedF, phase), backF.1))))
            ∂backward (data.incidence.atomKind G) (backF.2.1, fixed fixedG)
          ∂backward (data.incidence.atomKind F) (fixed fixedF, phase)
        ∂volume := by
  let hp := wellFormed.linePathWellFormed
  let two := atomCount_eq_two F G different exhaustive
  let first := Fin.cast two.symm (0 : Fin 2)
  let last := Fin.cast two.symm (1 : Fin 2)
  let firstOwners := actualBottomOwnerPair schedule presentations first
  let lastOwners := actualBottomOwnerPair schedule presentations last
  let fixedF : FixedTopEdge data.incidence :=
    ⟨⟨(presentations F).topEdgeAtSlot 0,
      fixedEnd_isTopEnd data F G presentations fixed_shape _
        ((fixed_shape _).mpr (Or.inl rfl))⟩, (fixed_shape _).mpr (Or.inl rfl)⟩
  let fixedG : FixedTopEdge data.incidence :=
    ⟨⟨(presentations G).topEdgeAtSlot 1,
      fixedEnd_isTopEnd data F G presentations fixed_shape _
        ((fixed_shape _).mpr (Or.inr rfl))⟩, (fixed_shape _).mpr (Or.inr rfl)⟩
  let backward : AtomKind → Kernel (PhasePoint d × PhasePoint d)
      (ℝ × (PhasePoint d × PhasePoint d)) :=
    fun kind => match kind with
    | .C => reverseContactKernel d epsilon
    | .O => (definition73RegularContactKernel d .O).comap
        (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
        (measurable_const.prodMk measurable_id)
  have scheduleRead := OutgoingTwoAtomSchedule.schedule_indices_and_atoms
    hp schedule G F different.symm (fun original => (exhaustive original).symm)
    presentations 0 (secondBond.trans firstBond.symm)
  have firstAtom : schedule.atomAt first = G := scheduleRead.2.2.1
  have lastAtom : schedule.atomAt last = F := scheduleRead.2.2.2
  calc
    _ = ∫⁻ phase : PhasePoint d, ∫⁻ state, Q state
        ∂backwardRegularStateKernel schedule hp presentations epsilon
          ((topSplit hp).symm (fixed, fun _ => phase)) ∂volume :=
      lintegral_retainedFixedTopKernel_eq_phase data wellFormed F G different exhaustive
        presentations bond bondForm uniqueBond secondBond fixed_shape noEmpty
        schedule epsilon fixed hQ
    _ = _ := by
      apply lintegral_congr
      intro phase
      let top := (topSplit hp).symm (fixed, fun _ => phase)
      have readers := actual_pair_readbacks data wellFormed F G different exhaustive
        presentations bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty
        schedule fixed phase
      have lastRead : actualTopOutputPair schedule presentations last top =
          (fixed fixedF, phase) := readers.1
      have firstRead (bottomF : PhasePoint d × PhasePoint d) :
          actualTopOutputPair schedule presentations first
            (Function.update (Function.update top lastOwners.1 bottomF.1)
              lastOwners.2 bottomF.2) = (bottomF.1, fixed fixedG) := readers.2 bottomF
      have expansion := lintegral_backwardRegularStateKernel_two_pair
        schedule hp presentations two epsilon top hQ
      change (∫⁻ state, Q state
          ∂backwardRegularStateKernel schedule hp presentations epsilon top) =
        ∫⁻ backF : ℝ × (PhasePoint d × PhasePoint d),
          let previous := Function.update (Function.update top lastOwners.1 backF.2.1)
            lastOwners.2 backF.2.2
          ∫⁻ backG : ℝ × (PhasePoint d × PhasePoint d),
            Q (terminalRawChart schedule hp presentations last two.symm
              (definition73GrowingHistoryAppend 1
                (definition73GrowingHistoryAppend 0
                  (backwardZeroHistory hp
                    (Function.update (Function.update previous firstOwners.1 backG.2.1)
                      firstOwners.2 backG.2.2),
                    (actualTopOutputPair schedule presentations first previous, backG.1)),
                  (actualTopOutputPair schedule presentations last top, backF.1))))
            ∂backward (data.incidence.atomKind (schedule.atomAt first))
              (actualTopOutputPair schedule presentations first previous)
          ∂backward (data.incidence.atomKind (schedule.atomAt last))
            (actualTopOutputPair schedule presentations last top) at expansion
      simp only [lastAtom, firstAtom, lastRead] at expansion
      refine expansion.trans ?_
      apply lintegral_congr
      intro backF
      dsimp only
      rw [firstRead backF.2]

end

end Boltzmann.Molecule.OriginalTwoTopSerialActualPairSource
