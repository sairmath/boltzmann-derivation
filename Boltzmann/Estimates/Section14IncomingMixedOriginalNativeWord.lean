module

public import Boltzmann.Estimates.Section14IncomingMixedNativeSeam
public import Boltzmann.Estimates.Section14IncomingMixedCopiedBoundary
public import Boltzmann.Estimates.Prop1217ActualIncomingMixedNativeJointKernel
public import Boltzmann.Molecule.ActualOneFixedTopSource
public import Boltzmann.Molecule.ActualOneAtomMixedOFixedEvaluation
public import Boltzmann.Molecule.Definition93TwoAtomBackwardPairExpansion
public import Boltzmann.Molecule.Definition814GeneralCutRawStateRecovery

/-!
# The original incoming mixed source on its genuine native cut word

Expand the independently defined original backward slice at EACH supplied
mixed fixed tuple. The existing actual singleton retained-top law is the
free outer source; the independently defined mixed O source is the fixed
tail at the SAME standard copied tuple. Original phase and clock readers
stay literal. Consumer: incoming33A SAME-Q source in14.28/P6.1.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere
open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open Section14IncomingMixedNativeShapes Section14IncomingMixedNativeSeam Section14IncomingMixedCopiedBoundary
open IncomingOMixedTopChart IncomingOMixedActualPairReadback OrientedTwoAtomSchedule
open RetainedFixedTopDisintegration RegularJointBackwardAssembly ActualOneFixedTopSource
open ActualFullOneAtomSource SingleAtomRawStateExt
open BackwardPrefixBase BackwardPrefixSuccessor BackwardPrefixReadback TerminalFixedTopRawSurface
open TerminalRawAppendReadback TwoAtomBackwardPairExpansion CollisionJointReversal
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutOutputCarriers
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutOrderedCoordinates
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open GeneralCutOutputScheduleAlignment TerminalCutSchedule GeneralCutRawStateRecovery
open scoped ENNReal ProbabilityTheory
noncomputable section
attribute [local instance 2000] Fintype.ofFinite

private theorem incoming_two_pair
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
    (epsilon : ℝ) (phases : PhasePoint d × (PhasePoint d × PhasePoint d))
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    let two := atomCount_eq_two F G different exhaustive
    let first := Fin.cast two.symm (0 : Fin 2)
    let last := Fin.cast two.symm (1 : Fin 2)
    let firstOwners := actualBottomOwnerPair schedule presentations first
    let lastOwners := actualBottomOwnerPair schedule presentations last
    let topChart := originalTopTripleChart data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond secondBond noEmpty d
    let backward : AtomKind → Kernel (PhasePoint d × PhasePoint d)
        (ℝ × (PhasePoint d × PhasePoint d)) :=
      fun kind => match kind with
      | .C => reverseContactKernel d epsilon
      | .O => (definition73RegularContactKernel d .O).comap
          (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
          (measurable_const.prodMk measurable_id)
    let top := topChart.symm phases
    (∫⁻ state, Q state ∂backwardRegularStateKernel schedule wellFormed.linePathWellFormed
      presentations epsilon top) =
    ∫⁻ backF : ℝ × (PhasePoint d × PhasePoint d),
      let previous := Function.update (Function.update top lastOwners.1 backF.2.1)
        lastOwners.2 backF.2.2
      ∫⁻ backG : ℝ × (PhasePoint d × PhasePoint d),
        Q (terminalRawChart schedule wellFormed.linePathWellFormed
          presentations last two.symm
          (definition73GrowingHistoryAppend 1
            (definition73GrowingHistoryAppend 0
              (backwardZeroHistory wellFormed.linePathWellFormed
                (Function.update (Function.update previous firstOwners.1 backG.2.1)
                  firstOwners.2 backG.2.2),
                ((definition73PhasePairAtSlot backF.2 slot, phases.2.2), backG.1)),
              ((phases.1, phases.2.1), backF.1))))
        ∂backward (data.incidence.atomKind G)
          (definition73PhasePairAtSlot backF.2 slot, phases.2.2)
      ∂backward (data.incidence.atomKind F) (phases.1, phases.2.1) := by
  intro two first last firstOwners lastOwners topChart backward top
  let hp := wellFormed.linePathWellFormed
  have readers := schedule_and_actual_pair_readbacks data wellFormed F G different
    exhaustive presentations slot bond bondForm uniqueBond firstBond secondBond noEmpty
    schedule phases
  have firstAtom : schedule.atomAt first = G := readers.1
  have lastAtom : schedule.atomAt last = F := readers.2.1
  have lastRead : actualTopOutputPair schedule presentations last top =
      (phases.1, phases.2.1) := readers.2.2.1
  have firstRead (bottomF : PhasePoint d × PhasePoint d) :
      actualTopOutputPair schedule presentations first
        (Function.update (Function.update top lastOwners.1 bottomF.1)
          lastOwners.2 bottomF.2) =
        (definition73PhasePairAtSlot bottomF slot, phases.2.2) :=
    readers.2.2.2 bottomF
  have hTest : Measurable Q := hQ
  have expansion := lintegral_backwardRegularStateKernel_two_pair
    schedule hp presentations two epsilon top hTest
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

private theorem singleton_seed_update
    {M : RawIncidence} {d : ℕ} (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily)
    (atom : M.Atom) (only : ∀ other : M.Atom, other = atom)
    (bottomShape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (p atom).bottomEdgeAtSlot 0 ∨ edge = (p atom).bottomEdgeAtSlot 1)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (incoming : PhasePoint d × PhasePoint d) (output : Definition73LocalPhaseTimeOutput d)
    (inputRead : (p atom).incomingPhasePair state.1 = incoming)
    (outputRead : (p atom).kernelOutputCoordinates state = output) :
    state = (p atom).updateAllEdgePhaseTimeState
      (definition73BottomSeed ((bottomPairChart d path (p atom) bottomShape).symm incoming)) output := by
  let seed := definition73BottomSeed
    ((bottomPairChart d path (p atom) bottomShape).symm incoming)
  let target := (p atom).updateAllEdgePhaseTimeState seed output
  have targetInput : (p atom).incomingPhasePair target.1 = incoming := by
    calc
      _ = (p atom).incomingPhasePair seed.1 := by
        apply Prod.ext
        · exact (p atom).updateOutgoingAllEdgePhase_apply_bottomEnd path seed.1 output.1
            ((p atom).bottomEdgeAtSlot 0) ((bottomShape _).mpr (Or.inl rfl))
        · exact (p atom).updateOutgoingAllEdgePhase_apply_bottomEnd path seed.1 output.1
            ((p atom).bottomEdgeAtSlot 1) ((bottomShape _).mpr (Or.inr rfl))
      _ = _ := bottomPairChart_symm_incoming d path (p atom) bottomShape incoming
  have inputEq : (p atom).incomingPhasePair state.1 = (p atom).incomingPhasePair target.1 :=
    inputRead.trans targetInput.symm
  apply rawState_eq_of_singleAtom path p atom only state target inputEq
  · exact (congrArg Prod.fst outputRead).trans
      ((p atom).updateAllEdgePhaseTimeState_outgoingPhasePair path seed output).symm
  · exact (congrArg Prod.snd outputRead).trans
      ((p atom).updateAllEdgePhaseTimeState_time_self seed output).symm
  · intro bottom _empty
    rcases (bottomShape bottom.val).mp bottom.property with first | second
    · rw [first]
      exact congrArg Prod.fst inputEq
    · rw [second]
      exact congrArg Prod.snd inputEq

private theorem singleton_backward_seed_update
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (one : M.atomCount = 1)
    (bottomShape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (p (schedule.atomAt ⟨0, by omega⟩)).bottomEdgeAtSlot 0 ∨
      edge = (p (schedule.atomAt ⟨0, by omega⟩)).bottomEdgeAtSlot 1)
    (top : Definition73LinePhaseConfiguration d M)
    (incoming outgoing : PhasePoint d × PhasePoint d) (time : ℝ) :
    let index : Fin M.atomCount := ⟨0, by omega⟩
    let atom := schedule.atomAt index
    let owners := actualBottomOwnerPair schedule p index
    let bottom := Function.update (Function.update top owners.1 incoming.1) owners.2 incoming.2
    terminalRawChart schedule path p index one.symm
      (definition73GrowingHistoryAppend 0 (backwardZeroHistory path bottom, (outgoing, time))) =
      (p atom).updateAllEdgePhaseTimeState
        (definition73BottomSeed ((bottomPairChart d path (p atom) bottomShape).symm incoming))
        (outgoing, time) := by
  intro index atom owners bottom
  have only (other : M.Atom) : other = atom := by
    apply schedule.indexOf_injective
    apply Fin.ext
    have bounded := (schedule.indexOf other).isLt
    change (schedule.indexOf other).val = (schedule.indexOf (schedule.atomAt index)).val
    rw [schedule.indexOf_atomAt]
    omega
  apply singleton_seed_update path p atom only bottomShape
  · have input := terminalRawChart_append_incoming schedule path p index one.symm
      (backwardZeroHistory path bottom) (outgoing, time)
    change (p atom).incomingPhasePair _ =
      (schedule.definition73GrowingLivePhaseReader path p 0 (by omega)
          (backwardZeroHistory path bottom) owners.1,
        schedule.definition73GrowingLivePhaseReader path p 0 (by omega)
          (backwardZeroHistory path bottom) owners.2) at input
    rw [actualZeroLive_backwardZeroHistory] at input
    exact input.trans (LiveLineJointReversal.update_pair owners.1 owners.2
      (actualBottomOwnerPair_distinct schedule path p index) top incoming)
  · exact terminalRawChart_append_output schedule path p index one.symm
      (backwardZeroHistory path bottom) (outgoing, time)


/-- EACH original mixed fixed tuple has its unchanged original Q on the
genuine actual free/fixed word at the SAME standard copied boundary. -/
theorem section14_incoming_mixed_original_native_word
    {d : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge, data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (p F).bottomEdgeAtSlot slot = bond)
    (secondBond : (p G).topEdgeAtSlot 0 = bond)
    (fixedShape : ∀ edge, edge ∈ data.incidence.fixedEndEdges ↔
      edge = (p F).topEdgeAtSlot 0 ∨ edge = (p G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (kind : data.incidence.atomKind G = .O) (epsilon : ℝ) :
    let free := (generalCutOutputData data wf {F} true).incidence
    let fixed := (generalCutOutputData data wf {F} false).incidence
    let wholeP := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed wf.parentAcyclic {F} p
    let freeP := generalCutOutputBranchPresentationFamily data wf {F} true wholeP
    let fixedP := generalCutOutputBranchPresentationFamily data wf {F} false wholeP
    let wholeSchedule := originalRankWholeCutSchedule data wf {F} schedule
    let freeSchedule := generalCutOutputSchedule data wf {F} true wholeSchedule
    let fixedSchedule := generalCutOutputSchedule data wf {F} false wholeSchedule
    let chart := IncomingOMixedFixedPairVolume.fixedPairChart data wf F G p fixedShape d
    let copied := fun originalFixed
      (freeState : Definition73AllEdgeRealAssociatedVariables d free) =>
      generalCutOutputFixedParameters data wf {F} d false
        (generalCutFixedPhaseFromFree data wf {F} d originalFixed
          (definition73RestrictStarPhase d free freeState.1))
    ∃ K : Kernel (Definition73FixedPhaseConfiguration d fixed)
        (Definition73AllEdgeRealAssociatedVariables d fixed),
      IsSFiniteKernel K ∧
      (∀ T : Definition73FixedPhaseConfiguration d fixed ×
          Definition73AllEdgeRealAssociatedVariables d fixed → ℝ≥0∞,
        Measurable T →
        (∫⁻ state, T (definition73RestrictFixedPhase d fixed state.1, state)
          ∂fixedSchedule.definition73ScheduledRegularJointMeasure fixedP epsilon) =
          ∫⁻ boundary, ∫⁻ state, T (boundary, state) ∂K boundary ∂volume) ∧
      ∀ (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
        (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞), Measurable Q →
        (∫⁻ state, Q state
          ∂(volume : Measure (PhasePoint d)).bind (fun second =>
            backwardRegularStateKernel schedule wf.linePathWellFormed p epsilon
              ((originalTopTripleChart data wf F G different exhaustive p
                bond bondForm uniqueBond secondBond noEmpty d).symm
                ((chart originalFixed).1, (second, (chart originalFixed).2))))) =
        ∫⁻ freeState, ∫⁻ fixedState,
          Q (recoverOriginalCutPair data wf {F} d (freeState, fixedState))
          ∂K (copied originalFixed freeState)
          ∂retainedFixedTopKernel freeSchedule
            (generalCutOutputData_wellFormed data wf {F} true).linePathWellFormed freeP epsilon
            (fun _ => (chart originalFixed).1) := by
  intro free fixed wholeP freeP fixedP wholeSchedule freeSchedule fixedSchedule chart copied
  let freePath := (generalCutOutputData_wellFormed data wf {F} true).linePathWellFormed
  let fixedPath := (generalCutOutputData_wellFormed data wf {F} false).linePathWellFormed
  have freeOne : free.atomCount = 1 := OrientedTwoAtomCutCarriers.actual_output_atomCount data wf F G different exhaustive true
  have fixedOne : fixed.atomCount = 1 := OrientedTwoAtomCutCarriers.actual_output_atomCount data wf F G different exhaustive false
  let freeIndex : Fin free.atomCount := ⟨0, by omega⟩
  let freeAtom := freeSchedule.atomAt freeIndex
  let fixedAtom := fixedSchedule.atomAt (Fin.cast fixedOne.symm (0 : Fin 1))
  let freeBottom := OrientedTwoAtomCutCarriers.actual_output_bottom_shape data wf F G exhaustive noEmpty true freeAtom (freeP freeAtom)
  let freeTop := actual_incoming_free_top_shape data wf F noEmpty freeAtom (freeP freeAtom)
  let freeFixed := actual_incoming_free_fixed_iff_top_zero data wf F G different p 1 fixedShape freeAtom
  let fixedBottom := OrientedTwoAtomCutCarriers.actual_output_bottom_shape data wf F G exhaustive noEmpty false fixedAtom (fixedP fixedAtom)
  let fixedShapeOutput := actual_incoming_fixed_tail_boundary data wf F G different exhaustive p slot bond
    bondForm uniqueBond firstBond secondBond fixedShape fixedAtom
  have atF : (generalCutOutputAtomEquiv data wf {F} true freeAtom).val = F :=
    Finset.mem_singleton.mp (of_decide_eq_true (generalCutOutputAtomEquiv data wf {F} true freeAtom).property)
  have atG : (generalCutOutputAtomEquiv data wf {F} false fixedAtom).val = G := by
    have absent := of_decide_eq_false (generalCutOutputAtomEquiv data wf {F} false fixedAtom).property
    rcases exhaustive (generalCutOutputAtomEquiv data wf {F} false fixedAtom).val with one | other
    · exact False.elim (absent (Finset.mem_singleton.mpr one))
    · exact other
  have freeKind : free.atomKind freeAtom = data.incidence.atomKind F := by
    rw [generalCutOutput_atomKind]
    change data.incidence.atomKind (generalCutOutputAtomEquiv data wf {F} true freeAtom).val = _
    rw [atF]
  have fixedKind : fixed.atomKind fixedAtom = .O := by
    rw [generalCutOutput_atomKind]
    change data.incidence.atomKind (generalCutOutputAtomEquiv data wf {F} false fixedAtom).val = _
    rw [atG, kind]
  let K := ActualOneAtomMixedOFixedEvaluation.mixedFixedKernel (d := d) fixedSchedule fixedPath fixedP fixedOne
    fixedBottom fixedShapeOutput epsilon
  letI := (fixedP fixedAtom).isSFiniteKernel_definition73RawAtomStateKernel (d := d) epsilon
  have finite : IsSFiniteKernel K := by dsimp only [K, ActualOneAtomMixedOFixedEvaluation.mixedFixedKernel]; infer_instance
  refine ⟨K, finite, ?_, ?_⟩
  · intro T hT
    exact ActualOneAtomMixedOFixedEvaluation.lintegral_joint_allFixed_test_eq_mixedFixedKernel
      fixedSchedule fixedPath fixedP fixedOne fixedBottom fixedShapeOutput fixedKind epsilon hT
  · intro originalFixed Q hQ
    let boundary := chart originalFixed
    let owners := actualBottomOwnerPair freeSchedule freeP freeIndex
    let first : FixedTopEdge free := ⟨⟨(freeP freeAtom).topEdgeAtSlot 0, (freeTop _).mpr (Or.inl rfl)⟩,
      (freeFixed _).mpr rfl⟩
    let freeFullTop := fun second : PhasePoint d =>
      (topSplit freePath).symm ((fun _ => boundary.1), fun _ => second)
    let freeDecode := fun (second : PhasePoint d) (backF : ℝ × (PhasePoint d × PhasePoint d)) =>
      terminalRawChart freeSchedule freePath freeP freeIndex freeOne.symm
        (definition73GrowingHistoryAppend 0
          (backwardZeroHistory freePath
            (Function.update (Function.update (freeFullTop second) owners.1 backF.2.1) owners.2 backF.2.2),
            ((boundary.1, second), backF.1)))
    let backwardF : Kernel (PhasePoint d × PhasePoint d) (ℝ × (PhasePoint d × PhasePoint d)) :=
      match data.incidence.atomKind F with
      | .C => reverseContactKernel d epsilon
      | .O => (definition73RegularContactKernel d .O).comap
          (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair)) (measurable_const.prodMk measurable_id)
    let two := atomCount_eq_two F G different exhaustive
    let originalFirst := Fin.cast two.symm (0 : Fin 2)
    let originalLast := Fin.cast two.symm (1 : Fin 2)
    let firstOwners := actualBottomOwnerPair schedule p originalFirst
    let lastOwners := actualBottomOwnerPair schedule p originalLast
    let originalTop := fun second : PhasePoint d => (originalTopTripleChart data wf F G different exhaustive p
      bond bondForm uniqueBond secondBond noEmpty d).symm (boundary.1, (second, boundary.2))
    let originalDecode := fun (second : PhasePoint d)
        (backF backG : ℝ × (PhasePoint d × PhasePoint d)) =>
      let previous := Function.update (Function.update (originalTop second) lastOwners.1 backF.2.1) lastOwners.2 backF.2.2
      terminalRawChart schedule wf.linePathWellFormed p originalLast two.symm
        (definition73GrowingHistoryAppend 1
          (definition73GrowingHistoryAppend 0
            (backwardZeroHistory wf.linePathWellFormed
              (Function.update (Function.update previous firstOwners.1 backG.2.1) firstOwners.2 backG.2.2),
              ((definition73PhasePairAtSlot backF.2 slot, boundary.2), backG.1)),
            ((boundary.1, second), backF.1)))
    let test := fun freeState => ∫⁻ fixedState,
      Q (recoverOriginalCutPair data wf {F} d (freeState, fixedState)) ∂K (copied originalFixed freeState)
    have hcopied : Measurable (copied originalFixed) :=
      (measurable_generalCutOutputFixedParameters data wf {F} d false).comp
        ((measurable_generalCutFixedPhaseFromFree data wf {F} d originalFixed).comp
          ((measurable_definition73RestrictStarPhase d free).comp measurable_fst))
    have htest : Measurable test :=
      (hQ.comp (measurable_recoverOriginalCutPair data wf {F} d)).lintegral_kernel_prod_right'
        (κ := K.comap (copied originalFixed) hcopied)
    have localLaw (second : PhasePoint d) :
        (∫⁻ state, Q state ∂backwardRegularStateKernel schedule wf.linePathWellFormed p epsilon (originalTop second)) =
        ∫⁻ backF, ∫⁻ backG, Q (originalDecode second backF backG)
          ∂definition73RegularContactKernel d .O (epsilon, (definition73PhasePairAtSlot backF.2 slot, boundary.2))
          ∂backwardF (boundary.1, second) := by
      simpa only [kind, Kernel.comap_apply] using incoming_two_pair data wf F G different exhaustive p slot
        bond bondForm uniqueBond firstBond secondBond noEmpty schedule epsilon (boundary.1, (second, boundary.2)) hQ
    apply Eq.symm
    calc
      _ = ∫⁻ second : PhasePoint d, ∫⁻ backF, test (freeDecode second backF)
          ∂backwardF (boundary.1, second) ∂volume := by
        have law := ActualOneFixedTopSource.lintegral_retainedFixedTopKernel_eq_local
          freeSchedule freePath freeP freeOne freeTop freeFixed epsilon (fun _ => boundary.1) htest
        change (∫⁻ state, test state
          ∂retainedFixedTopKernel freeSchedule freePath freeP epsilon (fun _ => boundary.1)) =
          ∫⁻ second : PhasePoint d, ∫⁻ backF, test (freeDecode second backF)
            ∂(match free.atomKind freeAtom with
              | .C => reverseContactKernel d epsilon
              | .O => (definition73RegularContactKernel d .O).comap
                  (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
                  (measurable_const.prodMk measurable_id)) (boundary.1, second) at law
        rw [freeKind] at law
        exact law
      _ = ∫⁻ second : PhasePoint d, ∫⁻ state, Q state
          ∂backwardRegularStateKernel schedule wf.linePathWellFormed p epsilon (originalTop second) ∂volume := by
        apply lintegral_congr
        intro second
        rw [localLaw second]
        apply lintegral_congr
        intro backF
        let eta := freeDecode second backF
        let phi := (definition73PhasePairAtSlot backF.2 slot, boundary.2)
        let nativeFree := (freeP freeAtom).updateAllEdgePhaseTimeState
          (definition73BottomSeed ((bottomPairChart d freePath (freeP freeAtom) freeBottom).symm backF.2))
          ((boundary.1, second), backF.1)
        have etaEq : eta = nativeFree := singleton_backward_seed_update
          freeSchedule freePath freeP freeOne freeBottom (freeFullTop second) backF.2 (boundary.1, second) backF.1
        have cutoff : eta.1 ((freeP freeAtom).topEdgeAtSlot 0) = boundary.1 := by
          rw [etaEq]
          exact (freeP freeAtom).updateAllEdgePhaseTimeState_phase_apply_topEdgeAtSlot freePath _ _ 0
        have etaInput : (freeP freeAtom).incomingPhasePair eta.1 = backF.2 := by
          rw [etaEq]
          apply Prod.ext
          · exact ((freeP freeAtom).updateOutgoingAllEdgePhase_apply_bottomEnd freePath _ _ _
              ((freeBottom _).mpr (Or.inl rfl))).trans
                (congrArg Prod.fst (bottomPairChart_symm_incoming d freePath (freeP freeAtom) freeBottom backF.2))
          · exact ((freeP freeAtom).updateOutgoingAllEdgePhase_apply_bottomEnd freePath _ _ _
              ((freeBottom _).mpr (Or.inr rfl))).trans
                (congrArg Prod.snd (bottomPairChart_symm_incoming d freePath (freeP freeAtom) freeBottom backF.2))
        obtain ⟨firstFixed, secondFixed, readCopied⟩ := actual_incoming_copied_pair data wf F G different exhaustive p
          slot bond bondForm uniqueBond firstBond secondBond fixedShape noEmpty schedule freeAtom fixedAtom
        let nativeChart := ActualOneAtomMixedOFixedSource.fixedPairChart d fixedPath (fixedP fixedAtom) fixedShapeOutput
        have copiedPair : nativeChart (copied originalFixed eta) = phi := by
          have pair := readCopied originalFixed eta cutoff
          rw [etaInput] at pair
          exact pair
        let nativeSeed := definition73BottomSeed ((bottomPairChart d fixedPath (fixedP fixedAtom) fixedBottom).symm phi)
        have tailEq : K (copied originalFixed eta) =
            (definition73PhaseTimeRegularContactKernel d .O (epsilon, phi)).map
              (fun output => (fixedP fixedAtom).updateAllEdgePhaseTimeState nativeSeed output) := by
          change (fixedP fixedAtom).definition73RawAtomStateKernel epsilon
            (definition73BottomSeed ((bottomPairChart d fixedPath (fixedP fixedAtom) fixedBottom).symm
              (nativeChart (copied originalFixed eta)))) = _
          rw [copiedPair, (fixedP fixedAtom).definition73RawAtomStateKernel_apply,
            (fixedP fixedAtom).definition73RawAtomPhaseTimeKernel_apply,
            bottomPairChart_symm_incoming, fixedKind]
        change (∫⁻ fixedState, Q (recoverOriginalCutPair data wf {F} d (eta, fixedState))
          ∂K (copied originalFixed eta)) = _
        by_cases contact : ∃ time ∈ definition73IncomingTimes
            (phi.1.1 - phi.2.1) (phi.1.2 - phi.2.2),
            ‖phi.1.1 - phi.2.1 + time • (phi.1.2 - phi.2.2)‖ = epsilon
        · obtain ⟨time, strict, radius⟩ := contact
          have hupdate : Measurable (fun output => (fixedP fixedAtom).updateAllEdgePhaseTimeState nativeSeed output) :=
            (fixedP fixedAtom).measurable_updateAllEdgePhaseTimeState.comp (measurable_const.prodMk measurable_id)
          rw [tailEq, definition73PhaseTimeRegularContactKernel_eq_dirac .O phi strict radius,
            Measure.map_dirac' hupdate, lintegral_dirac,
            definition73RegularContactKernel_eq_dirac .O phi strict radius, lintegral_dirac]
          change Q (recoverOriginalCutPair data wf {F} d
            (eta, (fixedP fixedAtom).updateAllEdgePhaseTimeState nativeSeed (phi, time))) =
            Q (originalDecode second backF (time, phi))
          have decode := incoming_mixed_joint_two_backward_readback data wf F G different exhaustive p slot bond
            bondForm uniqueBond firstBond secondBond noEmpty schedule (boundary.1, (second, boundary.2))
            freeAtom fixedAtom backF.2 backF.1 time
          change GeneralCutOutputKernelComposition.generalCutJointOutputState data wf {F}
            (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic {F}
              (originalDecode second backF (time, phi))) =
            (nativeFree, (fixedP fixedAtom).updateAllEdgePhaseTimeState nativeSeed (phi, time)) at decode
          rw [← etaEq] at decode
          have recovery := recoverOriginalCutPair_read data wf {F} d (originalDecode second backF (time, phi))
          exact congrArg Q ((congrArg (recoverOriginalCutPair data wf {F} d) decode).symm.trans recovery)
        · rw [tailEq, definition73PhaseTimeRegularContactKernel_eq_zero .O epsilon phi contact,
            Measure.map_zero, lintegral_zero_measure,
            definition73RegularContactKernel_eq_zero .O epsilon phi contact, lintegral_zero_measure]
      _ = _ := by
        let backward := backwardRegularStateKernel (d := d) schedule wf.linePathWellFormed p epsilon
        have htop : Measurable originalTop := (originalTopTripleChart data wf F G different exhaustive p
          bond bondForm uniqueBond secondBond noEmpty d).symm.measurable.comp
          (measurable_const.prodMk (measurable_id.prodMk measurable_const))
        change _ = ∫⁻ state, Q state ∂(volume : Measure (PhasePoint d)).bind
          (fun second => backward (originalTop second))
        exact (Measure.lintegral_bind (m := (volume : Measure (PhasePoint d)))
          (backward.measurable.comp htop).aemeasurable hQ.aemeasurable).symm

end
end Boltzmann.HardSphere
