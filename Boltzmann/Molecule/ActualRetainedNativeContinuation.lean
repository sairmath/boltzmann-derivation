module

public import Boltzmann.Molecule.ActualNativeStateReconstruction
public import Boltzmann.Molecule.Definition91ActualOneFixedBottomAngular
public import Boltzmann.Molecule.ActualOneFixedTopAngular
public import Boltzmann.Molecule.Definition73TerminalRawAppendReadback
public import Boltzmann.Molecule.ActualSingleAtomComponentTopShape

/-!
# Actual retained O kernels carry the complete recovered original continuation

Use the SAME terminal presentation and copied fixed anchor. The actual tree
derives its singleton, complete bottom/top carriers and unique fixed edge.
The existing retained-source angular laws are applied to the complete
original-state/native-state test. On their actual O decoders, root recovery
is exactly the one-phase input; the original selected clock is exactly the
signed angular time. All other original roots, fixed phases and clocks stay
in the complete observable, including later dependence on the changed root.

The top decoder remains its genuine backward-history/terminalRawChart
decoder. It is not silently replaced by the bottom seed. Both laws retain
the original associated epsilon factor and the unnormalized sphere/flux.
This is a retained-kernel consumer, not an identification with the whole
original common-profile contact measure or a full P8.18 composition law.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualRetainedNativeContinuation

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalAtomPartition ActualTerminalRootGrouping ActualTerminalStarBlocks
open ActualCutTreeRegularContact
open ActualTerminalClassStarSource ActualTerminalNativeVectorLaw
open ActualTerminalNativeRootRecovery ActualTerminalNativeContinuationReadback
open ActualTerminalNativeOContinuation ActualNonownerNativeCopyFactor
open ActualNativeOContactFactor ActualNativeStateReconstruction
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration
open BackwardPrefixBase BackwardPrefixSuccessor TerminalFixedTopRawSurface
open TerminalRawAppendReadback LiveLineJointReversal
open RawIncidence.Definition73AtomBranchPresentation
open scoped ENNReal InnerProductSpace

noncomputable section

private theorem only_atom
    {M : RawIncidence} (shape : M.PieceIsThree Finset.univ Finset.univ)
    (atom other : M.Atom) : other = atom := by
  obtain ⟨sole, all, _degree⟩ := shape
  have same (a : M.Atom) : a = sole :=
    Finset.mem_singleton.mp (all ▸ Finset.mem_univ a)
  exact (same other).trans (same atom).symm

private theorem terminal_atomCount
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    (atom : (terminalData tree terminal).incidence.Atom) :
    (terminalData tree terminal).incidence.atomCount = 1 := by
  have cardinal : Fintype.card (terminalData tree terminal).incidence.Atom = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨atom, only_atom shape atom⟩
  simpa only [Identity.card] using cardinal

private theorem terminal_top_shape
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) :
    ∀ (terminal : TerminalComponent tree)
      (_shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
      (atom : (terminalData tree terminal).incidence.Atom)
      (p : (terminalData tree terminal).incidence.Definition73AtomBranchPresentation atom)
      (edge : (terminalData tree terminal).incidence.Edge),
      (terminalData tree terminal).incidence.IsTopEnd edge ↔
        edge = p.topEdgeAtSlot 0 ∨ edge = p.topEdgeAtSlot 1 := by
  induction tree with
  | leaf source wellFormed =>
      intro component shape atom p edge
      exact ActualSingleAtomComponentTopShape.canonical_singleton_top_shape
        source wellFormed component
        (terminal_atomCount (.leaf source wellFormed) component shape atom) atom p edge
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
      intro terminal
      cases terminal with
      | inl terminal => exact ihFree terminal
      | inr terminal => exact ihFixed terminal

private theorem measurable_completeTest
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (terminal : TerminalComponent tree)
    (atom : (terminalData tree terminal).incidence.Atom) (d : ℕ)
    (grouped : GroupedRootBlocks tree d)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (times : Definition73RealAtomTimes data.incidence)
    (F : Definition73AllEdgeRealAssociatedVariables d data.incidence ×
      Definition73AllEdgeRealAssociatedVariables d (terminalData tree terminal).incidence → ℝ≥0∞)
    (hF : Measurable F) :
    Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d
        (terminalData tree terminal).incidence =>
      F ((allEdgeReader tree d fixed (groupedBlockReader tree d
          (replaceGrouped tree terminal d grouped
            (rootRecover tree terminal d (fun edge => state.1 edge.val)))),
        Function.update times (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩)
          (state.2 atom)), state)) := by
  have stars : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d
      (terminalData tree terminal).incidence =>
      fun edge : Definition73StarEdge (terminalData tree terminal).incidence =>
        state.1 edge.val) :=
    measurable_pi_iff.mpr fun edge => (measurable_pi_apply edge.val).comp measurable_fst
  have roots := (measurable_rootRecover tree terminal d).comp stars
  have edges := (measurable_allEdgeReader tree d fixed).comp
    ((measurable_groupedBlockReader tree d).comp
      ((measurable_replaceGrouped tree terminal d grouped).comp roots))
  have clock : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d
      (terminalData tree terminal).incidence => state.2 atom) :=
    (measurable_pi_apply atom).comp measurable_snd
  have insert : Measurable (fun time : ℝ =>
      Function.update times (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩) time) :=
    measurable_update times
  exact hF.comp ((edges.prodMk (insert.comp clock)).prodMk measurable_id)

/-- The actual bottom-retained O source angularizes the complete original
continuation, with its recovered local input proved equal to onePhaseInput.
Only the already constructed literal fixed/copied slot geometry is supplied;
the complete carrier, singleton count and O kind are derived internally. -/
theorem lintegral_actual_retainedBottom_complete_angular
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    (copy : NonOwnerBondAt tree terminal)
    (presentations : (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily)
    (atom : (terminalData tree terminal).incidence.Atom)
    (fixedSlot : (nativeFixed tree terminal copy).val = (presentations atom).bottomEdgeAtSlot 0)
    (copySlot : (nativeStar tree terminal copy).val = (presentations atom).topEdgeAtSlot 0)
    (d : ℕ) (hd : 0 < d) (grouped : GroupedRootBlocks tree d)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (times : Definition73RealAtomTimes data.incidence)
    (epsilon : ℝ) (he : 0 < epsilon)
    (F : Definition73AllEdgeRealAssociatedVariables d data.incidence ×
      Definition73AllEdgeRealAssociatedVariables d (terminalData tree terminal).incidence → ℝ≥0∞)
    (hF : Measurable F) :
    let M := (terminalData tree terminal).incidence
    let schedule := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
    let earlier := earlierRoots tree terminal d grouped
    let anchor := earlier
      ⟨copy.1.val, owner_before_of_nonowned_bond tree terminal copy.1 copy.2⟩
    let nativeFixedTuple : FixedBottomPhase d M := fun _ => anchor
    let originalState := fun input : RootInput tree terminal d => fun time : ℝ =>
      (allEdgeReader tree d fixed
        (groupedBlockReader tree d (replaceGrouped tree terminal d grouped input)),
       Function.update times (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩) time)
    let actualTerminal := fun input : RootInput tree terminal d => fun time : ℝ =>
      terminalState tree d fixed
        (starReader tree d (groupedBlockReader tree d
          (replaceGrouped tree terminal d grouped input)),
          Function.update times (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩) time) terminal
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
      (∫⁻ state, F (originalState
          (rootRecover tree terminal d (fun edge => state.1 edge.val)) (state.2 atom), state)
        ∂retainedFixedBottomKernel schedule presentations epsilon nativeFixedTuple) =
      ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
        let partner :=
          (anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d), velocity)
        ENNReal.ofReal (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) *
          F (originalState (onePhaseInput tree terminal d partner) time,
            actualTerminal (onePhaseInput tree terminal d partner) time)
        ∂volume ∂HardSphere.collisionSphereMeasure d := by
  intro M schedule earlier anchor nativeFixedTuple originalState actualTerminal
  let p := presentations atom
  let seed := fun partner : PhasePoint d => definition73BottomSeed
    ((bottomSplit d M).symm (nativeFixedTuple, fun _ : ComplementBottomEdge M => partner))
  let path := (terminalWellFormed tree terminal).linePathWellFormed
  have one : M.atomCount = 1 := terminal_atomCount tree terminal shape atom
  have bottomShape := terminal_bottom_shape tree terminal shape atom p
  have fixedShape (edge : M.Edge) : edge ∈ M.fixedEndEdges ↔ edge = p.bottomEdgeAtSlot 0 := by
    constructor
    · intro member
      exact (congrArg Subtype.val
        (unique_fixed tree terminal shape ⟨edge, member⟩ (nativeFixed tree terminal copy))).trans fixedSlot
    · intro equal
      rw [equal, ← fixedSlot]
      exact (nativeFixed tree terminal copy).property
  obtain ⟨_event, witness, _class, _location, witnessKind, _pair, _native⟩ :=
    nativeFixed_spec tree terminal copy
  have kind : M.atomKind atom = .O := by
    simpa only [only_atom shape atom witness] using witnessKind
  let Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞ := fun state =>
    F (originalState (rootRecover tree terminal d (fun edge => state.1 edge.val))
      (state.2 atom), state)
  have hQ : Measurable Q := measurable_completeTest tree terminal atom d grouped fixed times F hF
  have selected : schedule.atomAt (Fin.cast one.symm (0 : Fin 1)) = atom :=
    only_atom shape atom _
  have bottomForSource : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1 := by
    rw [selected]
    exact bottomShape
  have fixedForSource : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 := by
    rw [selected]
    exact fixedShape
  have angular := ActualOneFixedBottomAngular.lintegral_retainedFixedBottomKernel_normalized_angular
    hd schedule path presentations one bottomForSource fixedForSource he nativeFixedTuple hQ
  have kind' : (terminalData tree terminal).incidence.atomKind atom = .O := kind
  dsimp only [nativeFixedTuple] at angular
  rw [selected] at angular
  simp only [definition73SerialOutput, kind'] at angular
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
      (∫⁻ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon nativeFixedTuple) = _
  refine angular.trans ?_
  apply lintegral_congr
  intro time
  apply lintegral_congr
  intro omega
  apply lintegral_congr
  intro velocity
  let partner : PhasePoint d :=
    (anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d), velocity)
  let state := p.updateAllEdgePhaseTimeState (seed partner) ((anchor, partner), time)
  have incomingSeed : p.incomingPhasePair (seed partner).1 = (anchor, partner) := by
    let first : FixedBottomEdge M :=
      ⟨⟨p.bottomEdgeAtSlot 0, (bottomShape _).mpr (Or.inl rfl)⟩, (fixedShape _).mpr rfl⟩
    have notFixed : p.bottomEdgeAtSlot 1 ∉ M.fixedEndEdges := by
      intro member
      exact (by decide : (1 : Fin 2) ≠ 0)
        (p.bottomEdgeAtSlot_injective path ((fixedShape _).mp member))
    let second : ComplementBottomEdge M :=
      ⟨⟨p.bottomEdgeAtSlot 1, (bottomShape _).mpr (Or.inr rfl)⟩, notFixed⟩
    have split := (bottomSplit d M).apply_symm_apply
      (nativeFixedTuple, fun _ : ComplementBottomEdge M => partner)
    apply Prod.ext
    · change (definition73BottomSeed ((bottomSplit d M).symm
        (nativeFixedTuple, fun _ : ComplementBottomEdge M => partner))).1 first.1.1 = anchor
      rw [definition73BottomSeed_bottom]
      exact congrArg (fun pair : FixedBottomPhase d M × ComplementBottomPhase d M => pair.1 first) split
    · change (definition73BottomSeed ((bottomSplit d M).symm
        (nativeFixedTuple, fun _ : ComplementBottomEdge M => partner))).1 second.1.1 = partner
      rw [definition73BottomSeed_bottom]
      exact congrArg (fun pair : FixedBottomPhase d M × ComplementBottomPhase d M => pair.2 second) split
  have incoming : p.incomingPhasePair state.1 = (anchor, partner) :=
    (RawIncidence.definition73IncomingPhasePair_updateState_of_not_parent path presentations
      (writer := atom) (reader := atom)
      (fun parent => (terminalWellFormed tree terminal).parentAcyclic.parent_ne parent rfl)
      (seed partner) ((anchor, partner), time)).trans incomingSeed
  have outgoing : p.outgoingPhasePair state.1 = (anchor, partner) :=
    p.updateAllEdgePhaseTimeState_outgoingPhasePair path (seed partner) ((anchor, partner), time)
  have fixedValue : state.1 (nativeFixed tree terminal copy).val = anchor := by
    rw [fixedSlot]
    exact congrArg Prod.fst incoming
  have recovered := (native_reader_recovery_of_overlap tree terminal shape copy presentations atom
    .bottom fixedSlot copySlot d earlier state (outgoing.trans incoming.symm) fixedValue).1
  have recovered' : rootRecover tree terminal d (fun edge => state.1 edge.val) =
      onePhaseInput tree terminal d partner := by
    have partnerRead : ((presentations atom).incomingPhasePair state.1).2 = partner :=
      congrArg Prod.snd incoming
    simpa only [partnerRead] using recovered
  have clock : state.2 atom = time := p.updateAllEdgePhaseTimeState_time_self
    (seed partner) ((anchor, partner), time)
  have nativeRead : actualTerminal (onePhaseInput tree terminal d partner) time = state := by
    have read := terminalState_recovered_O_output tree terminal shape copy presentations atom
      .bottom fixedSlot copySlot d grouped fixed times state (outgoing.trans incoming.symm) fixedValue
    simpa only [recovered', clock] using read
  change _ * F (originalState (rootRecover tree terminal d (fun edge => state.1 edge.val))
      (state.2 atom), state) = _ * F (originalState (onePhaseInput tree terminal d partner) time,
        actualTerminal (onePhaseInput tree terminal d partner) time)
  rw [recovered', clock, nativeRead]

/-- The actual top-retained O source uses its native backward-history
decoder, while the recovered COMPLETE original continuation has the same
one-phase input and unchanged signed angular clock. No bottom-seed
identification or independent future test is introduced. -/
theorem lintegral_actual_retainedTop_complete_angular
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    (copy : NonOwnerBondAt tree terminal)
    (presentations : (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily)
    (atom : (terminalData tree terminal).incidence.Atom)
    (fixedSlot : (nativeFixed tree terminal copy).val = (presentations atom).topEdgeAtSlot 0)
    (copySlot : (nativeStar tree terminal copy).val = (presentations atom).bottomEdgeAtSlot 0)
    (d : ℕ) (hd : 0 < d) (grouped : GroupedRootBlocks tree d)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (times : Definition73RealAtomTimes data.incidence)
    (epsilon : ℝ) (he : 0 < epsilon)
    (F : Definition73AllEdgeRealAssociatedVariables d data.incidence ×
      Definition73AllEdgeRealAssociatedVariables d (terminalData tree terminal).incidence → ℝ≥0∞)
    (hF : Measurable F) :
    let M := (terminalData tree terminal).incidence
    let schedule := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
    let path := (terminalWellFormed tree terminal).linePathWellFormed
    let earlier := earlierRoots tree terminal d grouped
    let anchor := earlier
      ⟨copy.1.val, owner_before_of_nonowned_bond tree terminal copy.1 copy.2⟩
    let nativeFixedTuple : FixedTopPhase d M := fun _ => anchor
    let originalState := fun input : RootInput tree terminal d => fun time : ℝ =>
      (allEdgeReader tree d fixed
        (groupedBlockReader tree d (replaceGrouped tree terminal d grouped input)),
       Function.update times (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩) time)
    let actualTerminal := fun input : RootInput tree terminal d => fun time : ℝ =>
      terminalState tree d fixed
        (starReader tree d (groupedBlockReader tree d
          (replaceGrouped tree terminal d grouped input)),
          Function.update times (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩) time) terminal
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
      (∫⁻ state, F (originalState
          (rootRecover tree terminal d (fun edge => state.1 edge.val)) (state.2 atom), state)
        ∂retainedFixedTopKernel schedule path presentations epsilon nativeFixedTuple) =
      ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
        let partner :=
          (anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d), velocity)
        ENNReal.ofReal (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) *
          F (originalState (onePhaseInput tree terminal d partner) time,
            actualTerminal (onePhaseInput tree terminal d partner) time)
        ∂volume ∂HardSphere.collisionSphereMeasure d := by
  intro M schedule path earlier anchor nativeFixedTuple originalState actualTerminal
  have one : M.atomCount = 1 := terminal_atomCount tree terminal shape atom
  let index : Fin M.atomCount := ⟨0, by omega⟩
  let owners := actualBottomOwnerPair schedule presentations index
  let top := fun partner : PhasePoint d => (topSplit path).symm
    (nativeFixedTuple, fun _ : ComplementTopLine path => partner)
  let decode := fun (partner : PhasePoint d) (time : ℝ) =>
    terminalRawChart schedule path presentations index one.symm
      (definition73GrowingHistoryAppend 0
        (backwardZeroHistory path
          (Function.update (Function.update (top partner) owners.1 anchor) owners.2 partner),
          ((anchor, partner), time)))
  let p := presentations atom
  have topShape := terminal_top_shape tree terminal shape atom p
  have fixedShape (edge : M.Edge) : edge ∈ M.fixedEndEdges ↔ edge = p.topEdgeAtSlot 0 := by
    constructor
    · intro member
      exact (congrArg Subtype.val
        (unique_fixed tree terminal shape ⟨edge, member⟩ (nativeFixed tree terminal copy))).trans fixedSlot
    · intro equal
      rw [equal, ← fixedSlot]
      exact (nativeFixed tree terminal copy).property
  obtain ⟨_event, witness, _class, _location, witnessKind, _pair, _native⟩ :=
    nativeFixed_spec tree terminal copy
  have kind : M.atomKind atom = .O := by
    simpa only [only_atom shape atom witness] using witnessKind
  have selected : schedule.atomAt index = atom := only_atom shape atom _
  have topForSource : ∀ edge : M.Edge, M.IsTopEnd edge ↔
      edge = (presentations (schedule.atomAt index)).topEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt index)).topEdgeAtSlot 1 := by
    rw [selected]
    exact topShape
  have fixedForSource : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt index)).topEdgeAtSlot 0 := by
    rw [selected]
    exact fixedShape
  let Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞ := fun state =>
    F (originalState (rootRecover tree terminal d (fun edge => state.1 edge.val))
      (state.2 atom), state)
  have hQ : Measurable Q := measurable_completeTest tree terminal atom d grouped fixed times F hF
  have angular := ActualOneFixedTopAngular.lintegral_retainedFixedTopKernel_normalized_angular
    hd schedule path presentations one topForSource fixedForSource he nativeFixedTuple hQ
  have kind' : (terminalData tree terminal).incidence.atomKind atom = .O := kind
  dsimp only [nativeFixedTuple] at angular
  rw [selected] at angular
  simp only [definition73SerialOutput, kind'] at angular
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
      (∫⁻ state, Q state ∂retainedFixedTopKernel schedule path presentations epsilon nativeFixedTuple) = _
  refine angular.trans ?_
  apply lintegral_congr
  intro time
  apply lintegral_congr
  intro omega
  apply lintegral_congr
  intro velocity
  let partner : PhasePoint d :=
    (anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d), velocity)
  let state := decode partner time
  have output : (p.outgoingPhasePair state.1, state.2 atom) = ((anchor, partner), time) := by
    have read := terminalRawChart_append_output schedule path presentations index one.symm
      (backwardZeroHistory path
        (Function.update (Function.update (top partner) owners.1 anchor) owners.2 partner))
      ((anchor, partner), time)
    rw [selected] at read
    exact read
  have incoming : p.incomingPhasePair state.1 = (anchor, partner) := by
    have read := terminalRawChart_append_incoming schedule path presentations index one.symm
      (backwardZeroHistory path
        (Function.update (Function.update (top partner) owners.1 anchor) owners.2 partner))
      ((anchor, partner), time)
    change (presentations (schedule.atomAt index)).incomingPhasePair state.1 =
      (schedule.definition73GrowingLivePhaseReader path presentations 0 (by omega)
        (backwardZeroHistory path
          (Function.update (Function.update (top partner) owners.1 anchor) owners.2 partner)) owners.1,
       schedule.definition73GrowingLivePhaseReader path presentations 0 (by omega)
        (backwardZeroHistory path
          (Function.update (Function.update (top partner) owners.1 anchor) owners.2 partner)) owners.2) at read
    rw [actualZeroLive_backwardZeroHistory] at read
    have pair := read.trans (update_pair owners.1 owners.2
      (actualBottomOwnerPair_distinct schedule path presentations index) (top partner) (anchor, partner))
    rw [selected] at pair
    exact pair
  have outgoing := congrArg Prod.fst output
  have fixedValue : state.1 (nativeFixed tree terminal copy).val = anchor := by
    rw [fixedSlot]
    exact congrArg Prod.fst outgoing
  have recovered := (native_reader_recovery_of_overlap tree terminal shape copy presentations atom
    .top fixedSlot copySlot d earlier state (outgoing.trans incoming.symm) fixedValue).1
  have recovered' : rootRecover tree terminal d (fun edge => state.1 edge.val) =
      onePhaseInput tree terminal d partner := by
    have partnerRead : ((presentations atom).incomingPhasePair state.1).2 = partner :=
      congrArg Prod.snd incoming
    simpa only [partnerRead] using recovered
  have clock : state.2 atom = time := congrArg Prod.snd output
  have nativeRead : actualTerminal (onePhaseInput tree terminal d partner) time = state := by
    have read := terminalState_recovered_O_output tree terminal shape copy presentations atom
      .top fixedSlot copySlot d grouped fixed times state (outgoing.trans incoming.symm) fixedValue
    simpa only [recovered', clock] using read
  change _ * F (originalState (rootRecover tree terminal d (fun edge => state.1 edge.val))
      (state.2 atom), state) = _ * F (originalState (onePhaseInput tree terminal d partner) time,
        actualTerminal (onePhaseInput tree terminal d partner) time)
  rw [recovered', clock, nativeRead]

end

end Boltzmann.Molecule.ActualRetainedNativeContinuation
