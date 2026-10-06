module

public import Boltzmann.HardSphere.Section5SourcePieceAllOStagesAE
public import Boltzmann.HardSphere.Section5StructuralSpliceState
public import Boltzmann.HardSphere.Section5ActualCompressionPhases

/-!
# Initial-phase readback for the actual ordered source-piece splice

Before a global line is born, all actual source-piece prefix updates leave
its original T1 coordinate unchanged. Undoing its literal birth shear
therefore recovers the original normalized initial phase pointwise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5SpliceInitialReadback
open Classical Boltzmann.Molecule MeasureTheory
open Section5SourcePieceStages Section5SpliceState
open scoped NNReal
noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

private def pieceAtIndex (index : Fin ell.1) : PositiveCumulantLayerIndex ell.1 :=
  ⟨index.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

private def pieceLayerMap
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (deleted : AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : NormalizedLineLabeling deleted.target.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (phases : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount) :
    Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount :=
  fun particle =>
    if occurs : labels.symm particle ∈ (equation588CandidateMoleculeData sequence).layers.linesOccurringAt
        (equation588CandidatePieceLayer piece) then
      let original := (equation588PieceLineEquivCandidateLinesOccurringAt sequence piece).symm
        ⟨labels.symm particle, occurs⟩
      (alexanderModifiedDynamicsRegularRealization hd positive
        (section5CausalReplayGoverning pieceLabels)).trajectory
        (fun p => phases (labels (equation588PieceLineToCandidateRaw sequence piece
          (deleted.deletion.lineEquiv.symm (pieceLabels.symm p))))) tau.1
        (pieceLabels (deleted.deletion.lineEquiv original))
    else phases particle



private theorem foldl_preserves_coordinate
    {d N : ℕ} (flows : List (Configuration d N → Configuration d N)) (particle : Fin N)
    (fixed : ∀ flow ∈ flows, ∀ phases, flow phases particle = phases particle)
    (initial : Configuration d N) :
    flows.foldl (fun phases flow => flow phases) initial particle = initial particle := by
  induction flows generalizing initial with
  | nil => rfl
  | cons flow flows ih =>
    exact (ih (fun f member => fixed f (List.mem_cons_of_mem flow member)) (flow initial)).trans
      (fixed flow List.mem_cons_self initial)

private theorem stage_before_birth
    (sequence : Section15StructuralSequence parameters ell H)
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (deleted piece).target.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (line : (equation588CandidateMoleculeData sequence).incidence.Line)
    (count : ℕ) (bounded : count ≤ ell.1)
    (before : count < ((equation588CandidateMoleculeData sequence).layers.startLayer line).1)
    (initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount) :
    equation594SourcePieceAllOStage sequence deleted labels pieceLabels hd positive tau count bounded initial
        (labels line) = equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ) initial (labels line) := by
  let flows := List.ofFn (fun index : Fin count =>
    pieceLayerMap sequence (pieceAtIndex ⟨index.1, Nat.lt_of_lt_of_le index.2 bounded⟩)
      (deleted (pieceAtIndex ⟨index.1, Nat.lt_of_lt_of_le index.2 bounded⟩)) labels
      (pieceLabels (pieceAtIndex ⟨index.1, Nat.lt_of_lt_of_le index.2 bounded⟩)) hd positive tau)
  have fixed : ∀ flow ∈ flows, ∀ phases, flow phases (labels line) = phases (labels line) := by
    intro flow member phases
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp member
    unfold pieceLayerMap
    simp only [Equiv.symm_apply_apply]
    have absent : line ∉ (equation588CandidateMoleculeData sequence).layers.linesOccurringAt
        (equation588CandidatePieceLayer (pieceAtIndex ⟨index.1, Nat.lt_of_lt_of_le index.2 bounded⟩)) := by
      intro occurs
      have started := ((equation588CandidateMoleculeData sequence).layers.mem_linesOccurringAt _ line).mp occurs |>.1
      change ((equation588CandidateMoleculeData sequence).layers.startLayer line).1 ≤ index.1 + 1 at started
      omega
    rw [dite_eq_right absent]
  exact foldl_preserves_coordinate flows (labels line) fixed
    (equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ) initial)

/-- The actual prefix immediately before any global line's birth recovers
its original initial phase after undoing precisely the original T1 shear.
This pointwise statement includes all-empty global lines and fallback
inputs, with the complete original normalized labeling. -/
theorem sourcePieceAllOStage_birth_readback
    (sequence : Section15StructuralSequence parameters ell H)
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (deleted piece).target.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount)
    (line : (equation588CandidateMoleculeData sequence).incidence.Line) :
    let birth := (equation588CandidateMoleculeData sequence).layers.startLayer line
    Kinetic.freeTransport (-equation593InitialShearDuration (equation588CandidateMoleculeData sequence) (tau.1 : ℝ) line)
      (equation594SourcePieceAllOStage sequence deleted labels pieceLabels hd positive tau
        (birth.1 - 1) ((Nat.sub_le _ _).trans (AtomLayer.le_upper birth)) initial (labels line)) = initial (labels line) := by
  dsimp only
  have birthPositive : 1 ≤ ((equation588CandidateMoleculeData sequence).layers.startLayer line).1 :=
    AtomLayer.lower_le ((equation588CandidateMoleculeData sequence).layers.startLayer line)
  rw [stage_before_birth sequence deleted labels pieceLabels hd positive tau line _ _ (by omega)]
  change Kinetic.freeTransport (-equation593InitialShearDuration _ (tau.1 : ℝ) line)
    (Kinetic.freeTransport (equation593InitialShearDuration _ (tau.1 : ℝ) (labels.symm (labels line)))
      (initial (labels line))) = _
  rw [Equiv.symm_apply_apply, ← Kinetic.freeTransport_add, neg_add_cancel, Kinetic.freeTransport_zero]

variable (sequence : Section15StructuralSequence parameters ell H)
variable (piece : PositiveCumulantLayerIndex ell.1)

private def taggedPhase {d : ℕ}
    (states : ∀ piece, Definition73AllEdgeRealAssociatedVariables d (sequence.pieces piece).1.data.incidence)
    (edge : Equation588TaggedEdge sequence) : PhasePoint d := (states edge.1).1 edge.2

private theorem port_phases_eq {d : ℕ}
    (states : ∀ piece, Definition73AllEdgeRealAssociatedVariables d (sequence.pieces piece).1.data.incidence)
    (compatible : ∀ bond : Equation588GlobalCompressionBond sequence,
      taggedPhase sequence states (equation588GlobalCompressionBoundaryEdgeByRole bond .leftTop) =
        taggedPhase sequence states (equation588GlobalCompressionBoundaryEdgeByRole bond .rightBottom))
    (first second : Equation588TaggedPort sequence)
    (same : (equation588CandidateRawIncidence sequence).portEdge
        (equation588TaggedPortEquivIdentity sequence first) =
      (equation588CandidateRawIncidence sequence).portEdge
        (equation588TaggedPortEquivIdentity sequence second)) :
    taggedPhase sequence states (equation588TaggedPortEdge sequence first) =
      taggedPhase sequence states (equation588TaggedPortEdge sequence second) := by
  rw [equation588CandidateRawIncidence_portEdge_naming,
    equation588CandidateRawIncidence_portEdge_naming] at same
  rcases (equation588CandidateRawPortTargetEdge_eq_iff_targetCollision first second).mp same with
    source | ⟨bond, firstRole, secondRole, firstEq, secondEq⟩
  · exact congrArg (taggedPhase sequence states) source.2.2
  · rw [firstEq, secondEq, equation588GlobalCompressionBoundaryPort_edge,
      equation588GlobalCompressionBoundaryPort_edge]
    cases firstRole <;> cases secondRole
    · rfl
    · exact compatible bond
    · exact (compatible bond).symm
    · rfl


private theorem state_port {d : ℕ}
    (states : ∀ piece, Definition73AllEdgeRealAssociatedVariables d (sequence.pieces piece).1.data.incidence)
    (emptyPhases : (equation588CandidateMoleculeData sequence).incidence.Line → PhasePoint d)
    (compatible : ∀ bond : Equation588GlobalCompressionBond sequence,
      taggedPhase sequence states (equation588GlobalCompressionBoundaryEdgeByRole bond .leftTop) =
        taggedPhase sequence states (equation588GlobalCompressionBoundaryEdgeByRole bond .rightBottom))
    (port : (sequence.pieces piece).1.data.incidence.Port) :
    (structuralSpliceState sequence states emptyPhases).1
      ((equation588CandidateMoleculeData sequence).incidence.portEdge (equation588CandidateRawPort piece port)) =
      (states piece).1 ((sequence.pieces piece).1.data.incidence.portEdge port) := by
  have hasPort : ∃ other, (equation588CandidateRawIncidence sequence).portEdge other =
      (equation588CandidateRawIncidence sequence).portEdge (equation588CandidateRawPort piece port) :=
    ⟨_, rfl⟩
  change (if hasPort : ∃ other, (equation588CandidateRawIncidence sequence).portEdge other =
      (equation588CandidateRawIncidence sequence).portEdge (equation588CandidateRawPort piece port) then
      taggedPhase sequence states (equation588TaggedPortEdge sequence
        ((equation588TaggedPortEquivIdentity sequence).symm hasPort.choose)) else _) = _
  rw [dite_eq_left hasPort]
  have equal := port_phases_eq sequence states compatible
    ((equation588TaggedPortEquivIdentity sequence).symm hasPort.choose) ⟨piece, port⟩
    (by simpa only [Equiv.apply_symm_apply, equation588CandidateRawPort] using hasPort.choose_spec)
  exact equal


theorem adjacent_absolute_phases
    {d : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth}
    (trajectories : ∀ piece, RawTrajectory d (sequence.pieces piece).1.data.incidence.lineCount)
    (reductions : ∀ piece, AssociatedTopologicalReduction (sequence.pieces piece).1.data epsilon
      (trajectories piece) tau.1)
    (domains : ∀ piece, (reductions piece).absoluteClockAtomTimes ∈
      definition73RealAssociatedTimeDomain (sequence.pieces piece).1.data.layers tau)
    (current next : PositiveCumulantLayerIndex ell.1) (adjacent : current.1 + 1 = next.1)
    (line : RootLine (sequence.pieces current).1.data.layers)
    (matching : trajectories next 0
        ((reductions next).lineParticleEquiv (sequence.interfaceLineEquiv current next adjacent line).1) =
      trajectories current tau.1 ((reductions current).lineParticleEquiv line.1)) :
    (reductions current).absoluteClockEdgePhase
        ((sequence.pieces current).1.wellFormed.lineEndWellFormed.topEndOf line.1).1 =
      (reductions next).absoluteClockEdgePhase
        ((sequence.pieces next).1.wellFormed.lineEndWellFormed.bottomEndOf
          (sequence.interfaceLineEquiv current next adjacent line).1).1 := by
  have horizon : associatedTransportTime (sequence.pieces current).1.data tau.1 = tau.1 := by
    simp only [associatedTransportTime, associatedLayerCount, (sequence.piece_singleLayer current).1,
      (sequence.piece_singleLayer current).2, Nat.sub_self, zero_add, Nat.cast_one, one_mul]
  have clock : (associatedTransportTime (sequence.pieces current).1.data tau.1 : ℝ) +
      (reductions current).realClockOrigin = (reductions next).realClockOrigin := by
    rw [horizon]
    unfold AssociatedTopologicalReduction.realClockOrigin
    rw [(sequence.piece_singleLayer current).1, (sequence.piece_singleLayer next).1, ← adjacent]
    push_cast
    ring
  have finalRead := (reductions current).finalPhase_eq_freeTransport_absoluteTop_of_mem_realAssociatedTimeDomain
    (domains current) line.1
  have initialRead := (reductions next).absoluteClockEdgePhase_bottomEndOf_eq_initial
    (sequence.interfaceLineEquiv current next adjacent line).1
  change (reductions next).absoluteClockEdgePhase _ = Kinetic.freeTransport (-(reductions next).realClockOrigin)
    (trajectories next 0 ((reductions next).lineParticleEquiv _)) at initialRead
  rw [matching] at initialRead
  rw [clock, horizon] at finalRead
  rw [finalRead, ← Kinetic.freeTransport_add, neg_add_cancel, Kinetic.freeTransport_zero] at initialRead
  exact initialRead.symm


theorem prefix_bottom_eq_of_interfaces {V : Type*}
    (phases : Equation588TaggedEdge sequence → V)
    (interfaces : ∀ interface : Equation588InterfaceOccurrence sequence,
      phases ⟨interface.1.1,
        ((sequence.pieces interface.1.1).1.wellFormed.lineEndWellFormed.topEndOf interface.2.1).1⟩ =
      phases ⟨equation588AdjacentInterfaceNext interface.1,
        ((sequence.pieces (equation588AdjacentInterfaceNext interface.1)).1.wellFormed.lineEndWellFormed.bottomEndOf
          (sequence.interfaceLineEquiv interface.1.1 (equation588AdjacentInterfaceNext interface.1)
            (equation588AdjacentInterface_succ_next interface.1) interface.2).1).1⟩)
    (owner : Equation588PushoutLine sequence)
    (lower upper : Equation588PushoutLineOccurrence sequence owner)
    (ordered : lower.1.1.1 ≤ upper.1.1.1)
    (emptyPrefix : ∀ occurrence : Equation588PushoutLineOccurrence sequence owner,
      lower.1.1.1 ≤ occurrence.1.1.1 → occurrence.1.1.1 < upper.1.1.1 →
        Equation588PushoutLineOccurrenceIsEmpty occurrence) :
    phases (equation588PushoutLineOccurrenceBottomEdge lower) =
      phases (equation588PushoutLineOccurrenceBottomEdge upper) := by
  have go (n : ℕ) : ∀ current : Equation588PushoutLineOccurrence sequence owner,
      current.1.1.1 = n → lower.1.1.1 ≤ n → n ≤ upper.1.1.1 →
      phases (equation588PushoutLineOccurrenceBottomEdge lower) =
        phases (equation588PushoutLineOccurrenceBottomEdge current) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro current index after before
      by_cases first : n = lower.1.1.1
      · have same : current = lower :=
          equation588PushoutLineOccurrencePiece_injective (Subtype.ext (index.trans first))
        rw [same]
      · have lowerPositive := (Finset.mem_Icc.mp lower.1.1.2).1
        have upperBound := (Finset.mem_Icc.mp upper.1.1.2).2
        let cutPiece : PositiveCumulantLayerIndex ell.1 :=
          ⟨n - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        let cut : Equation588AdjacentInterfaceIndex ell := ⟨cutPiece, by dsimp [cutPiece]; omega⟩
        obtain ⟨crossing, crossingIndex⟩ :=
          equation588PushoutLine_exists_interface_at_cut lower upper cut
            (by dsimp [cut, cutPiece]; omega)
            (by dsimp [cut, cutPiece, equation588AdjacentInterfaceNext]; omega)
        let left : Equation588PushoutLineOccurrence sequence owner :=
          ⟨⟨crossing.1.1.1, crossing.1.2.1⟩, crossing.2⟩
        let right : Equation588PushoutLineOccurrence sequence owner :=
          ⟨⟨equation588AdjacentInterfaceNext crossing.1.1,
            (sequence.interfaceLineEquiv crossing.1.1.1 (equation588AdjacentInterfaceNext crossing.1.1)
              (equation588AdjacentInterface_succ_next crossing.1.1) crossing.1.2).1⟩,
           (equation588PushoutLineMk_interface_eq sequence crossing.1.1.1
             (equation588AdjacentInterfaceNext crossing.1.1)
             (equation588AdjacentInterface_succ_next crossing.1.1) crossing.1.2).symm.trans crossing.2⟩
        have leftIndex : left.1.1.1 = n - 1 := by
          change crossing.1.1.1.1 = n - 1
          rw [crossingIndex]
        have rightIndex : right.1.1.1 = n := by
          change crossing.1.1.1.1 + 1 = n
          have lowerIndex := leftIndex
          change crossing.1.1.1.1 = n - 1 at lowerIndex
          omega
        have rightEq : right = current :=
          equation588PushoutLineOccurrencePiece_injective (Subtype.ext (rightIndex.trans index.symm))
        have step : phases (equation588PushoutLineOccurrenceTopEdge left) =
            phases (equation588PushoutLineOccurrenceBottomEdge right) := interfaces crossing.1
        rw [rightEq] at step
        have inherited := ih (n - 1) (by omega) left leftIndex (by omega) (by omega)
        have empty := emptyPrefix left (by omega) (by omega)
        exact inherited.trans ((congrArg phases
          (equation588PushoutLineOccurrence_topEdge_eq_bottomEdge_of_empty left empty)).symm.trans step)
  exact go upper.1.1.1 upper rfl ordered le_rfl

theorem splice_first_bottom_phase {d : ℕ}
    (states : ∀ piece, Definition73AllEdgeRealAssociatedVariables d (sequence.pieces piece).1.data.incidence)
    (emptyPhases : (equation588CandidateMoleculeData sequence).incidence.Line → PhasePoint d)
    (compatible : ∀ bond : Equation588GlobalCompressionBond sequence,
      taggedPhase sequence states (equation588GlobalCompressionBoundaryEdgeByRole bond .leftTop) =
        taggedPhase sequence states (equation588GlobalCompressionBoundaryEdgeByRole bond .rightBottom))
    (owner : Equation588PushoutLine sequence)
    (hasNonempty : Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    (structuralSpliceState sequence states emptyPhases).1 (equation588CandidateRawFirstBottomEdge owner hasNonempty) =
      taggedPhase sequence states (equation588PushoutLineOccurrenceBottomEdge
        (equation588FirstNonemptyOccurrence sequence owner hasNonempty)) := by
  let first := equation588FirstNonemptyOccurrence sequence owner hasNonempty
  let wf := (sequence.pieces first.1.1).1.wellFormed
  have nonempty := equation588FirstNonemptyOccurrence_nonempty sequence owner hasNonempty
  obtain ⟨_, atom, walk, _⟩ := wf.linePathWellFormed.exists_traversal_of_bottom_not_emptyEnd first.1.2 nonempty
  obtain ⟨port, _portAtom, _portSide, portEdge⟩ :=
    (RawIncidence.edgeAtAtomOnSide_iff _ _ _ _).mp walk.edgeAtAtomOnSide_incoming
  have taggedEdge : equation588TaggedPortEdge sequence ⟨first.1.1, port⟩ =
      equation588PushoutLineOccurrenceBottomEdge first := by
    exact congrArg (fun edge => (⟨first.1.1, edge⟩ : Equation588TaggedEdge sequence)) portEdge
  have survives : Equation588TaggedEdgeSurvives
      (equation588TaggedPortEdge sequence ⟨first.1.1, port⟩) := by
    rw [taggedEdge]
    exact (equation588FirstNonemptyBottomSurvivingEdge owner hasNonempty).2
  have target := equation588CandidateRawPortTargetEdge_eq_source_of_survives first.1.1 port survives
  have targetName : equation588CandidateRawPortTargetEdge first.1.1 port =
      equation588CandidateRawFirstBottomEdge owner hasNonempty := by
    rw [target]
    apply congrArg (equation588GlobalEdgeSlotEquivIdentity sequence)
    apply congrArg Sum.inl
    apply Subtype.ext
    exact taggedEdge
  have result := state_port sequence first.1.1 states emptyPhases compatible port
  change (structuralSpliceState sequence states emptyPhases).1
    ((equation588CandidateRawIncidence sequence).portEdge (equation588CandidateRawPort first.1.1 port)) = _ at result
  rw [equation588CandidateRawPort_edge, targetName, portEdge] at result
  exact result

private theorem birth_bottom_phase
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (deleted piece).target.incidence)
    (originalLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount)
    (trajectories : ∀ piece, RawTrajectory d (sequence.pieces piece).1.data.incidence.lineCount)
    (reductions : ∀ piece, AssociatedTopologicalReduction (sequence.pieces piece).1.data epsilon
      (trajectories piece) tau.1)
    (named : ∀ piece, (reductions piece).lineParticleEquiv = originalLabels piece)
    (initialized : ∀ piece, trajectories piece 0 = (fun particle =>
      equation594SourcePieceAllOStage sequence deleted labels pieceLabels hd positive tau
        (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
        (labels (equation588PieceLineToCandidateRaw sequence piece ((originalLabels piece).symm particle)))))
    (owner : Equation588PushoutLine sequence) :
    let birth := (equation588PushoutLineOccurrenceEquivIndex sequence owner).symm
      (equation588FirstOccurrenceIndex sequence owner)
    (reductions birth.1.1).absoluteClockEdgePhase
      ((sequence.pieces birth.1.1).1.wellFormed.lineEndWellFormed.bottomEndOf birth.1.2).1 =
      initial (labels (equation588PushoutLineEquivIdentity sequence owner)) := by
  let birth := (equation588PushoutLineOccurrenceEquivIndex sequence owner).symm
    (equation588FirstOccurrenceIndex sequence owner)
  let line := equation588PushoutLineEquivIdentity sequence owner
  have firstPiece : birth.1.1 = (equation588FirstOccurrenceIndex sequence owner).1 :=
    congrArg Subtype.val ((equation588PushoutLineOccurrenceEquivIndex sequence owner).apply_symm_apply _)
  have birthIndex : birth.1.1.1 = ((equation588CandidateMoleculeData sequence).layers.startLayer line).1 := by
    change birth.1.1.1 = (equation588FirstOccurrenceIndex sequence
      ((equation588PushoutLineEquivIdentity sequence).symm
        (equation588PushoutLineEquivIdentity sequence owner))).1.1
    rw [Equiv.symm_apply_apply]
    exact congrArg Subtype.val firstPiece
  have lineName : equation588PieceLineToCandidateRaw sequence birth.1.1 birth.1.2 = line :=
    congrArg (equation588PushoutLineEquivIdentity sequence) birth.2
  have origin : (reductions birth.1.1).realClockOrigin =
      equation593InitialShearDuration (equation588CandidateMoleculeData sequence) (tau.1 : ℝ) line := by
    unfold AssociatedTopologicalReduction.realClockOrigin equation593InitialShearDuration
    rw [(sequence.piece_singleLayer birth.1.1).1, birthIndex]
  have read := (reductions birth.1.1).absoluteClockEdgePhase_bottomEndOf_eq_initial birth.1.2
  change (reductions birth.1.1).absoluteClockEdgePhase _ =
    Kinetic.freeTransport (-(reductions birth.1.1).realClockOrigin)
      (trajectories birth.1.1 0 ((reductions birth.1.1).lineParticleEquiv birth.1.2)) at read
  rw [named, initialized] at read
  simp only [Equiv.symm_apply_apply] at read
  rw [lineName, origin] at read
  have stageName : equation594SourcePieceAllOStage sequence deleted labels pieceLabels hd positive tau
      (birth.1.1.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp birth.1.1.2).2) initial =
      equation594SourcePieceAllOStage sequence deleted labels pieceLabels hd positive tau
        (((equation588CandidateMoleculeData sequence).layers.startLayer line).1 - 1)
        ((Nat.sub_le _ _).trans (AtomLayer.le_upper _)) initial := by
    congr 1
    exact congrArg (fun n : ℕ => n - 1) birthIndex
  rw [stageName] at read
  exact read.trans (sourcePieceAllOStage_birth_readback sequence deleted labels pieceLabels hd positive tau initial line)

/-- Actual source-piece reductions at their literal prefix inputs, with
true adjacent physical endpoint matching, give the original initial phase
at EVERY global bottom edge of their actual structural splice. Empty
prefixes are traversed through genuine interfaces; all-empty global lines
read their own original phase. Empty suffixes require no terminal status
restriction and do not change this initial reader. -/
theorem actualPieceReductions_splice_bottomPhases
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (deleted piece).target.incidence)
    (originalLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount)
    (trajectories : ∀ piece, RawTrajectory d (sequence.pieces piece).1.data.incidence.lineCount)
    (reductions : ∀ piece, AssociatedTopologicalReduction (sequence.pieces piece).1.data epsilon
      (trajectories piece) tau.1)
    (named : ∀ piece, (reductions piece).lineParticleEquiv = originalLabels piece)
    (initialized : ∀ piece, trajectories piece 0 = (fun particle =>
      equation594SourcePieceAllOStage sequence deleted labels pieceLabels hd positive tau
        (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
        (labels (equation588PieceLineToCandidateRaw sequence piece ((originalLabels piece).symm particle)))))
    (domains : ∀ piece, (reductions piece).absoluteClockAtomTimes ∈
      definition73RealAssociatedTimeDomain (sequence.pieces piece).1.data.layers tau)
    (matching : ∀ (current next : PositiveCumulantLayerIndex ell.1) (adjacent : current.1 + 1 = next.1)
      (line : RootLine (sequence.pieces current).1.data.layers),
      trajectories next 0 ((reductions next).lineParticleEquiv
        (sequence.interfaceLineEquiv current next adjacent line).1) =
      trajectories current tau.1 ((reductions current).lineParticleEquiv line.1)) :
    let states := fun piece => ((reductions piece).absoluteClockEdgePhase, (reductions piece).absoluteClockAtomTimes)
    let state := structuralSpliceState sequence states (fun line => initial (labels line))
    ∀ line : (equation588CandidateMoleculeData sequence).incidence.Line,
      state.1 ((equation588CandidateMoleculeData_wellFormed sequence).lineEndWellFormed.bottomEndOf line).1 =
        initial (labels line) := by
  let states := fun piece => ((reductions piece).absoluteClockEdgePhase, (reductions piece).absoluteClockAtomTimes)
  let emptyPhases := fun line => initial (labels line)
  let state := structuralSpliceState sequence states emptyPhases
  have compatible := Section5CompressionPhases.actualPieceReductions_compressionEndPhases
    sequence trajectories reductions domains matching
  have interfaces : ∀ interface : Equation588InterfaceOccurrence sequence,
      taggedPhase sequence states ⟨interface.1.1,
        ((sequence.pieces interface.1.1).1.wellFormed.lineEndWellFormed.topEndOf interface.2.1).1⟩ =
      taggedPhase sequence states ⟨equation588AdjacentInterfaceNext interface.1,
        ((sequence.pieces (equation588AdjacentInterfaceNext interface.1)).1.wellFormed.lineEndWellFormed.bottomEndOf
          (sequence.interfaceLineEquiv interface.1.1 (equation588AdjacentInterfaceNext interface.1)
            (equation588AdjacentInterface_succ_next interface.1) interface.2).1).1⟩ := by
    intro interface
    exact adjacent_absolute_phases sequence trajectories reductions domains interface.1.1
      (equation588AdjacentInterfaceNext interface.1) (equation588AdjacentInterface_succ_next interface.1)
      interface.2 (matching _ _ _ _)
  dsimp only
  intro line
  let owner := (equation588PushoutLineEquivIdentity sequence).symm line
  have lineName : equation588PushoutLineEquivIdentity sequence owner = line :=
    (equation588PushoutLineEquivIdentity sequence).apply_symm_apply line
  let wf := equation588CandidateMoleculeData_wellFormed sequence
  let bottom := wf.lineEndWellFormed.bottomEndOf line
  change state.1 bottom.1 = initial (labels line)
  by_cases nonempty : Equation588PushoutLineHasNonemptyOccurrence sequence owner
  · let birth := (equation588PushoutLineOccurrenceEquivIndex sequence owner).symm
      (equation588FirstOccurrenceIndex sequence owner)
    let first := equation588FirstNonemptyOccurrence sequence owner nonempty
    have firstPiece : birth.1.1 = (equation588FirstOccurrenceIndex sequence owner).1 :=
      congrArg Subtype.val ((equation588PushoutLineOccurrenceEquivIndex sequence owner).apply_symm_apply _)
    have ordered : birth.1.1.1 ≤ first.1.1.1 := by
      have result := equation588FirstOccurrenceIndex_le sequence owner
        (equation588PushoutLineOccurrenceEquivIndex sequence owner first)
      change (equation588FirstOccurrenceIndex sequence owner).1.1 ≤ first.1.1.1 at result
      rw [firstPiece]
      exact result
    have prefixPhase := prefix_bottom_eq_of_interfaces sequence (taggedPhase sequence states) interfaces owner birth first ordered
      (fun occurrence _ before => equation588_no_nonemptyOccurrence_before_first sequence owner nonempty occurrence before)
    have firstRead := splice_first_bottom_phase sequence states emptyPhases compatible owner nonempty
    have birthRead := birth_bottom_phase sequence deleted labels pieceLabels originalLabels hd positive tau
      initial trajectories reductions named initialized owner
    have bottomName := equation588CandidateRaw_bottomEnd_eq_firstBottom owner nonempty bottom.1 bottom.2
      (wf.lineEndWellFormed.lineOfEdge_bottomEndOf line |>.trans lineName.symm)
    rw [bottomName]
    have result := firstRead.trans (prefixPhase.symm.trans birthRead)
    rw [lineName] at result
    exact result
  · have allEmpty := not_not.mp
      (fun notEmpty => nonempty ((equation588PushoutLineHasNonemptyOccurrence_iff_not_allEmpty sequence owner).mpr notEmpty))
    let emptyLine : Equation588AllEmptyPushoutLine sequence := ⟨owner, allEmpty⟩
    have empty : (equation588CandidateMoleculeData sequence).incidence.edgeForm bottom.1 = .emptyEnd := by
      have result := equation588CandidateRaw_allEmpty_bottomEndOf_form sequence emptyLine
      change (equation588CandidateRawIncidence sequence).edgeForm
        ((equation588CandidateRawIncidence_lineEndWellFormed sequence).bottomEndOf
          (equation588PushoutLineEquivIdentity sequence owner)).1 = .emptyEnd at result
      rw [lineName] at result
      exact result
    have noPort : ¬ ∃ port, (equation588CandidateRawIncidence sequence).portEdge port = bottom.1 := by
      rintro ⟨port, atEdge⟩
      have member := (RawIncidence.mem_portsOfEdge _ _ _).mpr atEdge
      erw [RawIncidence.portsOfEdge_eq_empty_of_emptyEnd _ wf.linePathWellFormed.emptyEndArity empty] at member
      exact Finset.notMem_empty _ member
    have bottomOwner := wf.lineEndWellFormed.lineOfEdge_bottomEndOf line
    change (if hasPort : ∃ port, (equation588CandidateRawIncidence sequence).portEdge port = bottom.1 then
      _ else emptyPhases ((equation588CandidateMoleculeData sequence).incidence.lineOfEdge bottom.1)) = _
    rw [dite_eq_right noPort, bottomOwner]

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5SpliceInitialReadback
