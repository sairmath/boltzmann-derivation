module

public import Boltzmann.HardSphere.Section5GeometricSourceStagesAE
public import Boltzmann.HardSphere.Section5SourcePieceAllOStages
public import Boltzmann.Molecule.Section5ActualAllOLayerReplay

/-!
# Actual supported geometric histories and the physical replay reader

The old causal replay is used only as a reader for supplied ACTUAL mixed
reductions. On one original-initial conull set, actual reductions on every
geometric piece prefix identify the complete closed local histories with
that reader. Induction then identifies all actual ordered prefix states.
This proves no unconditional identity of geometric and causal dynamics.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5GeometricSupportedStages
open Classical Boltzmann.Molecule MeasureTheory
open Section5GeometricSourceStages Section5GeometricFlowInjection Section5GeometricSourceStagesAE
open Section5SourcePieceStages Definition322323GeometricDynamicsIntegral
open scoped NNReal
noncomputable section

private theorem physical_input_eq
    {source target : MoleculeData} (deletion : AllODeletion source target)
    (labels : NormalizedLineLabeling source.incidence) {d : ℕ}
    (reader : source.incidence.Line → PhasePoint d) :
    (fun p => reader (deletion.lineEquiv.symm ((deletion.transportNormalizedLineLabeling labels).symm p))) =
      deletion.definition73PhysicalConfigurationMeasurableEquiv d (fun p => reader (labels.symm p)) := by
  funext particle
  obtain ⟨line, rfl⟩ := (deletion.lineEquiv.trans (deletion.transportNormalizedLineLabeling labels)).surjective particle
  change reader (deletion.lineEquiv.symm ((deletion.transportNormalizedLineLabeling labels).symm
    (deletion.transportNormalizedLineLabeling labels (deletion.lineEquiv line)))) = _
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  rw [deletion.transportNormalizedLineLabeling_apply labels line,
    deletion.definition73PhysicalConfigurationMeasurableEquiv_apply, Equiv.symm_apply_apply]

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

private def pieceAtIndex (index : Fin ell.1) : PositiveCumulantLayerIndex ell.1 :=
  ⟨index.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

private theorem pieceFlow_outside
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (deleted : AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (phases : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount)
    (line : (equation588CandidateMoleculeData sequence).incidence.Line)
    (absent : line ∉ (equation588CandidateMoleculeData sequence).layers.linesOccurringAt
      (equation588CandidatePieceLayer piece)) :
    pieceFlow sequence piece deleted labels pieceLabels hd positive tau phases (labels line) =
      phases (labels line) := by
  unfold pieceFlow injectedFlow
  apply dite_eq_right
  rintro ⟨particle, equal⟩
  have lineName : equation588PieceLineToCandidateRaw sequence piece (pieceLabels.symm particle) = line :=
    labels.injective equal
  apply absent
  have occurs := (equation588PieceLineEquivCandidateLinesOccurringAt sequence piece
    (pieceLabels.symm particle)).2
  change equation588PieceLineToCandidateRaw sequence piece (pieceLabels.symm particle) ∈
    (equation588CandidateMoleculeData sequence).layers.linesOccurringAt (equation588CandidatePieceLayer piece) at occurs
  rw [lineName] at occurs
  exact occurs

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



private theorem ae_actual_piece_replay
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (deleted : AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d (sequence.pieces piece).1.data.incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d (sequence.pieces piece).1.data.incidence.lineCount)
        (r : AssociatedTopologicalReduction (sequence.pieces piece).1.data epsilon gamma tau.1),
        gamma 0 = initial → r.lineParticleEquiv = labels →
        ∀ query ≤ tau.1, ∀ line : (sequence.pieces piece).1.data.incidence.Line,
          (alexanderModifiedDynamicsRegularRealization hd positive
            (section5CausalReplayGoverning (deleted.deletion.transportNormalizedLineLabeling labels))).trajectory
            (deleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d initial)
            query ((deleted.deletion.transportNormalizedLineLabeling labels) (deleted.deletion.lineEquiv line)) =
              gamma query (labels line) := by
  let wf := (sequence.pieces piece).1.wellFormed
  have lowest : 1 ≤ (sequence.pieces piece).1.data.layers.bounds.ellLo := by
    rw [(sequence.piece_singleLayer piece).1]
    exact (Finset.mem_Icc.mp piece.2).1
  filter_upwards [AllODeletion.Section5ActualLayer.ae_actualReduction_allO_selected_history
    deleted.deletion hd positive tau lowest labels wf.definition73AtomBranchPresentationFamily
      wf.parentAcyclic.definition73AtomLinearization] with initial actual
  intro gamma r initialized named query bounded line
  obtain ⟨_outside, _reduction, _named, _domain, history⟩ := actual gamma r initialized named
  have horizon : associatedTransportTime (sequence.pieces piece).1.data tau.1 = tau.1 := by
    simp only [associatedTransportTime, associatedLayerCount,
      (sequence.piece_singleLayer piece).1, (sequence.piece_singleLayer piece).2,
      Nat.sub_self, zero_add, Nat.cast_one, one_mul]
  rw [deleted.deletion.transportNormalizedLineLabeling_apply]
  exact history query (horizon.symm ▸ bounded) (labels line)

/-- Supplied actual ORIGINAL mixed reductions on every genuine geometric
prefix identify their closed local histories with the physical replay
reader and every ordered prefix with its corresponding reader fold.
All choices of actual reductions follow ONE original-initial conull set.
The actual-support premise is essential; there is no unconditional
identity of the two governing laws or their selected trajectories. -/
theorem ae_actualSupports_replayComparison
    (sequence : Section15StructuralSequence parameters ell H)
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    let replayLabels := fun piece => (deleted piece).deletion.transportNormalizedLineLabeling (pieceLabels piece)
    ∀ᵐ initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount ∂volume,
      let trajectories := fun piece =>
        geometricAllOTrajectory (deleted piece) (pieceLabels piece) hd positive tau
          (fun particle => stage sequence deleted labels pieceLabels hd positive tau
            (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
            (labels (equation588PieceLineToCandidateRaw sequence piece ((pieceLabels piece).symm particle))))
      ∀ reductions : ∀ piece, AssociatedTopologicalReduction (sequence.pieces piece).1.data epsilon
          (trajectories piece) tau.1,
        (∀ piece, (reductions piece).lineParticleEquiv = pieceLabels piece) →
        (∀ (count : ℕ) (bounded : count ≤ ell.1),
          stage sequence deleted labels pieceLabels hd positive tau count bounded initial =
            equation594SourcePieceAllOStage sequence deleted labels replayLabels hd positive tau count bounded initial) ∧
        ∀ piece (query : ℝ≥0), query ≤ tau.1 → ∀ line : (sequence.pieces piece).1.data.incidence.Line,
          (alexanderModifiedDynamicsRegularRealization hd positive
            (section5CausalReplayGoverning (replayLabels piece))).trajectory
            (fun p => stage sequence deleted labels pieceLabels hd positive tau
              (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
              (labels (equation588PieceLineToCandidateRaw sequence piece
                ((deleted piece).deletion.lineEquiv.symm ((replayLabels piece).symm p)))))
            query ((replayLabels piece) ((deleted piece).deletion.lineEquiv line)) =
              trajectories piece query ((pieceLabels piece) line) := by
  let replayLabels := fun piece => (deleted piece).deletion.transportNormalizedLineLabeling (pieceLabels piece)
  have histories := ae_inputs sequence deleted labels pieceLabels hd positive tau _
    (fun piece => ae_actual_piece_replay sequence piece (deleted piece) (pieceLabels piece) hd positive tau)
  filter_upwards [histories] with initial histories
  dsimp only
  intro reductions named
  have read piece (query : ℝ≥0) (bounded : query ≤ tau.1)
      (line : (sequence.pieces piece).1.data.incidence.Line) :=
    histories piece _ (reductions piece) (geometricAllOTrajectory_zero _ _ hd positive tau _) (named piece)
      query bounded line
  have history piece (query : ℝ≥0) (bounded : query ≤ tau.1)
      (line : (sequence.pieces piece).1.data.incidence.Line) :
      (alexanderModifiedDynamicsRegularRealization hd positive
        (section5CausalReplayGoverning (replayLabels piece))).trajectory
        (fun p => stage sequence deleted labels pieceLabels hd positive tau
          (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
          (labels (equation588PieceLineToCandidateRaw sequence piece
            ((deleted piece).deletion.lineEquiv.symm ((replayLabels piece).symm p)))))
        query ((replayLabels piece) ((deleted piece).deletion.lineEquiv line)) =
        geometricAllOTrajectory (deleted piece) (pieceLabels piece) hd positive tau
          (fun particle => stage sequence deleted labels pieceLabels hd positive tau
            (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
            (labels (equation588PieceLineToCandidateRaw sequence piece ((pieceLabels piece).symm particle))))
          query ((pieceLabels piece) line) := by
    rw [physical_input_eq (deleted piece).deletion (pieceLabels piece)
      (fun original => stage sequence deleted labels pieceLabels hd positive tau
        (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
        (labels (equation588PieceLineToCandidateRaw sequence piece original)))]
    exact read piece query bounded line
  refine ⟨?_, history⟩
  intro count bounded
  induction count with
  | zero => rfl
  | succ count ih =>
      have before : count < ell.1 := by omega
      let piece := pieceAtIndex ⟨count, before⟩
      have previous : piece.1 - 1 = count := by simp only [piece, pieceAtIndex, Nat.add_sub_cancel]
      let phases := stage sequence deleted labels pieceLabels hd positive tau count before.le initial
      have step : pieceFlow sequence piece (deleted piece) labels (pieceLabels piece) hd positive tau phases =
          pieceLayerMap sequence piece (deleted piece) labels (replayLabels piece) hd positive tau phases := by
        funext particle
        obtain ⟨line, rfl⟩ := labels.surjective particle
        by_cases occurs : line ∈ (equation588CandidateMoleculeData sequence).layers.linesOccurringAt
            (equation588CandidatePieceLayer piece)
        · let original := (equation588PieceLineEquivCandidateLinesOccurringAt sequence piece).symm ⟨line, occurs⟩
          have lineName : equation588PieceLineToCandidateRaw sequence piece original = line :=
            congrArg Subtype.val ((equation588PieceLineEquivCandidateLinesOccurringAt sequence piece).apply_symm_apply ⟨line, occurs⟩)
          have left := pieceFlow_on_line sequence piece (deleted piece) labels (pieceLabels piece)
            hd positive tau phases original
          rw [lineName] at left
          rw [left]
          simp only [pieceLayerMap, Equiv.symm_apply_apply, dite_eq_left occurs]
          have actual := history piece tau.1 le_rfl original
          simpa only [previous] using actual.symm
        · rw [pieceFlow_outside sequence piece (deleted piece) labels (pieceLabels piece)
            hd positive tau phases line occurs]
          simp only [pieceLayerMap, Equiv.symm_apply_apply, dite_eq_right occurs]
      unfold stage equation594SourcePieceAllOStage
      rw [List.ofFn_succ', List.ofFn_succ', List.concat_eq_append, List.foldl_append,
        List.concat_eq_append, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      change pieceFlow sequence piece (deleted piece) labels (pieceLabels piece) hd positive tau phases =
        pieceLayerMap sequence piece (deleted piece) labels (replayLabels piece) hd positive tau
          (equation594SourcePieceAllOStage sequence deleted labels replayLabels hd positive tau count before.le initial)
      rw [← ih before.le]
      exact step

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5GeometricSupportedStages
