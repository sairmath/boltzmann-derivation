module

public import Boltzmann.HardSphere.Section5ActualSourcePieceComposition

/-!
# Actual intermediate states of the ordered source-piece AllO flow

The prefix fold uses precisely the original T1 and the complete occurrence
carrier at every layer. At each original adjacent root interface, the next
piece's actual initial phase equals the preceding piece's terminal phase.
This identity is pointwise, including all selected-flow fallback inputs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5SourcePieceStages
open Classical Boltzmann.Molecule MeasureTheory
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


/-- The actual first `count` original source-piece AllO updates after
original T1, on the complete original particle configuration. -/
def equation594SourcePieceAllOStage
    (sequence : Section15StructuralSequence parameters ell H)
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (deleted piece).target.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (count : ℕ) (bounded : count ≤ ell.1)
    (initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount) :
    Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount :=
  (List.ofFn (fun index : Fin count =>
    pieceLayerMap sequence (pieceAtIndex ⟨index.1, Nat.lt_of_lt_of_le index.2 bounded⟩)
      (deleted (pieceAtIndex ⟨index.1, Nat.lt_of_lt_of_le index.2 bounded⟩)) labels
      (pieceLabels (pieceAtIndex ⟨index.1, Nat.lt_of_lt_of_le index.2 bounded⟩)) hd positive tau)).foldl
    (fun phases flow => flow phases)
    (equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ) initial)

private theorem stage_step
    (sequence : Section15StructuralSequence parameters ell H)
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (deleted piece).target.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (count : ℕ) (bounded : count < ell.1)
    (initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount) :
    equation594SourcePieceAllOStage sequence deleted labels pieceLabels hd positive tau (count + 1) (by omega) initial =
      pieceLayerMap sequence (pieceAtIndex ⟨count, bounded⟩) (deleted (pieceAtIndex ⟨count, bounded⟩))
        labels (pieceLabels (pieceAtIndex ⟨count, bounded⟩)) hd positive tau
        (equation594SourcePieceAllOStage sequence deleted labels pieceLabels hd positive tau count bounded.le initial) := by
  unfold equation594SourcePieceAllOStage
  rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append]
  rfl

private theorem layer_on_line
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (deleted : AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : NormalizedLineLabeling deleted.target.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (phases : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount)
    (line : (sequence.pieces piece).1.data.incidence.Line) :
    pieceLayerMap sequence piece deleted labels pieceLabels hd positive tau phases
        (labels (equation588PieceLineToCandidateRaw sequence piece line)) =
      (alexanderModifiedDynamicsRegularRealization hd positive (section5CausalReplayGoverning pieceLabels)).trajectory
        (fun p => phases (labels (equation588PieceLineToCandidateRaw sequence piece
          (deleted.deletion.lineEquiv.symm (pieceLabels.symm p))))) tau.1
        (pieceLabels (deleted.deletion.lineEquiv line)) := by
  have occurs := (equation588PieceLineEquivCandidateLinesOccurringAt sequence piece line).2
  simp only [pieceLayerMap, Equiv.symm_apply_apply]
  erw [dite_eq_left occurs]
  have original : (equation588PieceLineEquivCandidateLinesOccurringAt sequence piece).symm
      ⟨equation588PieceLineToCandidateRaw sequence piece line, occurs⟩ = line :=
    (equation588PieceLineEquivCandidateLinesOccurringAt sequence piece).symm_apply_apply line
  rw [original]

/-- Adding original T2 to the last actual prefix stage is exactly the
existing original source-piece composition, with identical flow choices. -/
theorem equation594SourcePieceAllOStage_final
    (sequence : Section15StructuralSequence parameters ell H)
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (deleted piece).target.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount) :
    equation593FinalShear labels (tau.1 : ℝ)
      (equation594SourcePieceAllOStage sequence deleted labels pieceLabels hd positive tau ell.1 le_rfl initial) =
      Section5SourcePieceComposition.equation594SourcePieceAllOComposition
        sequence deleted labels pieceLabels hd positive tau initial := rfl

/-- The literal ordered prefix states supply the adjacent physical endpoint
matching on every true original root interface. No reduction or phase
matching premise is needed for this flow identity. -/
theorem sourcePieceAllOStage_adjacent_matching
    (sequence : Section15StructuralSequence parameters ell H)
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (deleted piece).target.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount) :
    let flow := fun piece =>
      (alexanderModifiedDynamicsRegularRealization hd positive
        (section5CausalReplayGoverning (pieceLabels piece))).trajectory
        (fun particle =>
          equation594SourcePieceAllOStage sequence deleted labels pieceLabels hd positive tau
            (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
            (labels (equation588PieceLineToCandidateRaw sequence piece
              ((deleted piece).deletion.lineEquiv.symm ((pieceLabels piece).symm particle)))))
    ∀ (current next : PositiveCumulantLayerIndex ell.1) (adjacent : current.1 + 1 = next.1)
      (line : RootLine (sequence.pieces current).1.data.layers),
      flow next 0 ((pieceLabels next) ((deleted next).deletion.lineEquiv
        (sequence.interfaceLineEquiv current next adjacent line).1)) =
      flow current tau.1 ((pieceLabels current) ((deleted current).deletion.lineEquiv line.1)) := by
  dsimp only
  intro current next adjacent line
  rw [ModifiedDynamicsRegularRealization.trajectory_zero]
  simp only [Equiv.symm_apply_apply]
  have nextIndex : next.1 - 1 = current.1 := by omega
  simp only [nextIndex]
  have lineName : equation588PieceLineToCandidateRaw sequence current line.1 =
      equation588PieceLineToCandidateRaw sequence next (sequence.interfaceLineEquiv current next adjacent line).1 :=
    congrArg (equation588PushoutLineEquivIdentity sequence)
      (equation588PushoutLineMk_interface_eq sequence current next adjacent line)
  rw [← lineName]
  have positiveCurrent := (Finset.mem_Icc.mp current.2).1
  have bounded : current.1 - 1 < ell.1 := by have h := (Finset.mem_Icc.mp current.2).2; omega
  have indexName : pieceAtIndex ⟨current.1 - 1, bounded⟩ = current := by
    apply Subtype.ext
    exact Nat.sub_add_cancel positiveCurrent
  have step := stage_step sequence deleted labels pieceLabels hd positive tau (current.1 - 1) bounded initial
  erw [indexName] at step
  have stageName : equation594SourcePieceAllOStage sequence deleted labels pieceLabels hd positive tau
      (current.1 - 1 + 1) (by omega) initial =
      equation594SourcePieceAllOStage sequence deleted labels pieceLabels hd positive tau
        current.1 (Finset.mem_Icc.mp current.2).2 initial := by
    congr 1
    exact Nat.sub_add_cancel positiveCurrent
  rw [stageName] at step
  rw [step]
  exact layer_on_line sequence current (deleted current) labels (pieceLabels current) hd positive tau _ line.1

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5SourcePieceStages
