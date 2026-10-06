module

public import Boltzmann.HardSphere.Section5ActualSourcePieceTrajectory
public import Boltzmann.Molecule.Section5ActualLifespanShears

/-!
# The actual source-piece AllO composition in equation (5.94)

The maps below use the supplied genuine AllO deletion of each original
source piece and update precisely its complete occurrence carrier. The
outer T1 and T2 are those of the original structural splice.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5SourcePieceComposition
open Classical Boltzmann.Molecule MeasureTheory
open scoped NNReal
noncomputable section

private def layerAtIndex (data : MoleculeData) (lowest : data.layers.bounds.ellLo = 1)
    (index : Fin data.layers.bounds.ellHi) : AtomLayer data.layers.bounds :=
  ⟨index.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

private def frontierIndex (data : MoleculeData) (line : data.incidence.Line) (count : ℕ) : ℕ :=
  min (max count ((data.layers.startLayer line).1 - 1))
    (min (data.layers.finishLayer line).endpointIndex data.layers.bounds.ellHi)

private theorem frontierIndex_zero {data : MoleculeData}
    (coverage : data.layers.AllParticleLinesHaveNonemptyLifespan) (line : data.incidence.Line) :
    frontierIndex data line 0 = (data.layers.startLayer line).1 - 1 := by
  have ordered := (FinishLayer.contains_iff_le_endpointIndex _ _).mp (coverage line)
  have upper := AtomLayer.le_upper (data.layers.startLayer line)
  unfold frontierIndex
  omega


private theorem frontierIndex_last (data : MoleculeData) (line : data.incidence.Line) :
    frontierIndex data line data.layers.bounds.ellHi =
      min (data.layers.finishLayer line).endpointIndex data.layers.bounds.ellHi := by
  unfold frontierIndex
  omega

private theorem frontierIndex_at_occurring {data : MoleculeData}
    (lowest : data.layers.bounds.ellLo = 1) (index : Fin data.layers.bounds.ellHi)
    (line : data.incidence.Line)
    (occurs : line ∈ data.layers.linesOccurringAt (layerAtIndex data lowest index)) :
    frontierIndex data line index.1 = index.1 ∧
      frontierIndex data line (index.1 + 1) = index.1 + 1 := by
  have bounds := (data.layers.mem_linesOccurringAt _ line).mp occurs
  unfold LayerData.LineOccursAt at bounds
  rw [FinishLayer.contains_iff_le_endpointIndex] at bounds
  change (data.layers.startLayer line).1 ≤ index.1 + 1 ∧
    index.1 + 1 ≤ (data.layers.finishLayer line).endpointIndex at bounds
  unfold frontierIndex
  omega

private theorem frontierIndex_outside {data : MoleculeData}
    (lowest : data.layers.bounds.ellLo = 1) (index : Fin data.layers.bounds.ellHi)
    (line : data.incidence.Line)
    (outside : line ∉ data.layers.linesOccurringAt (layerAtIndex data lowest index)) :
    frontierIndex data line index.1 = frontierIndex data line (index.1 + 1) := by
  have bounds : ¬ ((data.layers.startLayer line).1 ≤ index.1 + 1 ∧
      index.1 + 1 ≤ (data.layers.finishLayer line).endpointIndex) := by
    intro inside
    apply outside
    apply (data.layers.mem_linesOccurringAt _ line).mpr
    exact ⟨inside.1, (FinishLayer.contains_iff_le_endpointIndex _ _).mpr inside.2⟩
  unfold frontierIndex
  omega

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

/-- The literal source-piece version of (5.94): original T1, all original
pieces' genuine prescribed AllO flows in increasing layer order, and
original T2. Each layer updates its complete actual occurring-line carrier. -/
def equation594SourcePieceAllOComposition
    (sequence : Section15StructuralSequence parameters ell H)
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (deleted piece).target.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount) :
    Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount :=
  equation593FinalShear labels (tau.1 : ℝ)
    ((List.ofFn (fun index : Fin ell.1 =>
      pieceLayerMap sequence (pieceAtIndex index) (deleted (pieceAtIndex index)) labels
        (pieceLabels (pieceAtIndex index)) hd positive tau)).foldl
          (fun phases flow => flow phases)
          (equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ) initial))

private theorem composition_of_actual_pieces
    (sequence : Section15StructuralSequence parameters ell H)
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (deleted piece).target.incidence)
    {d : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth}
    {gamma : RawTrajectory d (equation588CandidateMoleculeData sequence).incidence.lineCount}
    (r : AssociatedTopologicalReduction (equation588CandidateMoleculeData sequence) epsilon gamma tau.1)
    (domain : r.absoluteClockAtomTimes ∈
      definition73RealAssociatedTimeDomain (equation588CandidateMoleculeData sequence).layers tau)
    (selected : ∀ piece : PositiveCumulantLayerIndex ell.1,
      let start : ℝ≥0 := ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1
      ∀ time ≤ tau.1, ∀ line : (sequence.pieces piece).1.data.incidence.Line,
        (alexanderModifiedDynamicsRegularRealization r.dimension_at_least_two r.epsilon_pos
          (section5CausalReplayGoverning (pieceLabels piece))).trajectory
          (fun p => gamma start (r.lineParticleEquiv (equation588PieceLineToCandidateRaw sequence piece
            ((deleted piece).deletion.lineEquiv.symm ((pieceLabels piece).symm p)))))
          time ((pieceLabels piece) ((deleted piece).deletion.lineEquiv line)) =
            gamma (time + start) (r.lineParticleEquiv (equation588PieceLineToCandidateRaw sequence piece line))) :
    equation594SourcePieceAllOComposition sequence deleted r.lineParticleEquiv pieceLabels
      r.dimension_at_least_two r.epsilon_pos tau (gamma 0) =
        gamma (associatedTransportTime (equation588CandidateMoleculeData sequence) tau.1) := by
  let data := equation588CandidateMoleculeData sequence
  have lowest : data.layers.bounds.ellLo = 1 := rfl
  have coverage := equation588CandidateMoleculeData_allParticleLinesHaveNonemptyLifespan sequence
  let state (count : ℕ) : Configuration d data.incidence.lineCount :=
    fun particle => gamma ((frontierIndex data (r.lineParticleEquiv.symm particle) count : ℕ) * tau.1) particle
  let maps (index : Fin data.layers.bounds.ellHi) :=
    pieceLayerMap sequence (pieceAtIndex index) (deleted (pieceAtIndex index)) r.lineParticleEquiv
      (pieceLabels (pieceAtIndex index)) r.dimension_at_least_two r.epsilon_pos tau
  have step (index : Fin data.layers.bounds.ellHi) : maps index (state index.1) = state (index.1 + 1) := by
    funext particle
    obtain ⟨line, rfl⟩ := r.lineParticleEquiv.surjective particle
    let piece := pieceAtIndex index
    let layer := equation588CandidatePieceLayer piece
    by_cases occurs : line ∈ data.layers.linesOccurringAt layer
    · let original := (equation588PieceLineEquivCandidateLinesOccurringAt sequence piece).symm ⟨line, occurs⟩
      have lineName : equation588PieceLineToCandidateRaw sequence piece original = line :=
        congrArg Subtype.val ((equation588PieceLineEquivCandidateLinesOccurringAt sequence piece).apply_symm_apply ⟨line, occurs⟩)
      have inputs : (fun p => state index.1 (r.lineParticleEquiv (equation588PieceLineToCandidateRaw sequence piece
          ((deleted piece).deletion.lineEquiv.symm ((pieceLabels piece).symm p))))) =
          (fun p => gamma (((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1)
            (r.lineParticleEquiv (equation588PieceLineToCandidateRaw sequence piece
              ((deleted piece).deletion.lineEquiv.symm ((pieceLabels piece).symm p))))) := by
        funext p
        let originalLine := (deleted piece).deletion.lineEquiv.symm ((pieceLabels piece).symm p)
        have inLayer : equation588PieceLineToCandidateRaw sequence piece originalLine ∈
            data.layers.linesOccurringAt (layerAtIndex data lowest index) :=
          (equation588PieceLineEquivCandidateLinesOccurringAt sequence piece originalLine).2
        change gamma ((frontierIndex data (r.lineParticleEquiv.symm
          (r.lineParticleEquiv (equation588PieceLineToCandidateRaw sequence piece originalLine))) index.1 : ℕ) * tau.1) _ = _
        rw [Equiv.symm_apply_apply, (frontierIndex_at_occurring lowest index _ inLayer).1]
        have current : piece.1 - 1 = index.1 := by simp only [piece, pieceAtIndex, Nat.add_sub_cancel]
        rw [current]
      change pieceLayerMap sequence piece (deleted piece) r.lineParticleEquiv (pieceLabels piece)
        r.dimension_at_least_two r.epsilon_pos tau (state index.1) (r.lineParticleEquiv line) = _
      simp only [pieceLayerMap, Equiv.symm_apply_apply]
      erw [dite_eq_left occurs]
      rw [inputs, selected piece tau.1 le_rfl original, lineName]
      change gamma (tau.1 + ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1) (r.lineParticleEquiv line) =
        gamma ((frontierIndex data (r.lineParticleEquiv.symm (r.lineParticleEquiv line)) (index.1 + 1) : ℕ) * tau.1)
          (r.lineParticleEquiv line)
      rw [Equiv.symm_apply_apply, (frontierIndex_at_occurring lowest index line occurs).2]
      apply congrArg (fun time : ℝ≥0 => gamma time (r.lineParticleEquiv line))
      simp only [piece, pieceAtIndex, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    · change pieceLayerMap sequence piece (deleted piece) r.lineParticleEquiv (pieceLabels piece)
        r.dimension_at_least_two r.epsilon_pos tau (state index.1) (r.lineParticleEquiv line) = _
      simp only [pieceLayerMap, Equiv.symm_apply_apply]
      erw [dite_eq_right occurs]
      simp only [state, Equiv.symm_apply_apply, frontierIndex_outside lowest index line occurs]
  have initial : equation593InitialShearMeasurableEquiv r.lineParticleEquiv (tau.1 : ℝ) (gamma 0) = state 0 := by
    funext particle
    obtain ⟨line, rfl⟩ := r.lineParticleEquiv.surjective particle
    change Kinetic.freeTransport
      (equation593InitialShearDuration data (tau.1 : ℝ)
        (r.lineParticleEquiv.symm (r.lineParticleEquiv line))) (gamma 0 (r.lineParticleEquiv line)) = _
    simp only [state, Equiv.symm_apply_apply]
    rw [frontierIndex_zero (data := data) coverage]
    exact (r.actualReduction_initial_and_final_lifespan_shears lowest domain line).1.symm
  have fold (count : ℕ) (bounded : count ≤ data.layers.bounds.ellHi) :
      (List.ofFn (fun index : Fin count => maps ⟨index.1, Nat.lt_of_lt_of_le index.2 bounded⟩)).foldl
        (fun phases flow => flow phases)
        (equation593InitialShearMeasurableEquiv r.lineParticleEquiv (tau.1 : ℝ) (gamma 0)) = state count := by
    induction count with
    | zero => simpa only [List.ofFn_zero, List.foldl_nil] using initial
    | succ count ih =>
        rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil]
        change maps ⟨count, by omega⟩
          ((List.ofFn (fun index : Fin count => maps ⟨index.1, Nat.lt_of_lt_of_le index.2 (by omega)⟩)).foldl
            (fun phases flow => flow phases)
            (equation593InitialShearMeasurableEquiv r.lineParticleEquiv (tau.1 : ℝ) (gamma 0))) = _
        rw [ih (by omega)]
        exact step ⟨count, by omega⟩
  change equation593FinalShear r.lineParticleEquiv (tau.1 : ℝ)
    ((List.ofFn maps).foldl (fun phases flow => flow phases)
      (equation593InitialShearMeasurableEquiv r.lineParticleEquiv (tau.1 : ℝ) (gamma 0))) = _
  have all : (List.ofFn maps).foldl (fun phases flow => flow phases)
      (equation593InitialShearMeasurableEquiv r.lineParticleEquiv (tau.1 : ℝ) (gamma 0)) =
        state data.layers.bounds.ellHi := by
    simpa only using fold data.layers.bounds.ellHi le_rfl
  rw [all]
  funext particle
  obtain ⟨line, rfl⟩ := r.lineParticleEquiv.surjective particle
  change Kinetic.freeTransport
    (equation593FinalShearDuration data (tau.1 : ℝ)
      (r.lineParticleEquiv.symm (r.lineParticleEquiv line))) _ = _
  simp only [state, Equiv.symm_apply_apply, frontierIndex_last]
  exact (r.actualReduction_initial_and_final_lifespan_shears lowest domain line).2.symm


/-- The actual original mixed reduction satisfies the full source-piece
version of (5.94): original T1, the supplied genuine AllO prescribed flows
of all original pieces in increasing order, and original T2. The one
original-initial conull set precedes every actual reduction. -/
theorem ae_actualReduction_equation594_sourcePieceAllOComposition
    (sequence : Section15StructuralSequence parameters ell H)
    (globalDeleted : AllODeletedCMolecule (equation588CandidateMoleculeData sequence))
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (deleted piece).target.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d (equation588CandidateMoleculeData sequence).incidence.lineCount)
        (r : AssociatedTopologicalReduction (equation588CandidateMoleculeData sequence) epsilon gamma tau.1),
        gamma 0 = initial → r.lineParticleEquiv = labels →
        equation594SourcePieceAllOComposition sequence deleted labels pieceLabels hd positive tau initial =
          gamma (associatedTransportTime (equation588CandidateMoleculeData sequence) tau.1) := by
  let wf := equation588CandidateMoleculeData_wellFormed sequence
  let presentations := wf.definition73AtomBranchPresentationFamily
  let schedule := wf.parentAcyclic.definition73AtomLinearization
  have dimension : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) hd
  filter_upwards
    [ae_all_iff.mpr (fun piece =>
      Section5SourcePieceTrajectory.ae_actualReduction_sourcePieceAllO_selectedTrajectory
        sequence piece globalDeleted.deletion (deleted piece).deletion labels (pieceLabels piece) hd positive tau),
     schedule.ae_definition73PhysicalInitial_actualReduction_regularContact_domain_injective
       wf.linePathWellFormed presentations dimension positive tau] with initial pieces generic
  intro gamma r initialized labelsEq
  have domain := (generic gamma r initialized).2.1
  have selected := fun piece => pieces piece gamma r initialized labelsEq
  rw [← labelsEq] at selected
  have result := composition_of_actual_pieces sequence deleted pieceLabels r domain selected
  rw [initialized, labelsEq] at result
  exact result

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5SourcePieceComposition
