module

public import Boltzmann.HardSphere.Section5SourcePieceAllOStages
public import Boltzmann.HardSphere.AlexanderModifiedFiniteFibers

/-!
# Actual unsigned source-piece operators on the original full configuration

Each map updates the complete original occurrence carrier with its genuine
AllO replay and leaves the other coordinates fixed. The indicator is the
existence of an actual ORIGINAL mixed reduction with the original labels.
All full-coordinate raw fibers are finite by the physical backward decoder,
including the exceptional stationary fallback. No supplied finite-fiber or
universal-summability field is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5SourcePieceOperators
open Classical Boltzmann.Molecule MeasureTheory Set
open scoped NNReal
noncomputable section

private theorem finite_injected_replay_fiber
    {data : MoleculeData} (labels : NormalizedLineLabeling data.incidence)
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (query : ℝ≥0)
    (embedding : Fin data.incidence.lineCount ↪ Fin N)
    (update : Configuration d N → Configuration d N)
    (updated : ∀ phases particle, update phases (embedding particle) =
      (alexanderModifiedDynamicsRegularRealization hd positive
        (section5CausalReplayGoverning labels)).trajectory
        (fun p => phases (embedding p)) query particle)
    (unchanged : ∀ phases particle, particle ∉ range embedding → update phases particle = phases particle)
    (output : Configuration d N) :
    {initial | update initial = output}.Finite := by
  let selected : Fin N → Prop := fun particle => particle ∈ range embedding
  let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => PhasePoint d) selected
  letI : Fintype (range embedding) := Subtype.fintype selected
  let index := Equiv.ofInjective embedding embedding.injective
  let rename := MeasurableEquiv.piCongrLeft
    (fun _ : Fin data.incidence.lineCount => PhasePoint d) index.symm
  letI : Fintype {p : Fin N // ¬selected p} := Subtype.fintype (fun p => ¬selected p)
  letI : MeasureSpace ({p : Fin N // ¬selected p} → PhasePoint d) := MeasureSpace.pi
  letI : MeasureSpace (Configuration d data.incidence.lineCount × ({p : Fin N // ¬selected p} → PhasePoint d)) :=
    Measure.prod.measureSpace
  let chart := split.trans (rename.prodCongr (MeasurableEquiv.refl ({p : Fin N // ¬selected p} → PhasePoint d)))
  have first (phases : Configuration d N) (particle : Fin data.incidence.lineCount) :
      (chart phases).1 particle = phases (embedding particle) := by
    have read := MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : Fin data.incidence.lineCount => PhasePoint d) index.symm ((split phases).1) (index particle)
    rw [Equiv.symm_apply_apply] at read
    exact read
  have chartUpdated (phases : Configuration d N) : chart (update phases) =
      ((alexanderModifiedDynamicsRegularRealization hd positive
        (section5CausalReplayGoverning labels)).trajectory (chart phases).1 query, (chart phases).2) := by
    apply Prod.ext
    · funext particle
      rw [first, updated]
      have inputEq : (fun p => phases (embedding p)) = (chart phases).1 := by
        funext p
        exact (first phases p).symm
      rw [inputEq]
    · funext particle
      exact unchanged phases particle.1 particle.2
  have finiteLocal := finite_fiber_alexanderModifiedFlow hd positive
    (section5CausalReplayGoverning labels) query (chart output).1
  have finiteProduct := finiteLocal.prod (finite_singleton (chart output).2)
  apply (Set.Finite.preimage chart.injective.injOn finiteProduct).subset
  intro initial atOutput
  change (chart initial).1 ∈ {z | (alexanderModifiedDynamicsRegularRealization hd positive
      (section5CausalReplayGoverning labels)).flowMap query z = (chart output).1} ∧
    (chart initial).2 ∈ {(chart output).2}
  have result := chartUpdated initial
  rw [atOutput] at result
  exact ⟨(congrArg Prod.fst result).symm, (congrArg Prod.snd result).symm⟩

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- The actual full-coordinate source-piece update, including every occurring line. -/
def sourcePieceAllOUpdate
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



private theorem layer_on_line
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (deleted : AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : NormalizedLineLabeling deleted.target.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (phases : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount)
    (line : (sequence.pieces piece).1.data.incidence.Line) :
    sourcePieceAllOUpdate sequence piece deleted labels pieceLabels hd positive tau phases
        (labels (equation588PieceLineToCandidateRaw sequence piece line)) =
      (alexanderModifiedDynamicsRegularRealization hd positive (section5CausalReplayGoverning pieceLabels)).trajectory
        (fun p => phases (labels (equation588PieceLineToCandidateRaw sequence piece
          (deleted.deletion.lineEquiv.symm (pieceLabels.symm p))))) tau.1
        (pieceLabels (deleted.deletion.lineEquiv line)) := by
  have occurs := (equation588PieceLineEquivCandidateLinesOccurringAt sequence piece line).2
  simp only [sourcePieceAllOUpdate, Equiv.symm_apply_apply]
  erw [dite_eq_left occurs]
  have original : (equation588PieceLineEquivCandidateLinesOccurringAt sequence piece).symm
      ⟨equation588PieceLineToCandidateRaw sequence piece line, occurs⟩ = line :=
    (equation588PieceLineEquivCandidateLinesOccurringAt sequence piece).symm_apply_apply line
  rw [original]


/-- The actual update has finite complete raw fibers at every output. -/
theorem finite_fiber_sourcePieceAllOUpdate
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (deleted : AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : NormalizedLineLabeling deleted.target.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (output : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount) :
    {initial | sourcePieceAllOUpdate sequence piece deleted labels pieceLabels hd positive tau initial = output}.Finite := by
  let embedding : Fin deleted.target.incidence.lineCount ↪
      Fin (equation588CandidateMoleculeData sequence).incidence.lineCount :=
    ⟨fun particle => labels (equation588PieceLineToCandidateRaw sequence piece
      (deleted.deletion.lineEquiv.symm (pieceLabels.symm particle))), by
      intro first second equal
      exact pieceLabels.symm.injective (deleted.deletion.lineEquiv.symm.injective
        (equation588PieceLineToCandidateRaw_injective sequence piece (labels.injective equal)))⟩
  apply finite_injected_replay_fiber pieceLabels hd positive tau.1 embedding
    (sourcePieceAllOUpdate sequence piece deleted labels pieceLabels hd positive tau) _ _ output
  · intro phases particle
    have result := layer_on_line sequence piece deleted labels pieceLabels hd positive tau phases
      (deleted.deletion.lineEquiv.symm (pieceLabels.symm particle))
    simp only [Equiv.apply_symm_apply] at result
    exact result
  · intro phases particle absent
    unfold sourcePieceAllOUpdate
    split
    · rename_i occurs
      exfalso
      apply absent
      let original := (equation588PieceLineEquivCandidateLinesOccurringAt sequence piece).symm
        ⟨labels.symm particle, occurs⟩
      refine ⟨pieceLabels (deleted.deletion.lineEquiv original), ?_⟩
      change labels (equation588PieceLineToCandidateRaw sequence piece
        (deleted.deletion.lineEquiv.symm (pieceLabels.symm
          (pieceLabels (deleted.deletion.lineEquiv original))))) = particle
      simp only [Equiv.symm_apply_apply]
      have read := congrArg Subtype.val
        ((equation588PieceLineEquivCandidateLinesOccurringAt sequence piece).apply_symm_apply
          ⟨labels.symm particle, occurs⟩)
      exact (congrArg labels read).trans (labels.apply_symm_apply particle)
    · rfl


/-- Original mixed source-piece support on the genuine selected AllO
trajectory read from its full-coordinate input. -/
def sourcePieceOriginalSupport
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (deleted : AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (originalLabels : NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    Set (Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount) :=
  let pieceLabels := deleted.deletion.transportNormalizedLineLabeling originalLabels
  {phases | ∃ actual : AssociatedTopologicalReduction (sequence.pieces piece).1.data epsilon
      (fun time particle => (alexanderModifiedDynamicsRegularRealization hd positive
        (section5CausalReplayGoverning pieceLabels)).trajectory
        (fun p => phases (labels (equation588PieceLineToCandidateRaw sequence piece
          (deleted.deletion.lineEquiv.symm (pieceLabels.symm p))))) time
        (pieceLabels (deleted.deletion.lineEquiv (originalLabels.symm particle)))) tau.1,
    actual.lineParticleEquiv = originalLabels}

/-- The genuine unsigned original mixed piece operator: its original
support indicator inside the complete actual raw-fiber sum. -/
def sourcePieceUnsignedOperator
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (deleted : AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (originalLabels : NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (density : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount → ℝ)
    (output : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount) : ℝ :=
  ∑' initial : {initial // sourcePieceAllOUpdate sequence piece deleted labels
      (deleted.deletion.transportNormalizedLineLabeling originalLabels) hd positive tau initial = output},
    (sourcePieceOriginalSupport sequence piece deleted labels originalLabels hd positive tau).indicator density initial.1

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5SourcePieceOperators
