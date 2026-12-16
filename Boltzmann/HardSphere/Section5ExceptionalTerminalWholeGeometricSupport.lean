module

public import Boltzmann.HardSphere.Section5ExceptionalTerminalResidualGate
public import Boltzmann.HardSphere.Section5WholeResidualLocalContact
public import Boltzmann.HardSphere.Section5ResidualContactCoordinates
public import Boltzmann.HardSphere.Section5GeometricHistoryFromGateCompatibility
public import Boltzmann.HardSphere.Section5SelectedGeometricMixedSupport
public import Boltzmann.Molecule.Definition317GeometricGateNormalForm

/-!
# Whole geometric support for the original exceptional-terminal splice

The original structural stages and genuine piece supports supply the
actual whole history before every query or pair. The complete original
cut comparison gives the missing local residual test. Existing physical
gate normal form and generic closed-history selection then construct the
whole selected geometric reduction, retaining the original absolute atom
clocks and the literal T1/pieces/T2 endpoint.

Only fullness of the original pieces is required: no terminal regular
qualification, terminal root descent, or removal of initial links occurs.
The conclusion applies to the original full branches without replacing
the broad error carrier or its existing absent/nonfull zero contributions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5ExceptionalTerminalWholeGeometricSupport
open Classical Boltzmann.Molecule MeasureTheory
open Section5GeometricSourceStages Section5GeometricSourceNullImages
open Section5GeometricSupportHistory Definition322323GeometricDynamicsIntegral
open Definition317GeometricGateNormalForm
open scoped NNReal
noncomputable section

/-- On one original initial conull set, actual original full piece supports
construct a whole reduction and actual C-reader whose every residual
physical contact is an actual collision of that SAME whole trajectory.
The actual reader, whole trajectory and piece inputs are fixed before all
pieces, positive partial queries and unordered physical pairs. -/
private theorem residual_collision
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence : Section15StructuralSequence parameters ell H)
    (full : ∀ piece, (sequence.pieces piece).1.data.IsFull)
    (globalDeleted : AllODeletedCMolecule (equation588CandidateMoleculeData sequence))
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount ∂volume,
      let inputs := fun piece particle => stage sequence deleted labels pieceLabels hd positive tau
        (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
        (labels (equation588PieceLineToCandidateRaw sequence piece ((pieceLabels piece).symm particle)))
      (∀ piece : PositiveCumulantLayerIndex ell.1,
        inputs piece ∈ geometricReductionSupport (deleted piece) (pieceLabels piece) hd positive tau) →
      ∃ (gamma : RawTrajectory d (equation588CandidateMoleculeData sequence).incidence.lineCount)
        (whole : AssociatedTopologicalReduction (equation588CandidateMoleculeData sequence) epsilon gamma tau.1)
        (targetGamma : RawTrajectory d globalDeleted.target.incidence.lineCount)
        (actual : AssociatedTopologicalReduction globalDeleted.target epsilon targetGamma tau.1),
        gamma 0 = initial ∧ whole.lineParticleEquiv = labels ∧
        composition sequence deleted labels pieceLabels hd positive tau initial =
          gamma (associatedTransportTime (equation588CandidateMoleculeData sequence) tau.1) ∧
        targetGamma 0 = globalDeleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d initial ∧
        AdmissibleTrajectory epsilon targetGamma ∧
        actual.lineParticleEquiv = globalDeleted.deletion.transportNormalizedLineLabeling labels ∧
        actual.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain globalDeleted.target.layers tau ∧
        (∀ time ≤ associatedTransportTime (equation588CandidateMoleculeData sequence) tau.1, ∀ particle,
          targetGamma time (finCongr globalDeleted.deletion.lineCount_eq particle) = gamma time particle) ∧
        ∀ (piece : PositiveCumulantLayerIndex ell.1) (query : ℝ≥0), 0 < query → query ≤ tau.1 →
          ∀ pair : DistinctParticlePair (equation588CandidateMoleculeData sequence).incidence.lineCount,
            let absoluteQuery := query + ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1
            let targetPair := distinctLabelPairCongr (finCongr globalDeleted.deletion.lineCount_eq) pair
            InitialPastResidual (globalDeleted.deletion.transportNormalizedLineLabeling labels) actual
              absoluteQuery targetPair →
            ParticlePairPrecollisionalAt epsilon targetGamma absoluteQuery targetPair →
            ParticlePairCollisionAt epsilon gamma absoluteQuery pair := by
  let sourceWF := globalDeleted.deletion.source_wellFormed
  let targetWF := globalDeleted.wellFormed
  let presentations := sourceWF.definition73AtomBranchPresentationFamily
  have sourceGeneric := sourceWF.parentAcyclic.definition73AtomLinearization.ae_definition73PhysicalInitial_actualReduction_regularContact_domain_injective
      sourceWF.linePathWellFormed presentations (lt_of_lt_of_le (by decide : 0 < 2) hd) positive tau
  have targetGeneric := targetWF.parentAcyclic.definition73AtomLinearization.ae_definition73PhysicalInitial_actualReduction_regularContact_domain_injective
      targetWF.linePathWellFormed targetWF.definition73AtomBranchPresentationFamily
      (lt_of_lt_of_le (by decide : 0 < 2) hd) positive tau
  have preserving : MeasurePreserving (globalDeleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d)
      volume volume := volume_measurePreserving_piCongrLeft
        (fun _ : Fin globalDeleted.target.incidence.lineCount => PhasePoint d)
        (finCongr globalDeleted.deletion.lineCount_eq)
  filter_upwards [Section15StructuralEngine.Section5WholeResidualLocalContact.ae_geometricPieceSupport_residual_local_contact
    sequence globalDeleted deleted labels pieceLabels hd positive tau,
    ae_actualSupports_original_history sequence deleted labels pieceLabels hd positive tau,
    Section15StructuralEngine.Section5GeometricSourceStagesAE.ae_geometric_collision_iff sequence deleted labels pieceLabels hd positive tau,
    sourceGeneric, preserving.quasiMeasurePreserving.ae targetGeneric]
    with initial contacts histories pieceGeometry originalGeneric readerGeneric
  dsimp only
  intro supported
  obtain ⟨gamma, whole, targetGamma, actual, initialized, named, endpoint, targetInitial,
    admissible, actualNamed, same, contact⟩ := contacts supported
  obtain ⟨regular, domain, distinct⟩ := originalGeneric gamma whole initialized
  have actualDomain := (readerGeneric targetGamma actual targetInitial).2.1
  choose reductions pieceNamed using supported
  have history := histories gamma whole initialized named reductions pieceNamed
  refine ⟨gamma, whole, targetGamma, actual, initialized, named, endpoint, targetInitial,
    admissible, actualNamed, actualDomain, same, ?_⟩
  intro piece query queryPositive bounded pair residual precollisional
  obtain ⟨first, second, different, pairEq, _localPrecollision, collisionIff⟩ :=
    contact piece query queryPositive bounded pair residual precollisional
  let pieceGamma := geometricAllOTrajectory (deleted piece) (pieceLabels piece) hd positive tau
    (fun particle => stage sequence deleted labels pieceLabels hd positive tau
      (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
      (labels (equation588PieceLineToCandidateRaw sequence piece ((pieceLabels piece).symm particle))))
  have pieceAdmissible : AdmissibleTrajectory epsilon pieceGamma := (pieceGeometry piece).1
  have reader : ∀ time ≤ query, ∀ line : (sequence.pieces piece).1.data.incidence.Line,
      targetGamma (time + ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1)
        (globalDeleted.deletion.transportNormalizedLineLabeling labels
          (globalDeleted.deletion.lineEquiv (equation588PieceLineToCandidateRaw sequence piece line))) =
      pieceGamma time (pieceLabels piece line) := by
    intro time timeBound line
    have finish : tau.1 + ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1 = (piece.1 : ℝ≥0) * tau.1 := by
      calc
        _ = ((piece.1 - 1 + 1 : ℕ) : ℝ≥0) * tau.1 := by
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
        _ = _ := by rw [Nat.sub_add_cancel (Finset.mem_Icc.mp piece.2).1]
    have wholeHorizon : associatedTransportTime (equation588CandidateMoleculeData sequence) tau.1 =
        (ell.1 : ℝ≥0) * tau.1 := by
      change ((ell.1 - 1 + 1 : ℕ) : ℝ≥0) * tau.1 = _
      rw [Nat.sub_add_cancel (Finset.mem_Icc.mp ell.2).1]
    have absoluteBound : time + ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1 ≤
        associatedTransportTime (equation588CandidateMoleculeData sequence) tau.1 := by
      rw [wholeHorizon]
      calc
        _ ≤ tau.1 + ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1 := add_le_add (timeBound.trans bounded) le_rfl
        _ = _ := finish
        _ ≤ _ := by gcongr; exact_mod_cast (Finset.mem_Icc.mp piece.2).2
    rw [globalDeleted.deletion.transportNormalizedLineLabeling_apply]
    exact (same _ absoluteBound _).trans (history piece time (timeBound.trans bounded) line).symm
  have pairReader : pair.1 = Sym2.map
      (fun particle => labels (equation588PieceLineToCandidateRaw sequence piece
        ((pieceLabels piece).symm particle))) (distinctParticlePair first second different).1 := by
    change pair.1 = Sym2.map _ (Sym2.mk first second)
    rw [Sym2.map_mk]
    exact pairEq
  have tested := Section5ExceptionalTerminalResidualGate.full_sourcePieceResidual_physicalGeometricNext sequence full piece
    globalDeleted.deletion (deleted piece).deletion labels (pieceLabels piece) presentations
    (whole.absoluteClockEdgePhase, whole.absoluteClockAtomTimes) regular domain distinct
    admissible actual actualDomain pieceGamma pieceAdmissible query queryPositive bounded reader
    (distinctParticlePair first second different) pair pairReader residual
  exact collisionIff.mpr tested


/-- On ONE original initial conull set, genuine geometric supports of
all original full pieces imply genuine geometric support of the original
mixed whole, together with the exact original composition endpoint. -/
theorem ae_geometricPieceSupport_whole_geometric_support
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence : Section15StructuralSequence parameters ell H)
    (full : ∀ piece, (sequence.pieces piece).1.data.IsFull)
    (globalDeleted : AllODeletedCMolecule (equation588CandidateMoleculeData sequence))
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount ∂volume,
      let inputs := fun piece particle => stage sequence deleted labels pieceLabels hd positive tau
        (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
        (labels (equation588PieceLineToCandidateRaw sequence piece ((pieceLabels piece).symm particle)))
      (∀ piece : PositiveCumulantLayerIndex ell.1,
        inputs piece ∈ geometricReductionSupport (deleted piece) (pieceLabels piece) hd positive tau) →
      initial ∈ geometricReductionSupport globalDeleted labels hd positive tau ∧
      composition sequence deleted labels pieceLabels hd positive tau initial =
        geometricAllOTrajectory globalDeleted labels hd positive tau initial
          (associatedTransportTime (equation588CandidateMoleculeData sequence) tau.1) := by
  let targetLabels := globalDeleted.deletion.transportNormalizedLineLabeling labels
  have targetLowest : 1 ≤ globalDeleted.target.layers.bounds.ellLo := by
    rw [← globalDeleted.deletion.bounds_eq]
    exact Nat.le_refl 1
  have preserving : MeasurePreserving (globalDeleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d)
      volume volume := volume_measurePreserving_piCongrLeft
        (fun _ : Fin globalDeleted.target.incidence.lineCount => PhasePoint d)
        (finCongr globalDeleted.deletion.lineCount_eq)
  have normalForm := ae_actualReduction_geometric_gate_iff globalDeleted.wellFormed globalDeleted.isCMolecule
    targetLabels (lt_of_lt_of_le (by decide : 0 < 2) hd) positive tau
  have identification := ae_actualReduction_geometric_history_of_gate_compatibility
    globalDeleted.wellFormed globalDeleted.isCMolecule targetLabels hd positive tau targetLowest
  filter_upwards
    [residual_collision sequence full globalDeleted deleted labels pieceLabels hd positive tau,
     preserving.quasiMeasurePreserving.ae normalForm,
     preserving.quasiMeasurePreserving.ae identification,
     Section5SelectedGeometricMixedSupport.ae_actualReduction_selected_geometric_reduction_of_closed_history
       globalDeleted labels hd positive tau
         (show 1 ≤ (equation588CandidateMoleculeData sequence).layers.bounds.ellLo from le_rfl)]
    with initial assembled normal identify transport
  dsimp only
  intro supported
  obtain ⟨gamma, whole, targetGamma, actual, initialized, named, endpoint, targetInitial,
    admissible, actualNamed, _domain, same, collisions⟩ := assembled supported
  have horizons : associatedTransportTime (equation588CandidateMoleculeData sequence) tau.1 =
      associatedTransportTime globalDeleted.target tau.1 :=
    associatedTransportTime_eq_of_bounds globalDeleted.deletion.bounds_eq tau.1
  have sourceHorizon : associatedTransportTime (equation588CandidateMoleculeData sequence) tau.1 =
      (ell.1 : ℝ≥0) * tau.1 := by
    change ((ell.1 - 1 + 1 : ℕ) : ℝ≥0) * tau.1 = _
    rw [Nat.sub_add_cancel (Finset.mem_Icc.mp ell.2).1]
  have compatible (query : ℝ≥0)
      (before : query < associatedTransportTime (equation588CandidateMoleculeData sequence) tau.1)
      (pair : DistinctParticlePair globalDeleted.target.incidence.lineCount)
      (precollisional : ParticlePairPrecollisionalAt epsilon targetGamma query pair)
      (history : AdmissibleHistory d globalDeleted.target.incidence.lineCount epsilon query)
      (historyEq : history.1 = restrictTrajectory targetGamma query) :
      definition317GeometricGoverning tau.1 targetLabels query history pair = true ↔
        MoleculePrescribedGate globalDeleted.target targetLabels (actual.completedBefore query) pair := by
    have targetBound := before.le.trans horizons.le
    have residualGate : InitialPastResidual targetLabels actual query pair →
        MoleculePrescribedGate globalDeleted.target targetLabels (actual.completedBefore query) pair := by
      intro residual
      obtain ⟨originalPair, rfl⟩ :=
        (distinctLabelPairCongr (finCongr globalDeleted.deletion.lineCount_eq)).surjective pair
      have queryPositive := section5_initialPastResidual_query_pos targetLabels actual _ residual
      obtain ⟨piece, localQuery, localPositive, localBound, timeEq⟩ :=
        section5_exists_originalPiece_partialQuery ell.1 tau query queryPositive (before.le.trans sourceHorizon.le)
      have occurred := collisions piece localQuery localPositive localBound originalPair
        (by simpa only [← timeEq] using residual)
        (by simpa only [← timeEq] using precollisional)
      have originalCollision : ParticlePairCollisionAt epsilon gamma query originalPair := by
        simpa only [← timeEq] using occurred
      have targetCollision := section5_collision_of_closed_physical_reader
        (finCongr globalDeleted.deletion.lineCount_eq)
        (associatedTransportTime (equation588CandidateMoleculeData sequence) tau.1)
        (fun time inside particle => (same time inside particle).symm)
        query before originalPair originalCollision
      have gate := (actual.section5_particlePairCollision_iff_completedBeforeGate query targetBound _).mp
        targetCollision |>.2
      simpa only [actualNamed] using gate
    have read := normal targetGamma actual targetInitial actualNamed admissible
      query targetBound history historyEq pair
    exact read.trans ⟨fun accepted => accepted.elim id residualGate, Or.inl⟩
  have targetHistory := identify targetGamma actual targetInitial actualNamed (by
    intro query before pair precollisional history historyEq
    exact compatible query (before.trans_le horizons.ge) pair precollisional history historyEq)
  have history : ∀ query ≤ associatedTransportTime (equation588CandidateMoleculeData sequence) tau.1,
      geometricAllOTrajectory globalDeleted labels hd positive tau initial query = gamma query := by
    intro query bounded
    funext particle
    change (alexanderModifiedDynamicsRegularRealization hd positive
      (definition317GeometricGoverning tau.1 targetLabels)).trajectory
      (globalDeleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d initial)
      query (finCongr globalDeleted.deletion.lineCount_eq particle) = gamma query particle
    exact (congrFun ((trajectoryPrefixEquivalent_iff.mp targetHistory) query (bounded.trans horizons.le))
      (finCongr globalDeleted.deletion.lineCount_eq particle)).trans (same query bounded particle)
  obtain ⟨selected, selectedNamed, _sameOriginalTimes⟩ :=
    transport gamma whole initialized named (trajectoryPrefixEquivalent_iff.mpr history)
  exact ⟨⟨selected, selectedNamed⟩, endpoint.trans (history _ le_rfl).symm⟩

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5ExceptionalTerminalWholeGeometricSupport
