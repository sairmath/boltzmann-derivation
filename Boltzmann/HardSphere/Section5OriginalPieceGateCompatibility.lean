module

public import Boltzmann.HardSphere.Section5OriginalPieceResidualCollision
public import Boltzmann.HardSphere.Section5ResidualContactCoordinates
public import Boltzmann.Molecule.Definition317GeometricPrefixBoundaryRigidity

/-!
# Actual whole geometric gate compatibility from original piece supports

The fixed original-piece residual collision theorem and literal ceiling
query coordinates discharge the residual at EVERY original closed query.
Strict interior collisions transfer through the exact physical history;
the terminal case uses existing full-history exhaustion instead of an
unsupported outgoing-germ inference. The actual C-reader normal form then
gives geometric/actual gate equivalence at every physical precollision.
This constructs the compatibility from piece supports, without assuming
selected whole geometric support or the desired governing conclusion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5OriginalPieceGateCompatibility
open Classical Boltzmann.Molecule MeasureTheory
open Section15StructuralEngine.Section5GeometricSourceStages Section15StructuralEngine.Section5GeometricSourceNullImages
open Definition322323GeometricDynamicsIntegral Definition317GeometricGateNormalForm
open scoped NNReal
noncomputable section

/-- Original full piece supports construct one whole history and actual
C-reader before all queries, histories and pairs. At every actual physical
precollision, its residual implies the actual gate and the literal
geometric gate is equivalent to that actual gate, including zero and the
closed terminal. No selected whole support or local witness is assumed. -/
theorem ae_geometricPieceSupport_gate_compatibility
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (full : ∀ piece, (sequence.pieces piece).1.data.IsFull)
    (globalDeleted : AllODeletedCMolecule (equation588CandidateMoleculeData sequence))
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount ∂volume,
      let inputs := fun piece particle => stage (Section15StructuralSequence.ofRegular sequence) deleted labels pieceLabels hd positive tau
        (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
        (labels (equation588PieceLineToCandidateRaw sequence piece ((pieceLabels piece).symm particle)))
      (∀ piece : PositiveCumulantLayerIndex ell.1,
        inputs piece ∈ geometricReductionSupport (deleted piece) (pieceLabels piece) hd positive tau) →
      ∃ (gamma : RawTrajectory d (equation588CandidateMoleculeData sequence).incidence.lineCount)
        (whole : AssociatedTopologicalReduction (equation588CandidateMoleculeData sequence) epsilon gamma tau.1)
        (targetGamma : RawTrajectory d globalDeleted.target.incidence.lineCount)
        (actual : AssociatedTopologicalReduction globalDeleted.target epsilon targetGamma tau.1),
        gamma 0 = initial ∧ whole.lineParticleEquiv = labels ∧
        composition (Section15StructuralSequence.ofRegular sequence) deleted labels pieceLabels hd positive tau initial =
          gamma (associatedTransportTime (equation588CandidateMoleculeData sequence) tau.1) ∧
        targetGamma 0 = globalDeleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d initial ∧
        AdmissibleTrajectory epsilon targetGamma ∧
        actual.lineParticleEquiv = globalDeleted.deletion.transportNormalizedLineLabeling labels ∧
        actual.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain globalDeleted.target.layers tau ∧
        (∀ time ≤ associatedTransportTime (equation588CandidateMoleculeData sequence) tau.1, ∀ particle,
          targetGamma time (finCongr globalDeleted.deletion.lineCount_eq particle) = gamma time particle) ∧
        ∀ query : ℝ≥0, query ≤ associatedTransportTime (equation588CandidateMoleculeData sequence) tau.1 →
          ∀ pair : DistinctParticlePair globalDeleted.target.incidence.lineCount,
            ParticlePairPrecollisionalAt epsilon targetGamma query pair →
            let targetLabels := globalDeleted.deletion.transportNormalizedLineLabeling labels
            let actualGate := MoleculePrescribedGate globalDeleted.target targetLabels (actual.completedBefore query) pair
            (InitialPastResidual targetLabels actual query pair → actualGate) ∧
            ∀ history : AdmissibleHistory d globalDeleted.target.incidence.lineCount epsilon query,
              history.1 = restrictTrajectory targetGamma query →
              (definition317GeometricGoverning tau.1 targetLabels query history pair = true ↔ actualGate) := by
  let targetLabels := globalDeleted.deletion.transportNormalizedLineLabeling labels
  have preserving : MeasurePreserving (globalDeleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d)
      volume volume := volume_measurePreserving_piCongrLeft
        (fun _ : Fin globalDeleted.target.incidence.lineCount => PhasePoint d)
        (finCongr globalDeleted.deletion.lineCount_eq)
  have normalForm := ae_actualReduction_geometric_gate_iff globalDeleted.wellFormed globalDeleted.isCMolecule
    targetLabels (lt_of_lt_of_le (by decide : 0 < 2) hd) positive tau
  filter_upwards [Section5OriginalPieceResidualCollision.ae_geometricPieceSupport_residual_collision
    sequence full globalDeleted deleted labels pieceLabels hd positive tau,
    preserving.quasiMeasurePreserving.ae normalForm] with initial assembly normal
  dsimp only
  intro supported
  obtain ⟨gamma, whole, targetGamma, actual, initialized, named, endpoint, targetInitial,
    admissible, actualNamed, domain, same, collisions⟩ := assembly supported
  have horizons : associatedTransportTime (equation588CandidateMoleculeData sequence) tau.1 =
      associatedTransportTime globalDeleted.target tau.1 :=
    associatedTransportTime_eq_of_bounds globalDeleted.deletion.bounds_eq tau.1
  have sourceHorizon : associatedTransportTime (equation588CandidateMoleculeData sequence) tau.1 =
      (ell.1 : ℝ≥0) * tau.1 := by
    change ((ell.1 - 1 + 1 : ℕ) : ℝ≥0) * tau.1 = _
    rw [Nat.sub_add_cancel (Finset.mem_Icc.mp ell.2).1]
  refine ⟨gamma, whole, targetGamma, actual, initialized, named, endpoint, targetInitial,
    admissible, actualNamed, domain, same, ?_⟩
  intro query bounded pair precollisional
  have targetBound := bounded.trans horizons.le
  have residualGate : InitialPastResidual targetLabels actual query pair →
      MoleculePrescribedGate globalDeleted.target targetLabels (actual.completedBefore query) pair := by
    intro residual
    rcases lt_or_eq_of_le bounded with before | terminal
    · obtain ⟨originalPair, rfl⟩ :=
        (distinctLabelPairCongr (finCongr globalDeleted.deletion.lineCount_eq)).surjective pair
      have queryPositive := section5_initialPastResidual_query_pos targetLabels actual _ residual
      obtain ⟨piece, localQuery, localPositive, localBound, timeEq⟩ :=
        section5_exists_originalPiece_partialQuery ell.1 tau query queryPositive (bounded.trans sourceHorizon.le)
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
    · obtain ⟨completed, geometry, atom, ready, _onPair, _initial, _past⟩ := residual
      have exhausted := Definition317GeometricPrefixBoundaryRigidity.completed_eq_univ_at_terminal
        admissible actual globalDeleted.isCMolecule domain (terminal.trans horizons) geometry
      exact False.elim (ready.2.1 (exhausted ▸ Finset.mem_univ atom))
  refine ⟨residualGate, ?_⟩
  intro history historyEq
  have read := normal targetGamma actual targetInitial actualNamed admissible
    query targetBound history historyEq pair
  exact read.trans ⟨fun accepted => accepted.elim id residualGate, Or.inl⟩

end
end Boltzmann.HardSphere.Section5OriginalPieceGateCompatibility
