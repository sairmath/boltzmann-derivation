module

public import Boltzmann.HardSphere.Section5ShiftedPieceCollision
public import Boltzmann.HardSphere.Section5GeometricSupportedAssembly

/-!
# Genuine source-piece geometric gates on the constructed whole history

Original genuine piece supports construct one actual original whole
reduction, with its initial state, labels and composition endpoint. On
that SAME constructed whole history, each closed-window source-piece physical
pair collides iff the actual local geometric history test accepts its
precollisional contact. The particle embedding and absolute layer shift
are precisely the original source maps. No whole geometric gate or whole
selected-support membership is inferred from this local collision law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5GeometricPieceWholeCollision
open Classical Boltzmann.Molecule MeasureTheory
open Section5GeometricSourceStages Section5GeometricSourceStagesAE
open Section5GeometricSourceNullImages Section5GeometricSupportedAssembly
open Definition322323GeometricDynamicsIntegral
open scoped NNReal
noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

private theorem event_local_bounds
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : PositiveLayerWidth}
    {gamma : RawTrajectory d data.incidence.lineCount}
    (r : AssociatedTopologicalReduction data epsilon gamma tau.1)
    (domain : r.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (atom : data.incidence.Atom) :
    (((data.layers.atomLayer atom).1 - data.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau.1 <
        r.events.eventTime atom ∧
      r.events.eventTime atom <
        (((data.layers.atomLayer atom).1 - data.layers.bounds.ellLo + 1 : ℕ) : ℝ≥0) * tau.1 := by
  have bounds := (definition73AllEdgeClockOrigin_symm_time_mem_localWindows data tau
    (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes) domain atom).1
  change (((data.layers.atomLayer atom).1 - data.layers.bounds.ellLo : ℕ) : ℝ) * (tau.1 : ℝ) <
      (r.events.eventTime atom : ℝ) + r.realClockOrigin - r.realClockOrigin ∧
    (r.events.eventTime atom : ℝ) + r.realClockOrigin - r.realClockOrigin <
      (((data.layers.atomLayer atom).1 - data.layers.bounds.ellLo + 1 : ℕ) : ℝ) * (tau.1 : ℝ) at bounds
  simp only [add_sub_cancel_right] at bounds
  exact_mod_cast bounds

private theorem no_collision_at_grid
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : PositiveLayerWidth}
    {gamma : RawTrajectory d data.incidence.lineCount}
    (r : AssociatedTopologicalReduction data epsilon gamma tau.1)
    (domain : r.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (grid : ℕ) (bounded : (grid : ℝ≥0) * tau.1 ≤ associatedTransportTime data tau.1) :
    ¬ CollisionAt epsilon gamma ((grid : ℝ≥0) * tau.1) := by
  intro collision
  let event : CollisionOccurrenceOn epsilon gamma (associatedTransportTime data tau.1) :=
    ⟨(grid : ℝ≥0) * tau.1, ⟨⟨zero_le, bounded⟩, collision⟩⟩
  let atom := r.events.collisionEquiv.symm event
  have atGrid : r.events.eventTime atom.1 = (grid : ℝ≥0) * tau.1 := by
    rw [r.events.collision_time]
    exact congrArg (fun event : CollisionOccurrenceOn epsilon gamma
      (associatedTransportTime data tau.1) => event.time)
      (r.events.collisionEquiv.apply_symm_apply event)
  have bounds := event_local_bounds r domain atom.1
  rw [atGrid] at bounds
  have lower : (data.layers.atomLayer atom.1).1 - data.layers.bounds.ellLo < grid := by
    exact_mod_cast lt_of_mul_lt_mul_right bounds.1 zero_le
  have upper : grid < (data.layers.atomLayer atom.1).1 - data.layers.bounds.ellLo + 1 := by
    exact_mod_cast lt_of_mul_lt_mul_right bounds.2 zero_le
  omega

/-- Genuine piece supports construct ONE actual whole history and its
composition endpoint. At every closed local query, the whole
collision at the SAME embedded original physical pair is exactly the
piece's own precollision-and-geometric-prefix gate. The whole reduction
is produced, not supplied as a support or governing-law premise. -/
theorem ae_geometricPieceSupport_whole_collision_iff
    (sequence : Section15StructuralSequence parameters ell H)
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount ∂volume,
      let inputs := fun piece particle => stage sequence deleted labels pieceLabels hd positive tau
        (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
        (labels (equation588PieceLineToCandidateRaw sequence piece ((pieceLabels piece).symm particle)))
      let trajectories := fun piece =>
        geometricAllOTrajectory (deleted piece) (pieceLabels piece) hd positive tau (inputs piece)
      (∀ piece : PositiveCumulantLayerIndex ell.1,
        inputs piece ∈ geometricReductionSupport (deleted piece) (pieceLabels piece) hd positive tau) →
      ∃ (gamma : RawTrajectory d (equation588CandidateMoleculeData sequence).incidence.lineCount)
        (actual : AssociatedTopologicalReduction (equation588CandidateMoleculeData sequence) epsilon gamma tau.1),
        gamma 0 = initial ∧ actual.lineParticleEquiv = labels ∧
        composition sequence deleted labels pieceLabels hd positive tau initial =
          gamma (associatedTransportTime (equation588CandidateMoleculeData sequence) tau.1) ∧
        ∀ (piece : PositiveCumulantLayerIndex ell.1) (query : ℝ≥0), query ≤ tau.1 →
          ∀ (first second : Fin (sequence.pieces piece).1.data.incidence.lineCount) (different : first ≠ second),
            let embedding := pieceEmbedding sequence piece labels (pieceLabels piece)
            let pair := distinctParticlePair first second different
            ParticlePairCollisionAt epsilon gamma (query + ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1)
              (distinctParticlePair (embedding first) (embedding second)
                (fun equal => different (embedding.injective equal))) ↔
              ParticlePairPrecollisionalAt epsilon (trajectories piece) query pair ∧
                ∃ completed,
                  Definition317GeometricPrefix (epsilon := epsilon) tau.1
                    ((deleted piece).deletion.transportNormalizedLineLabeling (pieceLabels piece))
                    (finiteLabelHistoryEquiv (finCongr (deleted piece).deletion.lineCount_eq) query
                      (restrictTrajectory (trajectories piece) query)) completed ∧
                  MoleculePrescribedGate (deleted piece).target
                    ((deleted piece).deletion.transportNormalizedLineLabeling (pieceLabels piece)) completed
                    (distinctLabelPairCongr (finCongr (deleted piece).deletion.lineCount_eq) pair) := by
  let wf := equation588CandidateMoleculeData_wellFormed sequence
  let presentations := fun piece => (sequence.pieces piece).1.wellFormed.definition73AtomBranchPresentationFamily
  filter_upwards [ae_geometricPieceSupport_original_history sequence deleted labels pieceLabels hd positive tau,
    ae_geometric_collision_iff sequence deleted labels pieceLabels hd positive tau,
    ae_actualReduction_genericity sequence deleted labels pieceLabels presentations hd positive tau,
    wf.parentAcyclic.definition73AtomLinearization.ae_definition73PhysicalInitial_actualReduction_regularContact_domain_injective
      wf.linePathWellFormed wf.definition73AtomBranchPresentationFamily
      (lt_of_lt_of_le (by decide : 0 < 2) hd) positive tau]
    with initial assembled laws pieceGeneric wholeGeneric
  dsimp only
  intro supported
  obtain ⟨gamma, actual, initialized, named, endpoint, history⟩ := assembled supported
  have wholeDomain := (wholeGeneric gamma actual initialized).2.1
  choose reductions pieceNamed using supported
  refine ⟨gamma, actual, initialized, named, endpoint, ?_⟩
  intro piece query bounded first second different
  let input := fun particle => stage sequence deleted labels pieceLabels hd positive tau
    (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
    (labels (equation588PieceLineToCandidateRaw sequence piece ((pieceLabels piece).symm particle)))
  let localGamma := geometricAllOTrajectory (deleted piece) (pieceLabels piece) hd positive tau input
  let embedding := pieceEmbedding sequence piece labels (pieceLabels piece)
  let start := ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1
  have same : ∀ time ≤ tau.1, ∀ particle,
      localGamma time particle = gamma (time + start) (embedding particle) := by
    intro time bounded particle
    simpa only [localGamma, input, embedding, pieceEmbedding, start, Function.Embedding.coeFn_mk, Equiv.apply_symm_apply] using
      history piece time bounded ((pieceLabels piece).symm particle)
  have wholeHorizon : associatedTransportTime (equation588CandidateMoleculeData sequence) tau.1 =
      (ell.1 : ℝ≥0) * tau.1 := by
    change ((ell.1 - 1 + 1 : ℕ) : ℝ≥0) * tau.1 = _
    rw [Nat.sub_add_cancel (Finset.mem_Icc.mp ell.2).1]
  have finish : tau.1 + start = (piece.1 : ℝ≥0) * tau.1 := by
    calc
      tau.1 + start = ((piece.1 - 1 + 1 : ℕ) : ℝ≥0) * tau.1 := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
      _ = (piece.1 : ℝ≥0) * tau.1 := by rw [Nat.sub_add_cancel (Finset.mem_Icc.mp piece.2).1]
  have timeIn : query + start ∈
      associatedReductionTimeWindow (equation588CandidateMoleculeData sequence) tau.1 := by
    refine ⟨zero_le, ?_⟩
    rw [wholeHorizon]
    calc
      query + start ≤ tau.1 + start := by gcongr
      _ = (piece.1 : ℝ≥0) * tau.1 := finish
      _ ≤ (ell.1 : ℝ≥0) * tau.1 := by
        gcongr
        exact_mod_cast (Finset.mem_Icc.mp piece.2).2
  have pieceDomain := (pieceGeneric piece _ (reductions piece)
    (geometricAllOTrajectory_zero (deleted piece) (pieceLabels piece) hd positive tau input)).2.1
  have pieceHorizon : associatedTransportTime (sequence.pieces piece).1.data tau.1 = tau.1 := by
    simp only [associatedTransportTime, associatedLayerCount,
      (sequence.piece_singleLayer piece).1, (sequence.piece_singleLayer piece).2,
      Nat.sub_self, zero_add, Nat.cast_one, one_mul]
  have transfer : ParticlePairCollisionAt epsilon gamma (query + start)
      (distinctParticlePair (embedding first) (embedding second)
        (fun equal => different (embedding.injective equal))) ↔
      ParticlePairCollisionAt epsilon localGamma query (distinctParticlePair first second different) := by
    by_cases atZero : query = 0
    · subst query
      have wholeNone := no_collision_at_grid actual wholeDomain (piece.1 - 1)
        (by simpa only [zero_add] using timeIn.2)
      have pieceNone := no_collision_at_grid (reductions piece) pieceDomain 0
        (by simp only [Nat.cast_zero, zero_mul]; exact zero_le)
      apply iff_of_false
      · rintro ⟨i, j, normal, _pairEq, collision⟩
        exact wholeNone ⟨i, j, normal, by simpa only [zero_add] using collision⟩
      · rintro ⟨i, j, normal, _pairEq, collision⟩
        apply pieceNone
        exact ⟨i, j, normal, by simpa only [Nat.cast_zero, zero_mul] using collision⟩
    · rcases lt_or_eq_of_le bounded with before | atEnd
      · exact (Section5ShiftedPieceCollision.particlePairCollision_iff actual.trajectoryAdmissible
          embedding start tau.1 same query (pos_iff_ne_zero.mpr atZero) before timeIn first second different).symm
      · subst query
        have wholeNone := no_collision_at_grid actual wholeDomain piece.1
          (by simpa only [finish] using timeIn.2)
        have pieceNone := no_collision_at_grid (reductions piece) pieceDomain 1
          (by simp only [Nat.cast_one, one_mul, pieceHorizon, le_refl])
        apply iff_of_false
        · rintro ⟨i, j, normal, _pairEq, collision⟩
          exact wholeNone ⟨i, j, normal, by simpa only [finish] using collision⟩
        · rintro ⟨i, j, normal, _pairEq, collision⟩
          apply pieceNone
          exact ⟨i, j, normal, by simpa only [Nat.cast_one, one_mul] using collision⟩
  exact transfer.trans ((laws piece).2.2 query (distinctParticlePair first second different))

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5GeometricPieceWholeCollision
