module

public import Boltzmann.HardSphere.Section5OriginalPieceResidualPhysicalGate
public import Boltzmann.HardSphere.Section5WholeResidualLocalContact

/-!
# Whole residual contacts are actual collisions on original piece supports

The common original-initial conull set supplies real whole and piece
histories and regular original states before any query or pair is chosen.
Consume the constructed original Figure-11 local witness, in the same
physical labels and pair, with the EXISTING piece/whole collision iff.
Thus the former residual witness-transfer obligation is discharged on
actual original piece supports. This does not yet identify the selected
whole geometric support or prove the reverse support/glue direction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5OriginalPieceResidualCollision
open Classical Boltzmann.Molecule MeasureTheory
open Section15StructuralEngine.Section5GeometricSourceStages Section15StructuralEngine.Section5GeometricSourceNullImages
open Section15StructuralEngine.Section5GeometricSupportHistory Definition322323GeometricDynamicsIntegral
open Definition317GeometricGateNormalForm
open scoped NNReal
noncomputable section

/-- On one original initial conull set, actual original full piece supports
construct a whole reduction and actual C-reader whose every residual
physical contact is an actual collision of that SAME whole trajectory.
The actual reader, whole trajectory and piece inputs are fixed before all
pieces, positive partial queries and unordered physical pairs. -/
theorem ae_geometricPieceSupport_residual_collision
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
    (Section15StructuralSequence.ofRegular sequence) globalDeleted deleted labels pieceLabels hd positive tau,
    ae_actualSupports_original_history (Section15StructuralSequence.ofRegular sequence) deleted labels pieceLabels hd positive tau,
    Section15StructuralEngine.Section5GeometricSourceStagesAE.ae_geometric_collision_iff (Section15StructuralSequence.ofRegular sequence) deleted labels pieceLabels hd positive tau,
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
    (fun particle => stage (Section15StructuralSequence.ofRegular sequence) deleted labels pieceLabels hd positive tau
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
  have tested := section5OriginalPieceResidual_physicalGeometricNext sequence full piece
    globalDeleted.deletion (deleted piece).deletion labels (pieceLabels piece) presentations
    (whole.absoluteClockEdgePhase, whole.absoluteClockAtomTimes) regular domain distinct
    admissible actual actualDomain pieceGamma pieceAdmissible query queryPositive bounded reader
    (distinctParticlePair first second different) pair pairReader residual
  exact collisionIff.mpr tested

end
end Boltzmann.HardSphere.Section5OriginalPieceResidualCollision
