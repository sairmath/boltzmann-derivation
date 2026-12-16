module

public import Boltzmann.HardSphere.Section5OriginalPiecePairCharts
public import Boltzmann.HardSphere.Section5OriginalPieceHistoryRelabel
public import Boltzmann.HardSphere.Section5OriginalPieceResidualGeometricGate

/-!
# The original physical piece test from a whole residual

Consume the complete original Figure-11 comparison, exact physical pair
charts and the actual closed piece history. The residual now yields the
literal geometric prefix/next test on that SAME piece trajectory and pair
in its original arbitrary labels. No target comparison or local geometric
witness is assumed. The physical history reader is the existing supported
history interface, to be supplied by the AE assembly consumer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule
open MoleculeData.Section5LayerCutGoverning Definition317GeometricGateNormalForm
open scoped NNReal
noncomputable section

/-- On an actual original closed piece history, a whole residual constructs
the SAME physical piece's geometric witness. Original roots, empty lines,
pair, arbitrary labels, partial query and width are retained. -/
theorem section5OriginalPieceResidual_physicalGeometricNext
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (full : ∀ piece, (sequence.pieces piece).1.data.IsFull)
    (piece : PositiveCumulantLayerIndex ell.1)
    {target pieceTarget : MoleculeData} {d : ℕ}
    (wholeDeletion : AllODeletion (equation588CandidateMoleculeData sequence) target)
    (pieceDeletion : AllODeletion (sequence.pieces piece).1.data pieceTarget)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    (presentations : (equation588CandidateMoleculeData sequence).incidence.Definition73AtomBranchPresentationFamily)
    {tau : PositiveLayerWidth} {epsilon : ℝ}
    (state : Definition73AllEdgeRealAssociatedVariables d (equation588CandidateMoleculeData sequence).incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (stateDomain : state.2 ∈ definition73RealAssociatedTimeDomain
      (equation588CandidateMoleculeData sequence).layers tau)
    (distinct : Function.Injective state.2)
    {gamma : RawTrajectory d target.incidence.lineCount}
    (admissible : AdmissibleTrajectory epsilon gamma)
    (whole : AssociatedTopologicalReduction target epsilon gamma tau.1)
    (actualDomain : whole.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain target.layers tau)
    (pieceGamma : RawTrajectory d (sequence.pieces piece).1.data.incidence.lineCount)
    (pieceAdmissible : AdmissibleTrajectory epsilon pieceGamma)
    (query : ℝ≥0) (queryPositive : 0 < query) (bounded : query ≤ tau.1)
    (reader : ∀ time ≤ query, ∀ line : (sequence.pieces piece).1.data.incidence.Line,
      gamma (time + ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1)
        (wholeDeletion.transportNormalizedLineLabeling labels
          (wholeDeletion.lineEquiv (equation588PieceLineToCandidateRaw sequence piece line))) =
      pieceGamma time (pieceLabels line))
    (piecePair : DistinctParticlePair (sequence.pieces piece).1.data.incidence.lineCount)
    (wholePair : DistinctParticlePair (equation588CandidateMoleculeData sequence).incidence.lineCount)
    (pairReader : wholePair.1 = Sym2.map
      (fun particle => labels (equation588PieceLineToCandidateRaw sequence piece (pieceLabels.symm particle)))
      piecePair.1)
    (residual : InitialPastResidual (wholeDeletion.transportNormalizedLineLabeling labels) whole
      (query + ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1)
      (distinctLabelPairCongr (finCongr wholeDeletion.lineCount_eq) wholePair)) :
    ∃ completed,
      Definition317GeometricPrefix (epsilon := epsilon) tau.1
        (pieceDeletion.transportNormalizedLineLabeling pieceLabels)
        (finiteLabelHistoryEquiv (finCongr pieceDeletion.lineCount_eq) query
          (restrictTrajectory pieceGamma query)) completed ∧
      MoleculePrescribedGate pieceTarget (pieceDeletion.transportNormalizedLineLabeling pieceLabels)
        completed (distinctLabelPairCongr (finCongr pieceDeletion.lineCount_eq) piecePair) := by
  let start := ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1
  let nativePair := distinctLabelPairCongr
    (section5OriginalPieceNativeParticles sequence piece wholeDeletion pieceLabels) piecePair
  have pairEq : particlePair target wholeDeletion.target_wellFormed
      (AtomLayer.cast wholeDeletion.bounds_eq (equation588CandidatePieceLayer piece))
      (MoleculeDataIso.canonicalNormalizedLineLabeling _) (wholeDeletion.transportNormalizedLineLabeling labels)
      nativePair = distinctLabelPairCongr (finCongr wholeDeletion.lineCount_eq) wholePair := by
    apply Subtype.ext
    change _ = Sym2.map (finCongr wholeDeletion.lineCount_eq) wholePair.1
    rw [pairReader, Sym2.map_map]
    exact section5OriginalPieceNativePair_ambient sequence piece wholeDeletion pieceLabels labels piecePair
  have finish : tau.1 + start = (piece.1 : ℝ≥0) * tau.1 := by
    calc
      tau.1 + start = ((piece.1 - 1 + 1 : ℕ) : ℝ≥0) * tau.1 := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
      _ = (piece.1 : ℝ≥0) * tau.1 := by rw [Nat.sub_add_cancel (Finset.mem_Icc.mp piece.2).1]
  have upper : query + start ≤ (piece.1 : ℝ≥0) * tau.1 := by
    rw [← finish]
    exact add_le_add bounded le_rfl
  have sourceHorizon : associatedTransportTime (equation588CandidateMoleculeData sequence) tau.1 =
      (ell.1 : ℝ≥0) * tau.1 := by
    change ((ell.1 - 1 + 1 : ℕ) : ℝ≥0) * tau.1 = _
    rw [Nat.sub_add_cancel (Finset.mem_Icc.mp ell.2).1]
  have totalBound : query + start ≤ associatedTransportTime target tau.1 := by
    rw [← associatedTransportTime_eq_of_bounds wholeDeletion.bounds_eq, sourceHorizon]
    apply upper.trans
    gcongr
    exact_mod_cast (Finset.mem_Icc.mp piece.2).2
  have nativeResidual : InitialPastResidual (wholeDeletion.transportNormalizedLineLabeling labels) whole
      (query + start) (particlePair target wholeDeletion.target_wellFormed
        (AtomLayer.cast wholeDeletion.bounds_eq (equation588CandidatePieceLayer piece))
        (MoleculeDataIso.canonicalNormalizedLineLabeling _) (wholeDeletion.transportNormalizedLineLabeling labels)
        nativePair) := by
    rw [pairEq]
    exact residual
  obtain ⟨iso, lines, _links, tested⟩ := section5OriginalPieceResidual_geometricNext sequence full piece
    wholeDeletion pieceDeletion presentations state regular stateDomain distinct
    (wholeDeletion.transportNormalizedLineLabeling labels) admissible whole actualDomain
    (query + start) totalBound (lt_add_of_pos_left start queryPositive) upper nativePair nativeResidual
  dsimp only at tested
  change ∃ completed, Definition317GeometricPrefix (epsilon := epsilon) tau.1
    (MoleculeDataIso.canonicalNormalizedLineLabeling pieceTarget) _ completed ∧
    MoleculePrescribedGate pieceTarget (MoleculeDataIso.canonicalNormalizedLineLabeling pieceTarget)
      completed (distinctLabelPairCongr iso.lineFinEquiv nativePair) at tested
  have duration : query + start - start = query := add_tsub_cancel_right query start
  change query + ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1 -
    ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1 = query at duration
  rw [duration] at tested
  have physical := section5OriginalPiece_geometricNext_arbitraryLabels sequence piece wholeDeletion pieceDeletion
    (wholeDeletion.transportNormalizedLineLabeling labels) pieceLabels gamma pieceGamma start query reader
    tau.1 pieceAdmissible (distinctLabelPairCongr iso.lineFinEquiv nativePair) tested
  rw [section5OriginalPieceNativePair_target sequence piece wholeDeletion pieceLabels
    pieceDeletion iso lines piecePair] at physical
  exact physical

end
end Boltzmann.HardSphere
