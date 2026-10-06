module

public import Boltzmann.Estimates.Section6ActualTruncationPreviousCorrelationSource
public import Boltzmann.HardSphere.Section5InitialGainFullSourceHistoryCoordinates
public import Boltzmann.HardSphere.Section5StructuralSpliceNonrootMeasure
public import Boltzmann.HardSphere.Section5GeometricSupportAssembly
public import Boltzmann.HardSphere.Section5GeometricSupportHistory
public import Boltzmann.Molecule.AssociatedIntegralRootNonrootFubini

/-!
# Actual preceding PAPER histories at the same current endpoint

A positive corrected PAPER value supplies a genuine supported predecessor
of the existing complete geometric source-piece product. Its original
mixed piece reductions assemble by the existing physical support theorems.
The original-initial exceptional set is sent forward by the real ordered
stage, before passing to the SAME current configuration times full history
law. No initial-good, matching, source-law or quantitative hypothesis is
supplied by the consumer.

The whole physical endpoint is the original T2 shear of the history output.
Its literal H root reader is exactly the retained current configuration:
T2 has zero duration on those roots. Nonroots retain the exact T2 reader.
The complementary current phases are retained when adjoining the lower
endpoint; no rooted output is identified with an initial configuration.
This is the first endpoint input for the positive-layer P6.3 splice, not
the full splice or a small-rate estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6ActualPreviousHistoryEndpoint
open Classical MeasureTheory MeasureTheory.Measure Boltzmann.Molecule Boltzmann.Statistical
open Boltzmann.HardSphere Boltzmann.HardSphere.Section4ActualAE
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5ActualMeasurableLayerApproximation
open Section5InitialGainFullSourcePaperSum Section5InitialGainRecursiveSource
open Section5InitialGainFullSourcePaperHistory Section5InitialGainFullSourceHistoryCoordinates
open Section5InitialGainPaperHistoryGeometricReadback Section5InitialGainGeometricHistoryProduct
open Section5FullSourcePaperHistory (normalizedSections)
open Section15StructuralEngine Section5SpliceMeasure
open Section5GeometricSourceStages Section5GeometricPieceOperators
open Section5GeometricOperatorProduct Section5GeometricSourceNullImages
open Section5GeometricSupportAssembly Section5GeometricSupportHistory
open Section5GeometricSupportedStages Section5SourcePieceStages
open Section5SourcePieceUnsignedQIntegral Definition322323GeometricDynamicsIntegral
open Section6ActualTruncationPreviousCorrelationSource
open scoped NNReal ENNReal BigOperators
noncomputable section

variable {parameters : Proposition325Parameters}
  {i : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

private def pieceTrajectory
    (source : Section15StructuralSequence parameters i H)
    (deleted : ∀ piece, AllODeletedCMolecule (source.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData source).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (source.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (initial : Configuration d (equation588CandidateMoleculeData source).incidence.lineCount)
    (piece : PositiveCumulantLayerIndex i.1) :
    RawTrajectory d (source.pieces piece).1.data.incidence.lineCount :=
  geometricAllOTrajectory (deleted piece) (pieceLabels piece) hd positive tau
    (fun particle => stage source deleted labels pieceLabels hd positive tau
      (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
      (labels (equation588PieceLineToCandidateRaw source piece ((pieceLabels piece).symm particle))))

-- Merely abbreviates the original existential witness, with no supplied
-- matching or geometric oracle. The public theorem spells out its readers.
private def OriginalEndpoint
    (source : Section15StructuralSequence parameters i H)
    (deleted : ∀ piece, AllODeletedCMolecule (source.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData source).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (source.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (output : Configuration d (equation588CandidateMoleculeData source).incidence.lineCount) : Prop :=
  ∃ initial : Configuration d (equation588CandidateMoleculeData source).incidence.lineCount,
    stage source deleted labels pieceLabels hd positive tau i.1 le_rfl initial = output ∧
    ∃ reductions : ∀ piece, AssociatedTopologicalReduction (source.pieces piece).1.data epsilon
        (pieceTrajectory source deleted labels pieceLabels hd positive tau initial piece) tau.1,
      (∀ piece, (reductions piece).lineParticleEquiv = pieceLabels piece) ∧
      ∃ (gamma : RawTrajectory d (equation588CandidateMoleculeData source).incidence.lineCount)
        (actual : AssociatedTopologicalReduction (equation588CandidateMoleculeData source)
          epsilon gamma tau.1),
        gamma 0 = initial ∧ actual.lineParticleEquiv = labels ∧
        gamma (associatedTransportTime (equation588CandidateMoleculeData source) tau.1) =
          equation593FinalShear labels (tau.1 : ℝ) output ∧
        (∀ (count : ℕ) (bounded : count ≤ i.1),
          stage source deleted labels pieceLabels hd positive tau count bounded initial =
            equation594SourcePieceAllOStage source deleted labels
              (fun piece => (deleted piece).deletion.transportNormalizedLineLabeling (pieceLabels piece))
              hd positive tau count bounded initial) ∧
        ∀ piece (query : ℝ≥0), query ≤ tau.1 → ∀ line : (source.pieces piece).1.data.incidence.Line,
          pieceTrajectory source deleted labels pieceLabels hd positive tau initial piece
              query ((pieceLabels piece) line) =
            gamma (query + ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1)
              (labels (equation588PieceLineToCandidateRaw source piece line))

/-- One original output conull set excludes every bad source predecessor.
For EACH supplied supported raw-fiber input, keep that SAME input, every
original mixed reduction, and the exact T1/pieces/T2 endpoint/history.
There is no density, nonzero-kernel, chosen-predecessor or matching premise. -/
theorem ae_originalSupportedFiber_endpoint
    (source : Section15StructuralSequence parameters i H)
    (deleted : ∀ piece, AllODeletedCMolecule (source.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData source).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (source.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ output : Configuration d (equation588CandidateMoleculeData source).incidence.lineCount ∂volume,
      ∀ initial : Configuration d (equation588CandidateMoleculeData source).incidence.lineCount,
        stage source deleted labels pieceLabels hd positive tau i.1 le_rfl initial = output →
        (∀ piece, stage source deleted labels pieceLabels hd positive tau
          (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial ∈
            pieceSupport source piece (deleted piece) labels (pieceLabels piece) hd positive tau) →
        ∃ reductions : ∀ piece, AssociatedTopologicalReduction (source.pieces piece).1.data epsilon
            (pieceTrajectory source deleted labels pieceLabels hd positive tau initial piece) tau.1,
          (∀ piece, (reductions piece).lineParticleEquiv = pieceLabels piece) ∧
          ∃ (gamma : RawTrajectory d (equation588CandidateMoleculeData source).incidence.lineCount)
            (actual : AssociatedTopologicalReduction (equation588CandidateMoleculeData source)
              epsilon gamma tau.1),
            gamma 0 = initial ∧ actual.lineParticleEquiv = labels ∧
            gamma (associatedTransportTime (equation588CandidateMoleculeData source) tau.1) =
              equation593FinalShear labels (tau.1 : ℝ) output ∧
            (∀ (count : ℕ) (bounded : count ≤ i.1),
              stage source deleted labels pieceLabels hd positive tau count bounded initial =
                equation594SourcePieceAllOStage source deleted labels
                  (fun piece => (deleted piece).deletion.transportNormalizedLineLabeling (pieceLabels piece))
                  hd positive tau count bounded initial) ∧
            ∀ piece (query : ℝ≥0), query ≤ tau.1 → ∀ line : (source.pieces piece).1.data.incidence.Line,
              pieceTrajectory source deleted labels pieceLabels hd positive tau initial piece
                  query ((pieceLabels piece) line) =
                gamma (query + ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1)
                  (labels (equation588PieceLineToCandidateRaw source piece line)) := by
  let Good := fun initial : Configuration d (equation588CandidateMoleculeData source).incidence.lineCount =>
    ∀ reductions : ∀ piece, AssociatedTopologicalReduction (source.pieces piece).1.data epsilon
        (pieceTrajectory source deleted labels pieceLabels hd positive tau initial piece) tau.1,
      (∀ piece, (reductions piece).lineParticleEquiv = pieceLabels piece) →
      ∃ (gamma : RawTrajectory d (equation588CandidateMoleculeData source).incidence.lineCount)
        (actual : AssociatedTopologicalReduction (equation588CandidateMoleculeData source)
          epsilon gamma tau.1),
        gamma 0 = initial ∧ actual.lineParticleEquiv = labels ∧
        composition source deleted labels pieceLabels hd positive tau initial =
          gamma (associatedTransportTime (equation588CandidateMoleculeData source) tau.1) ∧
        (∀ (count : ℕ) (bounded : count ≤ i.1),
          stage source deleted labels pieceLabels hd positive tau count bounded initial =
            equation594SourcePieceAllOStage source deleted labels
              (fun piece => (deleted piece).deletion.transportNormalizedLineLabeling (pieceLabels piece))
              hd positive tau count bounded initial) ∧
        ∀ piece (query : ℝ≥0), query ≤ tau.1 → ∀ line : (source.pieces piece).1.data.incidence.Line,
          pieceTrajectory source deleted labels pieceLabels hd positive tau initial piece
              query ((pieceLabels piece) line) =
            gamma (query + ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1)
              (labels (equation588PieceLineToCandidateRaw source piece line))
  have goodAE : ∀ᵐ initial ∂volume, Good initial := by
    filter_upwards [ae_geometricStages_originalReduction source deleted labels pieceLabels hd positive tau,
      ae_actualSupports_original_endpoint source deleted labels pieceLabels hd positive tau,
      ae_actualSupports_replayComparison source deleted labels pieceLabels hd positive tau,
      ae_actualSupports_original_history source deleted labels pieceLabels hd positive tau]
      with initial assemble endpoint replay histories
    intro reductions named
    obtain ⟨gamma, actual, initialized, actualNamed, _clocks⟩ := assemble reductions named
    exact ⟨gamma, actual, initialized, actualNamed,
      endpoint gamma actual initialized actualNamed reductions named,
      (replay reductions named).1,
      histories gamma actual initialized actualNamed reductions named⟩
  let bad := {initial : Configuration d (equation588CandidateMoleculeData source).incidence.lineCount |
    ¬ Good initial}
  have badNull : volume bad = 0 := ae_iff.mp goodAE
  have imageNull := volume_stage_image_of_null source deleted labels pieceLabels hd positive tau
    i.1 le_rfl bad badNull
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp imageNull] with output outside
  intro initial fiber supportedPieces
  have good : Good initial := by
    by_contra failure
    exact outside ⟨initial, failure, fiber⟩
  have originalPieces : ∀ piece, ∃ reduction : AssociatedTopologicalReduction (source.pieces piece).1.data epsilon
      (pieceTrajectory source deleted labels pieceLabels hd positive tau initial piece) tau.1,
      reduction.lineParticleEquiv = pieceLabels piece := by
    intro piece
    exact supportedPieces piece
  choose reductions named using originalPieces
  obtain ⟨gamma, actual, initialized, actualNamed, endpoint, stages, histories⟩ := good reductions named
  refine ⟨reductions, named, gamma, actual,
    initialized, actualNamed, ?_, stages, histories⟩
  change equation593FinalShear labels (tau.1 : ℝ)
    (stage source deleted labels pieceLabels hd positive tau i.1 le_rfl initial) = _ at endpoint
  rw [fiber] at endpoint
  exact endpoint.symm


/-- Original input AE facts hold for every actual output predecessor,
after the true stage forward-null-image transport. -/
private theorem ae_operatorProduct_originalEndpoint
    (source : Section15StructuralSequence parameters i H)
    (deleted : ∀ piece, AllODeletedCMolecule (source.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData source).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (source.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (density : Configuration d (equation588CandidateMoleculeData source).incidence.lineCount → ℝ) :
    ∀ᵐ output ∂volume,
      operatorProduct source deleted labels pieceLabels hd positive tau density output ≠ 0 →
        OriginalEndpoint source deleted labels pieceLabels hd positive tau output := by
  filter_upwards [ae_originalSupportedFiber_endpoint source deleted labels pieceLabels hd positive tau]
    with output every
  intro nonzero
  let Fiber := {initial : Configuration d (equation588CandidateMoleculeData source).incidence.lineCount //
    stage source deleted labels pieceLabels hd positive tau i.1 le_rfl initial = output}
  let supported := {initial : Configuration d (equation588CandidateMoleculeData source).incidence.lineCount |
    ∀ piece, stage source deleted labels pieceLabels hd positive tau
      (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial ∈
        pieceSupport source piece (deleted piece) labels (pieceLabels piece) hd positive tau}
  have witness : ∃ predecessor : Fiber, predecessor.1 ∈ supported := by
    by_contra absent
    have eachZero (predecessor : Fiber) :
        supported.indicator
          (fun initial => density (equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ) initial))
          predecessor.1 = 0 := by
      apply Set.indicator_of_notMem
      intro member
      exact absent ⟨predecessor, member⟩
    have sumZero : (∑' predecessor : Fiber, supported.indicator
        (fun initial => density (equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ) initial))
        predecessor.1) = 0 := by
      simp only [eachZero, tsum_zero]
    have expansion := operatorProduct_eq_rawFiber source deleted labels pieceLabels hd positive tau density output
    exact nonzero (expansion.trans sumZero)
  obtain ⟨predecessor, supportedPieces⟩ := witness
  exact ⟨predecessor.1, predecessor.2, every predecessor.1 predecessor.2 supportedPieces⟩

private theorem retained_positive {q : ℕ} (H : RetainedSets q) :
    ∀ label ∈ H.1, 1 ≤ label :=
  fun _ member => (Finset.mem_Icc.mp (H.2 member)).1

private theorem equalCarrier_preserving {first second : Finset ℕ}
    (same : first = second) (d : ℕ) :
    MeasurePreserving
      (fun phases : LabelConfiguration d second => fun label : {label : ℕ // label ∈ first} =>
        phases ⟨label.1, Eq.mp (congrArg (fun carrier : Finset ℕ => label.1 ∈ carrier) same) label.2⟩)
      volume volume := by
  subst second
  exact MeasurePreserving.id _

/-- The original current-times-PAPER-history conull set retains EACH
supported raw-fiber predecessor and its SAME physical endpoint/history.
The retained H phases and untouched current complement are read internally. -/
theorem section6_ae_actualPreviousHistory_everySupportedFiber_originalEndpoint
    {d q : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (convention : InitialLinkBoundaryConvention)
    (i : PositiveCumulantLayerIndex parameters.L) (H : RetainedSets q)
    (source : FullSource parameters i H.1) :
    let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
    let regular := Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1
    let structural := Section15StructuralSequence.ofRegular regular
    let whole := equation588CandidateMoleculeData structural
    let deleted := section5FullSourcePieceDeletion structural source.2
    let labels : NormalizedLineLabeling whole.incidence := Identity.equivFin
    let pieceLabels := fun piece =>
      (Identity.equivFin : NormalizedLineLabeling (regular.pieces piece).1.data.incidence)
    ∀ᵐ input : Configuration d q × History source.1 d i.1 le_rfl ∂volume,
      ∀ (output initial : Configuration d whole.incidence.lineCount),
        fullSourceHistoryCoordinates source.1 source.2 (retained_positive H) hd
            parameters.epsilon_positive parameters.tau fA (fun _ => convention) output =
          (Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration regular
            (retainedRootConfiguration H input.1), input.2) →
        stage structural deleted labels pieceLabels hd parameters.epsilon_positive parameters.tau
          i.1 le_rfl initial = output →
        (∀ piece, stage structural deleted labels pieceLabels hd parameters.epsilon_positive parameters.tau
          (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial ∈
            pieceSupport structural piece (deleted piece) labels (pieceLabels piece) hd
              parameters.epsilon_positive parameters.tau) →
        ∃ reductions : ∀ piece, AssociatedTopologicalReduction (regular.pieces piece).1.data
            parameters.epsilon
            (pieceTrajectory structural deleted labels pieceLabels hd parameters.epsilon_positive
              parameters.tau initial piece) parameters.tau.1,
          (∀ piece, (reductions piece).lineParticleEquiv = pieceLabels piece) ∧
          ∃ (gamma : RawTrajectory d whole.incidence.lineCount)
            (actual : AssociatedTopologicalReduction whole parameters.epsilon gamma parameters.tau.1),
            gamma 0 = initial ∧ actual.lineParticleEquiv = labels ∧
            gamma (associatedTransportTime whole parameters.tau.1) =
              equation593FinalShear labels (parameters.tau.1 : ℝ) output ∧
            (∀ (count : ℕ) (bounded : count ≤ i.1),
              stage structural deleted labels pieceLabels hd parameters.epsilon_positive parameters.tau
                  count bounded initial =
                equation594SourcePieceAllOStage structural deleted labels
                  (fun piece => (deleted piece).deletion.transportNormalizedLineLabeling (pieceLabels piece))
                  hd parameters.epsilon_positive parameters.tau count bounded initial) ∧
            (∀ piece (query : ℝ≥0), query ≤ parameters.tau.1 →
              ∀ line : (regular.pieces piece).1.data.incidence.Line,
                pieceTrajectory structural deleted labels pieceLabels hd parameters.epsilon_positive
                    parameters.tau initial piece query ((pieceLabels piece) line) =
                  gamma (query + ((piece.1 - 1 : ℕ) : ℝ≥0) * parameters.tau.1)
                    (labels (equation588PieceLineToCandidateRaw structural piece line))) ∧
            (∀ label : {label : ℕ // label ∈ H.1},
              (fullSourceLiteralRootChart (d := d) source.1).symm
                  (fun root : RootLine whole.layers =>
                    gamma (associatedTransportTime whole parameters.tau.1) (labels root.1)) label =
                retainedRootConfiguration H input.1 label) ∧
            (fun label : Definition46ParticleLabel q =>
              if member : label.1 ∈ H.1 then
                (fullSourceLiteralRootChart (d := d) source.1).symm
                  (fun root : RootLine whole.layers =>
                    gamma (associatedTransportTime whole parameters.tau.1) (labels root.1)) ⟨label.1, member⟩
              else (paperConfigurationMeasurableEquiv d q).symm input.1 label) =
                (paperConfigurationMeasurableEquiv d q).symm input.1 := by
  dsimp only
  let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
  let regular := Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1
  let structural := Section15StructuralSequence.ofRegular regular
  let whole := equation588CandidateMoleculeData structural
  let deleted := section5FullSourcePieceDeletion structural source.2
  let labels : NormalizedLineLabeling whole.incidence := Identity.equivFin
  let pieceLabels := fun piece =>
    (Identity.equivFin : NormalizedLineLabeling (regular.pieces piece).1.data.incidence)
  let boundary := fun _ : (forest (normalizedSections parameters) source.1).Edge => convention
  let historyChart := fullSourcePiecesToHistory source.1 source.2 (retained_positive H) hd
    parameters.epsilon_positive parameters.tau fA boundary
  obtain ⟨coordinates, owners, coordinatesPreserving, _factor, _shear⟩ :=
    structuralSplice_nonrootVolume_epsilon_and_finalShear structural d
      parameters.epsilon parameters.epsilon_positive
  let nonrootChart := historyChart.symm.trans coordinates
  have nonrootPreserving : MeasurePreserving nonrootChart volume volume :=
    coordinatesPreserving.comp
      ((measurePreserving_fullSourcePiecesToHistory source.1 source.2 (retained_positive H) hd
        parameters.epsilon_positive parameters.tau fA boundary).symm historyChart)
  let rootChart := fullSourceLiteralRootChart (d := d) source.1
  let split := moleculeConfigurationSplitMeasurableEquiv d whole labels
  let outputChart := (rootChart.prodCongr nonrootChart).trans split.symm
  have outputPreserving : MeasurePreserving outputChart volume volume :=
    ((measurePreserving_moleculeConfigurationSplitMeasurableEquiv d whole labels).symm split).comp
      ((measurePreserving_fullSourceLiteralRootChart (d := d) source.1).prod nonrootPreserving)
  let roots : Configuration d q × History source.1 d i.1 le_rfl →
      LabelConfiguration d H.1 × History source.1 d i.1 le_rfl :=
    Prod.map (retainedRootConfiguration H) id
  have rootsPreserving : QuasiMeasurePreserving roots volume volume :=
    MeasureTheory.QuasiMeasurePreserving.prodMap (retainedRoot_quasiMeasurePreserving H)
      (MeasurePreserving.id (volume : Measure (History source.1 d i.1 le_rfl))).quasiMeasurePreserving
  have lowerAE := ae_originalSupportedFiber_endpoint structural deleted labels pieceLabels hd
    parameters.epsilon_positive parameters.tau
  have endpointAE := rootsPreserving.ae (outputPreserving.quasiMeasurePreserving.ae lowerAE)
  filter_upwards [endpointAE] with input endpoint
  intro output initial read fiber supportedPieces
  have sameOutput : output = outputChart (roots input) := by
    obtain ⟨point, rfl⟩ := outputChart.surjective output
    have coordinatesRead := fullSourceHistoryCoordinates_read source.1 source.2 (retained_positive H) hd
      parameters.epsilon_positive parameters.tau fA boundary coordinates owners point.1 (historyChart.symm point.2)
    have assembly : outputChart point =
        assembleMoleculeConfiguration labels (rootChart point.1, coordinates (historyChart.symm point.2)) :=
      moleculeConfigurationSplitMeasurableEquiv_symm_apply d whole labels _
    rw [assembly] at read
    rw [historyChart.apply_symm_apply] at coordinatesRead
    have equality := coordinatesRead.symm.trans read
    have sameRoot : point.1 = retainedRootConfiguration H input.1 := by
      funext label
      have terminalEq := congrArg Prod.fst equality
      have labelMember : label.1 ∈ regular.roots (equation587TerminalRootIndex i) := by
        rw [regular.terminalRoot_eq]
        exact label.2
      exact congrFun terminalEq ⟨label.1, labelMember⟩
    have sameHistory : point.2 = input.2 := congrArg Prod.snd equality
    have pointEq : point = roots input := Prod.ext sameRoot sameHistory
    rw [pointEq]
  rw [← sameOutput] at endpoint
  obtain ⟨reductions, named, gamma, actual, initialized, actualNamed,
    physicalEndpoint, stages, histories⟩ := endpoint initial fiber supportedPieces
  let root := retainedRootConfiguration H input.1
  let native := historyChart.symm input.2
  have assembly : output = assembleMoleculeConfiguration labels (rootChart root, coordinates native) := by
    exact sameOutput.trans (moleculeConfigurationSplitMeasurableEquiv_symm_apply d whole labels _)
  have nativeRoots : (fun line : RootLine whole.layers =>
      gamma (associatedTransportTime whole parameters.tau.1) (labels line.1)) = rootChart root := by
    funext line
    rw [physicalEndpoint]
    change equation593FinalShear labels (parameters.tau.1 : ℝ) output (labels line.1) = _
    rw [assembly, equation593FinalShear_assemble, assembleMoleculeConfiguration_root_apply]
  have literalRoots : (fullSourceLiteralRootChart (d := d) source.1).symm
      (fun line : RootLine whole.layers =>
        gamma (associatedTransportTime whole parameters.tau.1) (labels line.1)) = root := by
    rw [nativeRoots]
    exact rootChart.symm_apply_apply root
  refine ⟨reductions, named, gamma, actual,
    initialized, actualNamed, physicalEndpoint, stages, histories,
    (fun label => congrFun literalRoots label), ?_⟩
  funext label
  by_cases member : label.1 ∈ H.1
  · rw [dite_eq_left member, literalRoots]
    rfl
  · rw [dite_eq_right member]


/-- The actual fA supplied by the constructed layer specification yields
an original supported lower history at the SAME current retained roots.
All complete pieces, local closed queries and labels follow the joint AE
set. The exact physical endpoint includes T2 on nonroots. The final joined
configuration keeps every complementary birth phase literally unchanged.
There is no target rate, source-law, phase-matching or initial-good premise. -/
theorem section6_ae_actualPreviousHistory_originalEndpoint
    {d q : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (convention : InitialLinkBoundaryConvention)
    (i : PositiveCumulantLayerIndex parameters.L) (H : RetainedSets q)
    (source : FullSource parameters i H.1) :
    let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
    let regular := Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1
    let structural := Section15StructuralSequence.ofRegular regular
    let whole := equation588CandidateMoleculeData structural
    let deleted := section5FullSourcePieceDeletion structural source.2
    let labels : NormalizedLineLabeling whole.incidence := Identity.equivFin
    let pieceLabels := fun piece =>
      (Identity.equivFin : NormalizedLineLabeling (regular.pieces piece).1.data.incidence)
    ∀ᵐ input : Configuration d q × History source.1 d i.1 le_rfl ∂volume,
      0 < paperHistoryKernel source.1 source.2 (retained_positive H) hd
          parameters.epsilon_positive parameters.tau fA (fun _ => convention) i.1 le_rfl
          (Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration regular
            (retainedRootConfiguration H input.1), input.2) →
      ∃ (output initial : Configuration d whole.incidence.lineCount),
        fullSourceHistoryCoordinates source.1 source.2 (retained_positive H) hd
            parameters.epsilon_positive parameters.tau fA (fun _ => convention) output =
          (Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration regular
            (retainedRootConfiguration H input.1), input.2) ∧
        stage structural deleted labels pieceLabels hd parameters.epsilon_positive parameters.tau
          i.1 le_rfl initial = output ∧
        ∃ reductions : ∀ piece, AssociatedTopologicalReduction (regular.pieces piece).1.data
            parameters.epsilon
            (pieceTrajectory structural deleted labels pieceLabels hd parameters.epsilon_positive
              parameters.tau initial piece) parameters.tau.1,
          (∀ piece, (reductions piece).lineParticleEquiv = pieceLabels piece) ∧
          ∃ (gamma : RawTrajectory d whole.incidence.lineCount)
            (actual : AssociatedTopologicalReduction whole parameters.epsilon gamma parameters.tau.1),
            gamma 0 = initial ∧ actual.lineParticleEquiv = labels ∧
            gamma (associatedTransportTime whole parameters.tau.1) =
              equation593FinalShear labels (parameters.tau.1 : ℝ) output ∧
            (∀ (count : ℕ) (bounded : count ≤ i.1),
              stage structural deleted labels pieceLabels hd parameters.epsilon_positive parameters.tau
                  count bounded initial =
                equation594SourcePieceAllOStage structural deleted labels
                  (fun piece => (deleted piece).deletion.transportNormalizedLineLabeling (pieceLabels piece))
                  hd parameters.epsilon_positive parameters.tau count bounded initial) ∧
            (∀ piece (query : ℝ≥0), query ≤ parameters.tau.1 →
              ∀ line : (regular.pieces piece).1.data.incidence.Line,
                pieceTrajectory structural deleted labels pieceLabels hd parameters.epsilon_positive
                    parameters.tau initial piece query ((pieceLabels piece) line) =
                  gamma (query + ((piece.1 - 1 : ℕ) : ℝ≥0) * parameters.tau.1)
                    (labels (equation588PieceLineToCandidateRaw structural piece line))) ∧
            (∀ label : {label : ℕ // label ∈ H.1},
              (fullSourceLiteralRootChart (d := d) source.1).symm
                  (fun root : RootLine whole.layers =>
                    gamma (associatedTransportTime whole parameters.tau.1) (labels root.1)) label =
                retainedRootConfiguration H input.1 label) ∧
            (fun label : Definition46ParticleLabel q =>
              if member : label.1 ∈ H.1 then
                (fullSourceLiteralRootChart (d := d) source.1).symm
                  (fun root : RootLine whole.layers =>
                    gamma (associatedTransportTime whole parameters.tau.1) (labels root.1)) ⟨label.1, member⟩
              else (paperConfigurationMeasurableEquiv d q).symm input.1 label) =
                (paperConfigurationMeasurableEquiv d q).symm input.1 := by
  dsimp only
  let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
  let regular := Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1
  let structural := Section15StructuralSequence.ofRegular regular
  let whole := equation588CandidateMoleculeData structural
  let deleted := section5FullSourcePieceDeletion structural source.2
  let labels : NormalizedLineLabeling whole.incidence := Identity.equivFin
  let pieceLabels := fun piece =>
    (Identity.equivFin : NormalizedLineLabeling (regular.pieces piece).1.data.incidence)
  let boundary := fun _ : (forest (normalizedSections parameters) source.1).Edge => convention
  let historyChart := fullSourcePiecesToHistory source.1 source.2 (retained_positive H) hd
    parameters.epsilon_positive parameters.tau fA boundary
  obtain ⟨coordinates, owners, coordinatesPreserving, _factor, _shear⟩ :=
    structuralSplice_nonrootVolume_epsilon_and_finalShear structural d
      parameters.epsilon parameters.epsilon_positive
  let nonrootChart := historyChart.symm.trans coordinates
  have nonrootPreserving : MeasurePreserving nonrootChart volume volume :=
    coordinatesPreserving.comp
      ((measurePreserving_fullSourcePiecesToHistory source.1 source.2 (retained_positive H) hd
        parameters.epsilon_positive parameters.tau fA boundary).symm historyChart)
  let rootChart := fullSourceLiteralRootChart (d := d) source.1
  let split := moleculeConfigurationSplitMeasurableEquiv d whole labels
  let outputChart := (rootChart.prodCongr nonrootChart).trans split.symm
  have outputPreserving : MeasurePreserving outputChart volume volume :=
    ((measurePreserving_moleculeConfigurationSplitMeasurableEquiv d whole labels).symm split).comp
      ((measurePreserving_fullSourceLiteralRootChart (d := d) source.1).prod nonrootPreserving)
  let roots : Configuration d q × History source.1 d i.1 le_rfl →
      LabelConfiguration d H.1 × History source.1 d i.1 le_rfl :=
    Prod.map (retainedRootConfiguration H) id
  have rootsPreserving : QuasiMeasurePreserving roots volume volume :=
    MeasureTheory.QuasiMeasurePreserving.prodMap (retainedRoot_quasiMeasurePreserving H)
      (MeasurePreserving.id (volume : Measure (History source.1 d i.1 le_rfl))).quasiMeasurePreserving
  let terminal := Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration regular (d := d)
  have terminalPreserving : MeasurePreserving terminal volume volume :=
    equalCarrier_preserving regular.terminalRoot_eq d
  let density : Configuration d whole.incidence.lineCount → ℝ := fun initial =>
    (decoratedCandidate (normalizedSections parameters) source.1).gain.factor d parameters.epsilon *
      sourcePieceUnsignedBirthInput structural labels parameters.tau parameters.epsilon fA
        (initialGainSourceBoundary source.1 boundary) initial
  have lowerAE := ae_operatorProduct_originalEndpoint structural deleted labels pieceLabels hd
    parameters.epsilon_positive parameters.tau density
  have endpointAE := rootsPreserving.ae (outputPreserving.quasiMeasurePreserving.ae lowerAE)
  have comparisonAE := rootsPreserving.ae
    ((terminalPreserving.prod
      (MeasurePreserving.id (volume : Measure (History source.1 d i.1 le_rfl)))).quasiMeasurePreserving.ae
        (ae_paperHistoryKernel_geometric_comparison source.1 source.2 (retained_positive H) hd
          parameters.epsilon_positive parameters.tau fA boundary i.1 le_rfl))
  filter_upwards [endpointAE, comparisonAE] with input endpoint comparison
  intro paperPositive
  let root := retainedRootConfiguration H input.1
  let native := historyChart.symm input.2
  let output := assembleMoleculeConfiguration labels (rootChart root, coordinates native)
  have chartRead : outputChart (roots input) = output := by
    change split.symm (rootChart root, coordinates (historyChart.symm input.2)) = output
    exact moleculeConfigurationSplitMeasurableEquiv_symm_apply d whole labels _
  have readback := fullSourceHistoryCoordinates_read source.1 source.2 (retained_positive H) hd
    parameters.epsilon_positive parameters.tau fA boundary coordinates owners root native
  have sameHistory : historyChart native = input.2 := historyChart.apply_symm_apply input.2
  rw [sameHistory] at readback
  change fullSourceHistoryCoordinates source.1 source.2 (retained_positive H) hd
    parameters.epsilon_positive parameters.tau fA boundary output = (terminal root, input.2) at readback
  have geometricPositive : 0 < geometricHistoryKernel source.1 source.2 (retained_positive H) hd
      parameters.epsilon_positive parameters.tau fA boundary i.1 le_rfl
      (terminal root, input.2) := lt_of_lt_of_le paperPositive comparison.2
  have productRead :
      geometricHistoryKernel source.1 source.2 (retained_positive H) hd
        parameters.epsilon_positive parameters.tau fA boundary i.1 le_rfl
        (fullSourceHistoryCoordinates source.1 source.2 (retained_positive H) hd
          parameters.epsilon_positive parameters.tau fA boundary output) =
      (∏ piece : PositiveCumulantLayerIndex i.1,
        associatedIntegralEpsilonFactor d (regular.pieces piece).1.data parameters.epsilon) *
        operatorProduct structural deleted labels pieceLabels hd parameters.epsilon_positive
          parameters.tau density output :=
    fullSource_geometricHistory_eq_operatorProduct source.1 source.2
      (retained_positive H) hd parameters.epsilon_positive parameters.tau fA boundary output
  rw [readback] at productRead
  have nonzero : operatorProduct structural deleted labels pieceLabels hd
      parameters.epsilon_positive parameters.tau density output ≠ 0 := by
    intro zero
    rw [zero, mul_zero] at productRead
    exact (ne_of_gt geometricPositive) productRead
  rw [chartRead] at endpoint
  obtain ⟨initial, fiber, reductions, named, gamma, actual, initialized, actualNamed,
    physicalEndpoint, stages, histories⟩ := endpoint nonzero
  have nativeRoots : (fun line : RootLine whole.layers =>
      gamma (associatedTransportTime whole parameters.tau.1) (labels line.1)) = rootChart root := by
    funext line
    rw [physicalEndpoint]
    change equation593FinalShear labels (parameters.tau.1 : ℝ)
      (assembleMoleculeConfiguration labels (rootChart root, coordinates native)) (labels line.1) = _
    rw [equation593FinalShear_assemble, assembleMoleculeConfiguration_root_apply]
  have literalRoots : (fullSourceLiteralRootChart (d := d) source.1).symm
      (fun line : RootLine whole.layers =>
        gamma (associatedTransportTime whole parameters.tau.1) (labels line.1)) = root := by
    rw [nativeRoots]
    exact rootChart.symm_apply_apply root
  refine ⟨output, initial, readback, fiber, reductions, named, gamma, actual,
    initialized, actualNamed, physicalEndpoint, stages, histories,
    (fun label => congrFun literalRoots label), ?_⟩
  funext label
  by_cases member : label.1 ∈ H.1
  · rw [dite_eq_left member, literalRoots]
    rfl
  · rw [dite_eq_right member]

end
end Boltzmann.Estimates.Section6ActualPreviousHistoryEndpoint
