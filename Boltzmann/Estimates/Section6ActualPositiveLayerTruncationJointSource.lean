module

public import Boltzmann.Estimates.Section6ActualPositiveLayerTruncationStageIntegral
public import Boltzmann.Estimates.Section6ActualPositiveLayerTruncationIntegralSource
public import Boltzmann.Estimates.Section6ActualPositiveLayerTruncationJointBirthChart
public import Boltzmann.Estimates.Section6ActualPositiveLayerTruncationJointOutputChart
public import Boltzmann.HardSphere.Section5FullSourceDeletion
public import Boltzmann.HardSphere.Section5SourcePieceUnsignedQIntegral
public import Boltzmann.HardSphere.Section5StructuralSpliceInitialForestWeight
public import Boltzmann.Estimates.Section6ActualPreviousHistoryEndpoint
public import Boltzmann.HardSphere.Section5SourcePieceReverseSupport
public import Boltzmann.HardSphere.Section5SourcePieceAllONullImages
public import Boltzmann.HardSphere.Section5AllOReplayReduction
public import Boltzmann.HardSphere.AssociatedReductionIsoAssembly

/-!
# The actual joint truncation source and its same PLUS mass

The genuine appended physical event is null measurable. Its original
corrected Q weight is measurable with exactly the same isolated gain.
The actual causal prefix raw-fiber mass law therefore integrates this
whole coupled physical weight to the existing full approved-PLUS source.
The private mass reader is the final integral step of the original joint
source injection. It retains the associated epsilon factor, all physical
birth phases and the corrected gain exactly once.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.Estimates.Section6ActualPositiveLayerTruncationJointSource
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5ActualMeasurableLayerApproximation Section5InitialGainFullSourcePaperSum
open Section5FullSourcePaperHistory (normalizedSections)
open Section15StructuralEngine Section5SourcePieceStages
open Section6ActualPositiveLayerTruncationSplice Section6ActualPositiveLayerTruncationQualification
open Section6ActualPositiveLayerTruncationIntegralSource Section6ActualPositiveLayerTruncationStageIntegral
open Section6ActualTruncationPreviousCorrelationSource
open Section6ActualPositiveLayerTruncationJointBirthChart
open Section5InitialGainRecursiveSource
open Section5SourcePieceOperators Section5SpliceDensity Section5SpliceWeight
open Section5SourcePieceUnsignedQIntegral
open Section5FullSourcePaperHistory (normalizedSections)
open Section5SourcePieceNullImages Section5ReverseSupport Section5SpliceState
open Section5GeometricSourceStages Section5GeometricPieceOperators Section5GeometricOperatorProduct
open Section5InitialGainFullSourceHistoryCoordinates Section5InitialGainGeometricHistoryProduct
open Section5InitialGainPaperHistoryGeometricReadback
open Section5InitialGainFullSourcePaperHistory Section5SpliceMeasure
open Section6ActualPositiveLayerTruncationJointOutputChart Section6ActualPreviousHistoryEndpoint
open scoped NNReal ENNReal BigOperators
noncomputable section

instance jointBornFintype {ell s : ℕ}
    (M : Definition57OneLayerMolecule ell)
    (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
    (H : RetainedSets M.molecule.data.incidence.lineCount) :
    Fintype (actualJointBirthTopBorn M roots H) := by
  classical
  dsimp only [actualJointBirthTopBorn]
  infer_instance

instance jointBornMeasureSpace {d ell s : ℕ}
    (M : Definition57OneLayerMolecule ell)
    (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
    (H : RetainedSets M.molecule.data.incidence.lineCount) :
    MeasureSpace (actualJointBirthTopBorn M roots H → PhasePoint d) :=
  MeasureSpace.pi

private theorem physicalWeight_measurable
    {d : ℕ} (hd : 2 ≤ d) {data : MoleculeData} (wf : data.WellFormed)
    (lower : 1 ≤ data.layers.bounds.ellLo) {epsilon : ℝ} (positive : 0 < epsilon)
    (gain : InitialGainSet data) (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (links : AdmissibleInitialLinkFactor (d := d) wf labels epsilon) :
    let physical := definition73PhysicalLabeledReductionTimeSet data epsilon tau labels
      (definition73RealAssociatedTimeDomain data.layers tau)
    NullMeasurableSet physical volume ∧
      AEMeasurable (physical.indicator (fun initial => ENNReal.ofReal
        |gain.associatedInputQ lower labels tau fA links initial|)) volume := by
  have physical := wf.nullMeasurableSet_definition73PhysicalLabeledReductionTimeSet
    hd lower labels wf.definition73AtomBranchPresentationFamily tau positive
    (definition73RealAssociatedTimeDomain data.layers tau) (fun _ inside => inside)
    wf.parentAcyclic.definition73AtomLinearization
    (measurableSet_definition73RealAssociatedTimeDomain data.layers tau)
  have input : Measurable (fun initial => ENNReal.ofReal
      |gain.associatedInputQ lower labels tau fA links initial|) := by
    exact (measurable_const.mul (measurable_associatedInputQ lower labels tau fA links)).abs.ennreal_ofReal
  exact ⟨physical, input.aemeasurable.indicator₀ physical⟩

/-- All literal predecessors of the actual lower prefix carry the SAME
whole physical corrected Q mass to its full approved-PLUS functional.
All genuine piece deletion choices retain their original lines. -/
private theorem actualPositiveLayerTruncation_prefixPhysicalMass_eq_fullPLUS
    {d s : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (i : PositiveCumulantLayerIndex parameters.L) (nextBound : i.1 + 1 ≤ parameters.L)
    (M : Definition57OneLayerMolecule (i.1 + 1))
    (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
    (topFull : M.molecule.data.IsFull)
    (topClause : MoleculeData.Definition320TruncationTopClause
      (parameters.fParameters (nextIndex i nextBound)) M.molecule.data M.molecule.wellFormed)
    (H : RetainedSets M.molecule.data.incidence.lineCount)
    (source : FullSource parameters i H.1) :
    let regular := Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1
    let top := (remark513NormalizedOneLayerMolecule M s roots).molecule
    let previous : H.1 ⊆ top.labels.labelSet := by
      rw [remark513CanonicalOneLayerNormalizedLabelSet M s roots]
      change H.1 ⊆ Finset.Icc 1 M.molecule.data.incidence.particleLineNumber
      rw [M.molecule.data.incidence.particleLineNumber_eq_lineCount]
      exact H.2
    let S := appendSequence regular nextBound top M.isSingleLayerAt previous
    let decorated := actualPositiveLayerTruncationDecorated nextBound M roots H source
    let whole := decorated.molecule
    let qualification := actualPositiveLayerTruncation_exactRepresentative
      nextBound two M roots topFull topClause H source
    let full : whole.data.IsFull := qualification.2.2.1
    let lower : whole.data.layers.bounds.ellLo = 1 := qualification.1.1
    let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
    let labels : NormalizedLineLabeling whole.data.incidence := Identity.equivFin
    ∀ (deleted : ∀ piece, AllODeletedCMolecule (S.pieces piece).1.data)
      (pieceLabels : ∀ piece, NormalizedLineLabeling (deleted piece).target.incidence)
      (boundary : whole.data.incidence.Link → InitialLinkBoundaryConvention),
      let links := AdmissibleInitialLinkFactor.ofBoundary whole.wellFormed labels parameters.epsilon boundary
      let physical := definition73PhysicalLabeledReductionTimeSet (d := d) whole.data parameters.epsilon
        parameters.tau labels (definition73RealAssociatedTimeDomain whole.data.layers parameters.tau)
      let weight := physical.indicator (fun initial => ENNReal.ofReal
        |decorated.gain.associatedInputQ lower.symm.le labels parameters.tau fA links initial|)
      let update := equation594SourcePieceAllOStage S deleted labels pieceLabels hd
        parameters.epsilon_positive parameters.tau i.1 (by change i.1 ≤ i.1 + 1; omega)
      AEMeasurable (fun output => ∑' initial : {initial // update initial = output}, weight initial.1) volume ∧
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d whole.data.incidence parameters.epsilon) *
            (∫⁻ output, ∑' initial : {initial // update initial = output}, weight initial.1) =
          ENNReal.ofReal (decorated.gain.factor d parameters.epsilon) *
            whole.wellFormed.parentAcyclic.definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
              full whole.wellFormed.linePathWellFormed whole.wellFormed.definition73AtomBranchPresentationFamily
              parameters.epsilon (fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
                (definition73FullProofPlusMagnitudeInput full lower.symm.le labels parameters.tau fA links) input)) := by
  dsimp only
  let regular := Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1
  let top := (remark513NormalizedOneLayerMolecule M s roots).molecule
  have previous : H.1 ⊆ top.labels.labelSet := by
    rw [remark513CanonicalOneLayerNormalizedLabelSet M s roots]
    change H.1 ⊆ Finset.Icc 1 M.molecule.data.incidence.particleLineNumber
    rw [M.molecule.data.incidence.particleLineNumber_eq_lineCount]
    exact H.2
  let S := appendSequence regular nextBound top M.isSingleLayerAt previous
  let decorated := actualPositiveLayerTruncationDecorated nextBound M roots H source
  let whole := decorated.molecule
  let qualification := actualPositiveLayerTruncation_exactRepresentative
    nextBound two M roots topFull topClause H source
  let lower : whole.data.layers.bounds.ellLo = 1 := qualification.1.1
  let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
  let labels : NormalizedLineLabeling whole.data.incidence := Identity.equivFin
  intro deleted pieceLabels boundary
  let links := AdmissibleInitialLinkFactor.ofBoundary (d := d) whole.wellFormed labels parameters.epsilon boundary
  let physical := definition73PhysicalLabeledReductionTimeSet (d := d) whole.data parameters.epsilon
    parameters.tau labels (definition73RealAssociatedTimeDomain whole.data.layers parameters.tau)
  let weight := physical.indicator (fun initial => ENNReal.ofReal
    |decorated.gain.associatedInputQ lower.symm.le labels parameters.tau fA links initial|)
  obtain ⟨physicalMeasurable, measurable⟩ := physicalWeight_measurable hd whole.wellFormed
    lower.symm.le parameters.epsilon_positive decorated.gain labels parameters.tau fA links
  obtain ⟨outputMeasurable, integral⟩ := equation594SourcePieceAllOStage_rawFiber_lintegral S deleted
    labels pieceLabels hd parameters.epsilon_positive parameters.tau i.1 (by change i.1 ≤ i.1 + 1; omega)
    weight measurable
  refine ⟨outputMeasurable, ?_⟩
  rw [integral]
  have restricted : (∫⁻ initial, weight initial) =
      ∫⁻ initial in physical, ENNReal.ofReal
        |decorated.gain.associatedInputQ lower.symm.le labels parameters.tau fA links initial| :=
    lintegral_indicator₀ physicalMeasurable _
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d whole.data.incidence parameters.epsilon) *
    (∫⁻ initial : Configuration d whole.data.incidence.lineCount, weight initial) = _
  rw [restricted]
  exact (actualPositiveLayerTruncation_fullPLUS_eq_physicalInput parameters hd two f0 finite
    i nextBound M roots topFull topClause H source boundary).symm

section CausalPrefix

-- This is just a reader of the existing selected replay, on native original
-- piece lines. The deletion is the same fixed choice used by section5FullSourcePieceDeletion.
private def nativePieceReplay {d : ℕ} (piece : LabeledMolecule)
    (full : piece.data.IsFull) (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (input : piece.data.incidence.Line → PhasePoint d)
    (line : piece.data.incidence.Line) : PhasePoint d :=
  let deleted := Classical.choice
    (allODeletedCMolecule_nonempty_of_isFull piece.data piece.wellFormed full)
  let labels := deleted.deletion.transportNormalizedLineLabeling Identity.equivFin
  (alexanderModifiedDynamicsRegularRealization hd positive
    (section5CausalReplayGoverning labels)).trajectory
    (fun particle => input (deleted.deletion.lineEquiv.symm (labels.symm particle)))
    tau.1 (labels (deleted.deletion.lineEquiv line))

private def nativeLineTransport {first second : LabeledMolecule} (same : first = second) :
    first.data.incidence.Line ≃ second.data.incidence.Line := by
  cases same
  exact Equiv.refl _

private theorem nativeLineTransport_apply {first second : LabeledMolecule}
    (same : first = second) (line : first.data.incidence.Line) :
    nativeLineTransport same line = same ▸ line := by
  cases same
  rfl

private theorem nativePieceReplay_transport {d : ℕ} {first second : LabeledMolecule}
    (same : first = second) (firstFull : first.data.IsFull) (secondFull : second.data.IsFull)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (firstInput : first.data.incidence.Line → PhasePoint d)
    (secondInput : second.data.incidence.Line → PhasePoint d)
    (read : ∀ line, secondInput (nativeLineTransport same line) = firstInput line)
    (line : first.data.incidence.Line) :
    nativePieceReplay second secondFull hd positive tau secondInput (nativeLineTransport same line) =
      nativePieceReplay first firstFull hd positive tau firstInput line := by
  cases same
  change ∀ line, secondInput line = firstInput line at read
  have sameInput : secondInput = firstInput := funext read
  rw [sameInput]
  rfl

private theorem sourcePieceUpdate_native
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {G : Finset ℕ}
    (sequence : Section15StructuralSequence parameters ell G)
    (full : ∀ piece, (sequence.pieces piece).1.data.IsFull)
    (piece : PositiveCumulantLayerIndex ell.1)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (phases : Configuration d (Section15StructuralEngine.equation588CandidateMoleculeData sequence).incidence.lineCount)
    (line : (sequence.pieces piece).1.data.incidence.Line) :
    sourcePieceAllOUpdate sequence piece (section5FullSourcePieceDeletion sequence full piece)
        Identity.equivFin
        ((section5FullSourcePieceDeletion sequence full piece).deletion.transportNormalizedLineLabeling
          Identity.equivFin) hd positive tau phases
        (Identity.equivFin (Section15StructuralEngine.equation588PieceLineToCandidateRaw sequence piece line)) =
      nativePieceReplay (sequence.pieces piece).1 (full piece) hd positive tau
        (fun native => phases (Identity.equivFin (Section15StructuralEngine.equation588PieceLineToCandidateRaw sequence piece native)))
        line := by
  have occurs := (Section15StructuralEngine.equation588PieceLineEquivCandidateLinesOccurringAt sequence piece line).2
  unfold sourcePieceAllOUpdate
  simp only [Equiv.symm_apply_apply]
  erw [dite_eq_left occurs]
  have original : (Section15StructuralEngine.equation588PieceLineEquivCandidateLinesOccurringAt sequence piece).symm
      ⟨Section15StructuralEngine.equation588PieceLineToCandidateRaw sequence piece line, occurs⟩ = line :=
    (Section15StructuralEngine.equation588PieceLineEquivCandidateLinesOccurringAt sequence piece).symm_apply_apply line
  rw [original]
  rfl

private theorem sourcePieceUpdate_outside
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {G : Finset ℕ}
    (sequence : Section15StructuralSequence parameters ell G)
    (full : ∀ piece, (sequence.pieces piece).1.data.IsFull)
    (piece : PositiveCumulantLayerIndex ell.1)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (phases : Configuration d (Section15StructuralEngine.equation588CandidateMoleculeData sequence).incidence.lineCount)
    (line : (Section15StructuralEngine.equation588CandidateMoleculeData sequence).incidence.Line)
    (outside : line ∉ (Section15StructuralEngine.equation588CandidateMoleculeData sequence).layers.linesOccurringAt
      (Section15StructuralEngine.equation588CandidatePieceLayer piece)) :
    sourcePieceAllOUpdate sequence piece (section5FullSourcePieceDeletion sequence full piece)
        Identity.equivFin
        ((section5FullSourcePieceDeletion sequence full piece).deletion.transportNormalizedLineLabeling
          Identity.equivFin) hd positive tau phases (Identity.equivFin line) =
      phases (Identity.equivFin line) := by
  unfold sourcePieceAllOUpdate
  simp only [Equiv.symm_apply_apply, dite_eq_right outside]

variable {parameters : Proposition325Parameters}
  {i : PositiveCumulantLayerIndex parameters.L} {s : ℕ}
  (nextBound : i.1 + 1 ≤ parameters.L)
  (M : Definition57OneLayerMolecule (i.1 + 1))
  (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
  (H : RetainedSets M.molecule.data.incidence.lineCount)
  (source : FullSource parameters i H.1)

private abbrev causalPrefixLowerSequence {parameters : Proposition325Parameters}
    {i : PositiveCumulantLayerIndex parameters.L} {G : Finset ℕ}
    (source : FullSource parameters i G) := actualJointBirthLowerSequence source
private abbrev causalPrefixWholeSequence := actualJointBirthSequence nextBound M roots H source
private abbrev causalPrefixLineChart := actualJointBirthLineEquiv nextBound M roots H source
private abbrev causalPrefixCoordinates {d : ℕ} := actualJointBirthCoordinateEquiv (d := d) nextBound M roots H source

private theorem causalPrefixLowerPiece_eq (piece : PositiveCumulantLayerIndex i.1) :
    ((causalPrefixWholeSequence nextBound M roots H source).pieces
      (actualJointBirthLowerPieceIndex nextBound piece)).1 =
      ((causalPrefixLowerSequence source).pieces piece).1 :=
  actualJointBirthLowerPiece_eq nextBound M roots H source piece

private theorem causalPrefixLowerLine_transport (piece : PositiveCumulantLayerIndex i.1)
    (line : ((causalPrefixLowerSequence source).pieces piece).1.data.incidence.Line) :
    nativeLineTransport (causalPrefixLowerPiece_eq nextBound M roots H source piece).symm line =
      actualJointBirthLowerPieceLine nextBound M roots H source piece line := by
  rw [actualJointBirthLowerPieceLine_eq]
  exact nativeLineTransport_apply (causalPrefixLowerPiece_eq nextBound M roots H source piece).symm line

private theorem causalPrefixWholeLower_occurs_iff (piece : PositiveCumulantLayerIndex i.1)
    (line : (Section15StructuralEngine.equation588CandidateMoleculeData (causalPrefixLowerSequence source)).incidence.Line) :
    causalPrefixLineChart nextBound M roots H source (.inl line) ∈
        (Section15StructuralEngine.equation588CandidateMoleculeData (causalPrefixWholeSequence nextBound M roots H source)).layers.linesOccurringAt
          (Section15StructuralEngine.equation588CandidatePieceLayer (actualJointBirthLowerPieceIndex nextBound piece)) ↔
      line ∈ (Section15StructuralEngine.equation588CandidateMoleculeData (causalPrefixLowerSequence source)).layers.linesOccurringAt
        (Section15StructuralEngine.equation588CandidatePieceLayer piece) := by
  constructor
  · intro occurs
    let wholeNative := (Section15StructuralEngine.equation588PieceLineEquivCandidateLinesOccurringAt
      (causalPrefixWholeSequence nextBound M roots H source) (actualJointBirthLowerPieceIndex nextBound piece)).symm
        ⟨causalPrefixLineChart nextBound M roots H source (.inl line), occurs⟩
    let native := (nativeLineTransport (causalPrefixLowerPiece_eq nextBound M roots H source piece).symm).symm wholeNative
    have nativeName : actualJointBirthLowerPieceLine nextBound M roots H source piece native = wholeNative := by
      rw [← causalPrefixLowerLine_transport]
      exact (nativeLineTransport (causalPrefixLowerPiece_eq nextBound M roots H source piece).symm).apply_symm_apply _
    have rawName := congrArg Subtype.val
      ((Section15StructuralEngine.equation588PieceLineEquivCandidateLinesOccurringAt (causalPrefixWholeSequence nextBound M roots H source)
        (actualJointBirthLowerPieceIndex nextBound piece)).apply_symm_apply
          ⟨causalPrefixLineChart nextBound M roots H source (.inl line), occurs⟩)
    change Section15StructuralEngine.equation588PieceLineToCandidateRaw
      (causalPrefixWholeSequence nextBound M roots H source)
      (actualJointBirthLowerPieceIndex nextBound piece) wholeNative =
        causalPrefixLineChart nextBound M roots H source (.inl line) at rawName
    have embedded := actualJointBirthLineEquiv_lower_piece nextBound M roots H source piece native
    rw [nativeName] at embedded
    have originalName : Section15StructuralEngine.equation588PieceLineToCandidateRaw (causalPrefixLowerSequence source) piece native = line :=
      Sum.inl.inj ((causalPrefixLineChart nextBound M roots H source).injective (embedded.trans rawName))
    rw [← originalName]
    exact (Section15StructuralEngine.equation588PieceLineEquivCandidateLinesOccurringAt (causalPrefixLowerSequence source) piece native).2
  · intro occurs
    let native := (Section15StructuralEngine.equation588PieceLineEquivCandidateLinesOccurringAt (causalPrefixLowerSequence source) piece).symm
      ⟨line, occurs⟩
    have rawName := congrArg Subtype.val
      ((Section15StructuralEngine.equation588PieceLineEquivCandidateLinesOccurringAt (causalPrefixLowerSequence source) piece).apply_symm_apply
        ⟨line, occurs⟩)
    change Section15StructuralEngine.equation588PieceLineToCandidateRaw
      (causalPrefixLowerSequence source) piece native = line at rawName
    erw [← rawName, actualJointBirthLineEquiv_lower_piece]
    exact (Section15StructuralEngine.equation588PieceLineEquivCandidateLinesOccurringAt
      (causalPrefixWholeSequence nextBound M roots H source) (actualJointBirthLowerPieceIndex nextBound piece)
      (actualJointBirthLowerPieceLine nextBound M roots H source piece native)).2

private theorem causalPrefixWholeTopBorn_outside (piece : PositiveCumulantLayerIndex i.1)
    (line : actualJointBirthTopBorn M roots H) :
    causalPrefixLineChart nextBound M roots H source (.inr line) ∉
      (Section15StructuralEngine.equation588CandidateMoleculeData (causalPrefixWholeSequence nextBound M roots H source)).layers.linesOccurringAt
        (Section15StructuralEngine.equation588CandidatePieceLayer (actualJointBirthLowerPieceIndex nextBound piece)) := by
  intro occurs
  let wholeNative := (Section15StructuralEngine.equation588PieceLineEquivCandidateLinesOccurringAt
    (causalPrefixWholeSequence nextBound M roots H source) (actualJointBirthLowerPieceIndex nextBound piece)).symm
      ⟨causalPrefixLineChart nextBound M roots H source (.inr line), occurs⟩
  let native := (nativeLineTransport (causalPrefixLowerPiece_eq nextBound M roots H source piece).symm).symm wholeNative
  have nativeName : actualJointBirthLowerPieceLine nextBound M roots H source piece native = wholeNative := by
    rw [← causalPrefixLowerLine_transport]
    exact (nativeLineTransport (causalPrefixLowerPiece_eq nextBound M roots H source piece).symm).apply_symm_apply _
  have rawName := congrArg Subtype.val
    ((Section15StructuralEngine.equation588PieceLineEquivCandidateLinesOccurringAt (causalPrefixWholeSequence nextBound M roots H source)
      (actualJointBirthLowerPieceIndex nextBound piece)).apply_symm_apply
        ⟨causalPrefixLineChart nextBound M roots H source (.inr line), occurs⟩)
  change Section15StructuralEngine.equation588PieceLineToCandidateRaw
    (causalPrefixWholeSequence nextBound M roots H source)
    (actualJointBirthLowerPieceIndex nextBound piece) wholeNative =
      causalPrefixLineChart nextBound M roots H source (.inr line) at rawName
  have embedded := actualJointBirthLineEquiv_lower_piece nextBound M roots H source piece native
  rw [nativeName] at embedded
  exact Sum.inl_ne_inr ((causalPrefixLineChart nextBound M roots H source).injective (embedded.trans rawName))

private abbrev causalPrefixLowerUpdate {parameters : Proposition325Parameters}
    {i : PositiveCumulantLayerIndex parameters.L} {G : Finset ℕ}
    (source : FullSource parameters i G) {d : ℕ} (hd : 2 ≤ d)
    (piece : PositiveCumulantLayerIndex i.1) :=
  let deleted := section5FullSourcePieceDeletion (causalPrefixLowerSequence source) source.2 piece
  sourcePieceAllOUpdate (causalPrefixLowerSequence source) piece deleted Identity.equivFin
    (deleted.deletion.transportNormalizedLineLabeling Identity.equivFin)
    hd parameters.epsilon_positive parameters.tau

private abbrev causalPrefixWholeUpdate
    (full : ∀ piece, ((causalPrefixWholeSequence nextBound M roots H source).pieces piece).1.data.IsFull)
    {d : ℕ} (hd : 2 ≤ d) (piece : PositiveCumulantLayerIndex i.1) :=
  let included := actualJointBirthLowerPieceIndex nextBound piece
  let deleted := section5FullSourcePieceDeletion (causalPrefixWholeSequence nextBound M roots H source) full included
  sourcePieceAllOUpdate (causalPrefixWholeSequence nextBound M roots H source) included deleted Identity.equivFin
    (deleted.deletion.transportNormalizedLineLabeling Identity.equivFin)
    hd parameters.epsilon_positive parameters.tau

private theorem actualJointUpdate_commutes
    (full : ∀ piece, ((causalPrefixWholeSequence nextBound M roots H source).pieces piece).1.data.IsFull)
    {d : ℕ} (hd : 2 ≤ d) (piece : PositiveCumulantLayerIndex i.1)
    (input : Configuration d (Section15StructuralEngine.equation588CandidateMoleculeData (causalPrefixLowerSequence source)).incidence.lineCount)
    (born : actualJointBirthTopBorn M roots H → PhasePoint d) :
    causalPrefixWholeUpdate nextBound M roots H source full hd piece
        (causalPrefixCoordinates nextBound M roots H source (input, born)) =
      causalPrefixCoordinates nextBound M roots H source
        (causalPrefixLowerUpdate source hd piece input, born) := by
  have old (line : (Section15StructuralEngine.equation588CandidateMoleculeData (causalPrefixLowerSequence source)).incidence.Line) :
      causalPrefixWholeUpdate nextBound M roots H source full hd piece
          (causalPrefixCoordinates nextBound M roots H source (input, born))
          (Identity.equivFin (causalPrefixLineChart nextBound M roots H source (.inl line))) =
        causalPrefixLowerUpdate source hd piece input (Identity.equivFin line) := by
    by_cases occurs : line ∈ (Section15StructuralEngine.equation588CandidateMoleculeData (causalPrefixLowerSequence source)).layers.linesOccurringAt
        (Section15StructuralEngine.equation588CandidatePieceLayer piece)
    · let native := (Section15StructuralEngine.equation588PieceLineEquivCandidateLinesOccurringAt (causalPrefixLowerSequence source) piece).symm
        ⟨line, occurs⟩
      have rawName := congrArg Subtype.val
        ((Section15StructuralEngine.equation588PieceLineEquivCandidateLinesOccurringAt (causalPrefixLowerSequence source) piece).apply_symm_apply
          ⟨line, occurs⟩)
      change Section15StructuralEngine.equation588PieceLineToCandidateRaw
        (causalPrefixLowerSequence source) piece native = line at rawName
      erw [← rawName, actualJointBirthLineEquiv_lower_piece]
      change sourcePieceAllOUpdate _ _ _ _ _ _ _ _ _ _ = sourcePieceAllOUpdate _ _ _ _ _ _ _ _ _ _
      rw [sourcePieceUpdate_native, sourcePieceUpdate_native]
      have nativeRead (oldLine : ((causalPrefixLowerSequence source).pieces piece).1.data.incidence.Line) :
          causalPrefixCoordinates nextBound M roots H source (input, born)
              (Identity.equivFin (Section15StructuralEngine.equation588PieceLineToCandidateRaw (causalPrefixWholeSequence nextBound M roots H source)
                (actualJointBirthLowerPieceIndex nextBound piece)
                (nativeLineTransport (causalPrefixLowerPiece_eq nextBound M roots H source piece).symm oldLine))) =
            input (Identity.equivFin (Section15StructuralEngine.equation588PieceLineToCandidateRaw (causalPrefixLowerSequence source) piece oldLine)) := by
        rw [causalPrefixLowerLine_transport, ← actualJointBirthLineEquiv_lower_piece]
        exact actualJointBirthCoordinateEquiv_lower nextBound M roots H source (input, born) _
      have transported := nativePieceReplay_transport
        (causalPrefixLowerPiece_eq nextBound M roots H source piece).symm (source.2 piece)
        (full (actualJointBirthLowerPieceIndex nextBound piece))
        hd parameters.epsilon_positive parameters.tau
        (fun oldLine => input (Identity.equivFin
          (Section15StructuralEngine.equation588PieceLineToCandidateRaw (causalPrefixLowerSequence source) piece oldLine)))
        (fun wholeLine => causalPrefixCoordinates nextBound M roots H source (input, born)
          (Identity.equivFin (Section15StructuralEngine.equation588PieceLineToCandidateRaw (causalPrefixWholeSequence nextBound M roots H source)
            (actualJointBirthLowerPieceIndex nextBound piece) wholeLine))) nativeRead native
      rw [causalPrefixLowerLine_transport] at transported
      exact transported
    · have wholeOutside : causalPrefixLineChart nextBound M roots H source (.inl line) ∉
          (Section15StructuralEngine.equation588CandidateMoleculeData (causalPrefixWholeSequence nextBound M roots H source)).layers.linesOccurringAt
            (Section15StructuralEngine.equation588CandidatePieceLayer (actualJointBirthLowerPieceIndex nextBound piece)) :=
        fun inside => occurs ((causalPrefixWholeLower_occurs_iff nextBound M roots H source piece line).mp inside)
      change sourcePieceAllOUpdate _ _ _ _ _ _ _ _ _ _ = sourcePieceAllOUpdate _ _ _ _ _ _ _ _ _ _
      rw [sourcePieceUpdate_outside _ full _ hd parameters.epsilon_positive parameters.tau _ _ wholeOutside,
        sourcePieceUpdate_outside _ source.2 _ hd parameters.epsilon_positive parameters.tau _ _ occurs]
      exact actualJointBirthCoordinateEquiv_lower nextBound M roots H source (input, born) line
  have fresh (line : actualJointBirthTopBorn M roots H) :
      causalPrefixWholeUpdate nextBound M roots H source full hd piece
          (causalPrefixCoordinates nextBound M roots H source (input, born))
          (Identity.equivFin (causalPrefixLineChart nextBound M roots H source (.inr line))) = born line := by
    change sourcePieceAllOUpdate _ _ _ _ _ _ _ _ _ _ = _
    rw [sourcePieceUpdate_outside _ full _ hd parameters.epsilon_positive parameters.tau _ _
      (causalPrefixWholeTopBorn_outside nextBound M roots H source piece line)]
    exact actualJointBirthCoordinateEquiv_terminal nextBound M roots H source (input, born) line
  funext particle
  let line : (Section15StructuralEngine.equation588CandidateMoleculeData
    (causalPrefixWholeSequence nextBound M roots H source)).incidence.Line := Identity.equivFin.symm particle
  have particleRead : Identity.equivFin line = particle := Identity.equivFin.apply_symm_apply particle
  rw [← particleRead]
  obtain ⟨original, originalRead⟩ := (causalPrefixLineChart nextBound M roots H source).surjective line
  rw [← originalRead]
  cases original with
  | inl line =>
    rw [actualJointBirthCoordinateEquiv_lower]
    exact old line
  | inr line =>
    rw [actualJointBirthCoordinateEquiv_terminal]
    exact fresh line

private theorem actualJointInitialShear_commutes {d : ℕ}
    (input : Configuration d (Section15StructuralEngine.equation588CandidateMoleculeData (causalPrefixLowerSequence source)).incidence.lineCount)
    (born : actualJointBirthTopBorn M roots H → PhasePoint d) :
    equation593InitialShearMeasurableEquiv Identity.equivFin (parameters.tau.1 : ℝ)
        (actualPositiveLayerTruncationJointBirthChart nextBound M roots H source (input, born)) =
      causalPrefixCoordinates nextBound M roots H source
        (equation593InitialShearMeasurableEquiv Identity.equivFin (parameters.tau.1 : ℝ) input, born) := by
  funext particle
  let line : (Section15StructuralEngine.equation588CandidateMoleculeData
    (causalPrefixWholeSequence nextBound M roots H source)).incidence.Line := Identity.equivFin.symm particle
  have particleRead : Identity.equivFin line = particle := Identity.equivFin.apply_symm_apply particle
  rw [← particleRead]
  obtain ⟨original, originalRead⟩ := (causalPrefixLineChart nextBound M roots H source).surjective line
  rw [← originalRead]
  cases original with
  | inl line =>
    rw [actualJointBirthCoordinateEquiv_lower]
    change Kinetic.freeTransport
      (equation593InitialShearDuration _ (parameters.tau.1 : ℝ)
        (Identity.equivFin.symm (Identity.equivFin (causalPrefixLineChart nextBound M roots H source (.inl line)))))
      (actualPositiveLayerTruncationJointBirthChart nextBound M roots H source (input, born)
        (Identity.equivFin (causalPrefixLineChart nextBound M roots H source (.inl line)))) = _
    rw [Equiv.symm_apply_apply, actualPositiveLayerTruncationJointBirthChart_lower]
    change Kinetic.freeTransport _ (input (Identity.equivFin line)) =
      Kinetic.freeTransport _ (input (Identity.equivFin line))
    unfold equation593InitialShearDuration
    rw [Equiv.symm_apply_apply]
    erw [actualJointBirthLineEquiv_lower_startLayer nextBound M roots H source line]
    rfl
  | inr line =>
    rw [actualJointBirthCoordinateEquiv_terminal]
    change Kinetic.freeTransport
      (equation593InitialShearDuration _ (parameters.tau.1 : ℝ)
        (Identity.equivFin.symm (Identity.equivFin (causalPrefixLineChart nextBound M roots H source (.inr line)))))
      (actualPositiveLayerTruncationJointBirthChart nextBound M roots H source (input, born)
        (Identity.equivFin (causalPrefixLineChart nextBound M roots H source (.inr line)))) = born line
    rw [Equiv.symm_apply_apply, actualPositiveLayerTruncationJointBirthChart_terminal]
    unfold equation593InitialShearDuration
    erw [actualJointBirthLineEquiv_terminal_startLayer nextBound M roots H source line]
    have time : (((i.1 + 1 : ℕ) : ℝ) - 1) * (parameters.tau.1 : ℝ) =
        (i.1 : ℝ) * (parameters.tau.1 : ℝ) := by push_cast; ring
    rw [time, ← Kinetic.freeTransport_add]
    simp only [add_neg_cancel, Kinetic.freeTransport_zero]

/-- The actual appended whole causal count-prefix, at the true clock-zero
birth chart, is precisely the original lower causal prefix and untouched
TopBorn coordinates. All fallback choices belong to the same native pieces.
The only full certificate is the actual whole's ordinary IsFull fact. -/
theorem actualPositiveLayerTruncationJointBirthChart_causal_prefix
    (full : ∀ piece, ((causalPrefixWholeSequence nextBound M roots H source).pieces piece).1.data.IsFull)
    {d : ℕ} (hd : 2 ≤ d) (count : ℕ) (bounded : count ≤ i.1)
    (input : Configuration d (Section15StructuralEngine.equation588CandidateMoleculeData (causalPrefixLowerSequence source)).incidence.lineCount)
    (born : actualJointBirthTopBorn M roots H → PhasePoint d) :
    equation594SourcePieceAllOStage (causalPrefixWholeSequence nextBound M roots H source)
        (section5FullSourcePieceDeletion (causalPrefixWholeSequence nextBound M roots H source) full)
        Identity.equivFin
        (fun piece =>
          (section5FullSourcePieceDeletion (causalPrefixWholeSequence nextBound M roots H source) full piece).deletion.transportNormalizedLineLabeling Identity.equivFin)
        hd parameters.epsilon_positive parameters.tau count (bounded.trans (Nat.le_succ i.1))
        (actualPositiveLayerTruncationJointBirthChart nextBound M roots H source (input, born)) =
      causalPrefixCoordinates nextBound M roots H source
        (equation594SourcePieceAllOStage (causalPrefixLowerSequence source)
          (section5FullSourcePieceDeletion (causalPrefixLowerSequence source) source.2) Identity.equivFin
          (fun piece =>
            (section5FullSourcePieceDeletion (causalPrefixLowerSequence source) source.2 piece).deletion.transportNormalizedLineLabeling Identity.equivFin)
          hd parameters.epsilon_positive parameters.tau count bounded input, born) := by
  induction count with
  | zero =>
    simpa only [equation594SourcePieceAllOStage, List.ofFn_zero, List.foldl_nil] using
      actualJointInitialShear_commutes nextBound M roots H source input born
  | succ count ih =>
    have before : count < i.1 := by omega
    let piece : PositiveCumulantLayerIndex i.1 :=
      ⟨count + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    unfold equation594SourcePieceAllOStage
    rw [List.ofFn_succ', List.ofFn_succ', List.concat_eq_append, List.foldl_append,
      List.concat_eq_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    change causalPrefixWholeUpdate nextBound M roots H source full hd piece
      (equation594SourcePieceAllOStage (causalPrefixWholeSequence nextBound M roots H source)
        (section5FullSourcePieceDeletion (causalPrefixWholeSequence nextBound M roots H source) full)
        Identity.equivFin
        (fun piece =>
          (section5FullSourcePieceDeletion (causalPrefixWholeSequence nextBound M roots H source) full piece).deletion.transportNormalizedLineLabeling Identity.equivFin)
        hd parameters.epsilon_positive parameters.tau count (by
          change count ≤ i.1 + 1
          exact before.le.trans (Nat.le_succ i.1))
        (actualPositiveLayerTruncationJointBirthChart nextBound M roots H source (input, born))) =
      causalPrefixCoordinates nextBound M roots H source
        (causalPrefixLowerUpdate source hd piece
          (equation594SourcePieceAllOStage (causalPrefixLowerSequence source)
            (section5FullSourcePieceDeletion (causalPrefixLowerSequence source) source.2) Identity.equivFin
            (fun piece =>
              (section5FullSourcePieceDeletion (causalPrefixLowerSequence source) source.2 piece).deletion.transportNormalizedLineLabeling Identity.equivFin)
            hd parameters.epsilon_positive parameters.tau count before.le input), born)
    rw [ih before.le]
    exact actualJointUpdate_commutes nextBound M roots H source full hd piece _ born

end CausalPrefix

section BirthWeight

private theorem birthInput_eq_link_mul_lineProduct
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {G : Finset ℕ}
    (sequence : Section15StructuralSequence parameters ell G)
    {d : ℕ} (tau : PositiveLayerWidth) (epsilon : ℝ)
    (fA : ApproximateOneParticleDensity d) (convention : InitialLinkBoundaryConvention)
    (phases : Configuration d (Section15StructuralEngine.equation588CandidateMoleculeData sequence).incidence.lineCount) :
    sourcePieceUnsignedBirthInput sequence Identity.equivFin tau epsilon fA (fun _ => convention) phases =
      initialLinkFactor (Section15StructuralEngine.equation588CandidateMoleculeData_wellFormed sequence)
        Identity.equivFin (fun _ => convention) epsilon phases *
      ∏ line : (Section15StructuralEngine.equation588CandidateMoleculeData sequence).incidence.Line,
        |fA (((((Section15StructuralEngine.equation588CandidateLayerData sequence).startLayer line).1 - 1 : ℕ) : ℝ≥0) * tau.1)
          (phases (Identity.equivFin line))| := by
  exact congrArg (fun product : ℝ =>
    initialLinkFactor (Section15StructuralEngine.equation588CandidateMoleculeData_wellFormed sequence)
      Identity.equivFin (fun _ => convention) epsilon phases * product)
    (structuralSplice_inputDensity_product_eq sequence d tau fA
      (fun line => phases (Identity.equivFin line))).symm

private def weightLineTransport {first second : LabeledMolecule} (same : first = second) :
    first.data.incidence.Line ≃ second.data.incidence.Line := by
  cases same
  exact Equiv.refl _

private theorem weightLineTransport_apply {first second : LabeledMolecule}
    (same : first = second) (line : first.data.incidence.Line) :
    weightLineTransport same line = same ▸ line := by
  cases same
  rfl

private def nativeConstantLinkFactor {d : ℕ} (piece : LabeledMolecule)
    (epsilon : ℝ) (convention : InitialLinkBoundaryConvention)
    (phases : piece.data.incidence.Line → PhasePoint d) : ℝ :=
  initialLinkFactor piece.wellFormed Identity.equivFin (fun _ => convention) epsilon
    (fun particle => phases (Identity.equivFin.symm particle))

private theorem nativeConstantLinkFactor_transport {d : ℕ} {first second : LabeledMolecule}
    (same : first = second) (epsilon : ℝ) (convention : InitialLinkBoundaryConvention)
    (firstPhases : first.data.incidence.Line → PhasePoint d)
    (secondPhases : second.data.incidence.Line → PhasePoint d)
    (read : ∀ line, secondPhases (weightLineTransport same line) = firstPhases line) :
    nativeConstantLinkFactor second epsilon convention secondPhases =
      nativeConstantLinkFactor first epsilon convention firstPhases := by
  cases same
  have phaseEq : secondPhases = firstPhases := funext read
  rw [phaseEq]

private theorem candidateConstantLinkFactor_eq_first
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {G : Finset ℕ}
    (sequence : Section15StructuralSequence parameters ell G)
    {d : ℕ} (epsilon : ℝ) (convention : InitialLinkBoundaryConvention)
    (phases : Configuration d (Section15StructuralEngine.equation588CandidateMoleculeData sequence).incidence.lineCount) :
    initialLinkFactor (Section15StructuralEngine.equation588CandidateMoleculeData_wellFormed sequence)
        Identity.equivFin (fun _ => convention) epsilon phases =
      nativeConstantLinkFactor (sequence.pieces (equation588FirstPositiveLayer ell)).1 epsilon convention
        (fun line => phases (Identity.equivFin
          (Section15StructuralEngine.equation588FirstPieceLineToCandidateRaw sequence line))) := by
  exact structuralSplice_initialLinkFactor_eq_firstPieceFactor sequence Identity.equivFin
    Identity.equivFin (fun _ => convention) epsilon phases

variable {parameters : Proposition325Parameters}
  {i : PositiveCumulantLayerIndex parameters.L} {s : ℕ}
  (nextBound : i.1 + 1 ≤ parameters.L)
  (M : Definition57OneLayerMolecule (i.1 + 1))
  (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
  (H : RetainedSets M.molecule.data.incidence.lineCount)
  (source : FullSource parameters i H.1)

private abbrev weightLowerSequence
    {parameters : Proposition325Parameters} {i : PositiveCumulantLayerIndex parameters.L}
    {G : Finset ℕ} (source : FullSource parameters i G) :=
  actualJointBirthLowerSequence source
private abbrev weightWholeSequence := actualJointBirthSequence nextBound M roots H source
private abbrev weightLineChart := actualJointBirthLineEquiv nextBound M roots H source
private abbrev weightBirthChart {d : ℕ} :=
  actualPositiveLayerTruncationJointBirthChart (d := d) nextBound M roots H source

private theorem weightFirstPiece_eq :
    ((weightWholeSequence nextBound M roots H source).pieces
      (equation588FirstPositiveLayer (nextIndex i nextBound))).1 =
      ((weightLowerSequence source).pieces (equation588FirstPositiveLayer i)).1 :=
  actualJointBirthLowerPiece_eq nextBound M roots H source (equation588FirstPositiveLayer i)

private theorem weightFirstLine_transport
    (line : ((weightLowerSequence source).pieces (equation588FirstPositiveLayer i)).1.data.incidence.Line) :
    weightLineTransport (weightFirstPiece_eq nextBound M roots H source).symm line =
      actualJointBirthLowerPieceLine nextBound M roots H source (equation588FirstPositiveLayer i) line := by
  rw [actualJointBirthLowerPieceLine_eq]
  exact weightLineTransport_apply (weightFirstPiece_eq nextBound M roots H source).symm line

private theorem weightWholeLinkFactor_eq_lower {d : ℕ}
    (epsilon : ℝ) (convention : InitialLinkBoundaryConvention)
    (input : Configuration d
      (Section15StructuralEngine.equation588CandidateMoleculeData (weightLowerSequence source)).incidence.lineCount)
    (born : actualJointBirthTopBorn M roots H → PhasePoint d) :
    initialLinkFactor
        (Section15StructuralEngine.equation588CandidateMoleculeData_wellFormed (weightWholeSequence nextBound M roots H source))
        Identity.equivFin (fun _ => convention) epsilon (weightBirthChart nextBound M roots H source (input, born)) =
      initialLinkFactor
        (Section15StructuralEngine.equation588CandidateMoleculeData_wellFormed (weightLowerSequence source))
        Identity.equivFin (fun _ => convention) epsilon input := by
  rw [candidateConstantLinkFactor_eq_first, candidateConstantLinkFactor_eq_first]
  apply nativeConstantLinkFactor_transport (weightFirstPiece_eq nextBound M roots H source).symm
  intro line
  rw [weightFirstLine_transport]
  change weightBirthChart nextBound M roots H source (input, born)
    (Identity.equivFin (Section15StructuralEngine.equation588PieceLineToCandidateRaw
      (weightWholeSequence nextBound M roots H source)
      (actualJointBirthLowerPieceIndex nextBound (equation588FirstPositiveLayer i))
      (actualJointBirthLowerPieceLine nextBound M roots H source (equation588FirstPositiveLayer i) line))) = _
  rw [← actualJointBirthLineEquiv_lower_piece]
  exact actualPositiveLayerTruncationJointBirthChart_lower nextBound M roots H source (input, born) _

private theorem weightInitialShear_lower {d : ℕ}
    (input : Configuration d
      (Section15StructuralEngine.equation588CandidateMoleculeData (weightLowerSequence source)).incidence.lineCount)
    (born : actualJointBirthTopBorn M roots H → PhasePoint d)
    (line : (Section15StructuralEngine.equation588CandidateMoleculeData (weightLowerSequence source)).incidence.Line) :
    equation593InitialShearMeasurableEquiv Identity.equivFin (parameters.tau.1 : ℝ)
        (weightBirthChart nextBound M roots H source (input, born))
        (Identity.equivFin (weightLineChart nextBound M roots H source (.inl line))) =
      equation593InitialShearMeasurableEquiv Identity.equivFin (parameters.tau.1 : ℝ) input
        (Identity.equivFin line) := by
  change Kinetic.freeTransport
    (equation593InitialShearDuration _ (parameters.tau.1 : ℝ)
      (Identity.equivFin.symm (Identity.equivFin (weightLineChart nextBound M roots H source (.inl line)))))
    (weightBirthChart nextBound M roots H source (input, born)
      (Identity.equivFin (weightLineChart nextBound M roots H source (.inl line)))) =
    Kinetic.freeTransport
      (equation593InitialShearDuration _ (parameters.tau.1 : ℝ)
        (Identity.equivFin.symm (Identity.equivFin line))) (input (Identity.equivFin line))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, actualPositiveLayerTruncationJointBirthChart_lower]
  unfold equation593InitialShearDuration
  exact congrArg (fun start : ℕ => Kinetic.freeTransport
    (((start : ℝ) - 1) * (parameters.tau.1 : ℝ)) (input (Identity.equivFin line)))
    (actualJointBirthLineEquiv_lower_startLayer nextBound M roots H source line)

private theorem weightInitialShear_terminal {d : ℕ}
    (input : Configuration d
      (Section15StructuralEngine.equation588CandidateMoleculeData (weightLowerSequence source)).incidence.lineCount)
    (born : actualJointBirthTopBorn M roots H → PhasePoint d) (line : actualJointBirthTopBorn M roots H) :
    equation593InitialShearMeasurableEquiv Identity.equivFin (parameters.tau.1 : ℝ)
        (weightBirthChart nextBound M roots H source (input, born))
        (Identity.equivFin (weightLineChart nextBound M roots H source (.inr line))) = born line := by
  change Kinetic.freeTransport
    (equation593InitialShearDuration _ (parameters.tau.1 : ℝ)
      (Identity.equivFin.symm (Identity.equivFin (weightLineChart nextBound M roots H source (.inr line)))))
    (weightBirthChart nextBound M roots H source (input, born)
      (Identity.equivFin (weightLineChart nextBound M roots H source (.inr line)))) = _
  rw [Equiv.symm_apply_apply, actualPositiveLayerTruncationJointBirthChart_terminal]
  unfold equation593InitialShearDuration
  have time : (((i.1 + 1 : ℕ) : ℝ) - 1) * (parameters.tau.1 : ℝ) =
      (i.1 : ℝ) * (parameters.tau.1 : ℝ) := by push_cast; ring
  calc
    _ = Kinetic.freeTransport ((((i.1 + 1 : ℕ) : ℝ) - 1) * (parameters.tau.1 : ℝ))
        (Kinetic.freeTransport (-((i.1 : ℝ) * (parameters.tau.1 : ℝ))) (born line)) :=
      congrArg (fun start : ℕ => Kinetic.freeTransport
        (((start : ℝ) - 1) * (parameters.tau.1 : ℝ))
        (Kinetic.freeTransport (-((i.1 : ℝ) * (parameters.tau.1 : ℝ))) (born line)))
        (actualJointBirthLineEquiv_terminal_startLayer nextBound M roots H source line)
    _ = born line := by
      rw [time, ← Kinetic.freeTransport_add]
      simp only [add_neg_cancel, Kinetic.freeTransport_zero]

private theorem weightLineProduct_eq_lower_mul_terminal {d : ℕ}
    (fA : ApproximateOneParticleDensity d)
    (input : Configuration d
      (Section15StructuralEngine.equation588CandidateMoleculeData (weightLowerSequence source)).incidence.lineCount)
    (born : actualJointBirthTopBorn M roots H → PhasePoint d) :
    (∏ line : (Section15StructuralEngine.equation588CandidateMoleculeData
        (weightWholeSequence nextBound M roots H source)).incidence.Line,
      |fA (((((Section15StructuralEngine.equation588CandidateLayerData
          (weightWholeSequence nextBound M roots H source)).startLayer line).1 - 1 : ℕ) : ℝ≥0) * parameters.tau.1)
        (equation593InitialShearMeasurableEquiv Identity.equivFin (parameters.tau.1 : ℝ)
          (weightBirthChart nextBound M roots H source (input, born)) (Identity.equivFin line))|) =
      (∏ line : (Section15StructuralEngine.equation588CandidateMoleculeData (weightLowerSequence source)).incidence.Line,
        |fA (((((Section15StructuralEngine.equation588CandidateLayerData
            (weightLowerSequence source)).startLayer line).1 - 1 : ℕ) : ℝ≥0) * parameters.tau.1)
          (equation593InitialShearMeasurableEquiv Identity.equivFin (parameters.tau.1 : ℝ) input
            (Identity.equivFin line))|) *
      ∏ line : actualJointBirthTopBorn M roots H, |fA ((i.1 : ℝ≥0) * parameters.tau.1) (born line)| := by
  rw [← (weightLineChart nextBound M roots H source).prod_comp, Fintype.prod_sum_type]
  congr 1
  · apply Finset.prod_congr rfl
    intro line _
    rw [actualJointBirthLineEquiv_lower_startLayer, weightInitialShear_lower]
  · apply Finset.prod_congr rfl
    intro line _
    rw [actualJointBirthLineEquiv_terminal_startLayer, weightInitialShear_terminal]
    simp only [Nat.add_sub_cancel]

/-- The original lower birth/H0/link input times the literal new top-born
factors is exactly the original SAME whole input under the joint birth chart.
The constant convention is preserved on every original link, including its
boundary value. Corrected gain is not consumed a second time here. -/
theorem actualPositiveLayerTruncationJointBirthInput_eq_lower_mul_terminal
    {d : ℕ} (fA : ApproximateOneParticleDensity d) (convention : InitialLinkBoundaryConvention)
    (input : Configuration d
      (Section15StructuralEngine.equation588CandidateMoleculeData (weightLowerSequence source)).incidence.lineCount)
    (born : actualJointBirthTopBorn M roots H → PhasePoint d) :
    sourcePieceUnsignedBirthInput (weightWholeSequence nextBound M roots H source) Identity.equivFin
        parameters.tau parameters.epsilon fA (fun _ => convention)
        (equation593InitialShearMeasurableEquiv Identity.equivFin (parameters.tau.1 : ℝ)
          (weightBirthChart nextBound M roots H source (input, born))) =
      sourcePieceUnsignedBirthInput (weightLowerSequence source) Identity.equivFin
        parameters.tau parameters.epsilon fA (fun _ => convention)
        (equation593InitialShearMeasurableEquiv Identity.equivFin (parameters.tau.1 : ℝ) input) *
      ∏ line : actualJointBirthTopBorn M roots H, |fA ((i.1 : ℝ≥0) * parameters.tau.1) (born line)| := by
  rw [birthInput_eq_link_mul_lineProduct, birthInput_eq_link_mul_lineProduct,
    weightLineProduct_eq_lower_mul_terminal,
    initialLinkFactor_comp_equation593InitialShear,
    initialLinkFactor_comp_equation593InitialShear,
    weightWholeLinkFactor_eq_lower]
  exact (mul_assoc _ _ _).symm

end BirthWeight

section WholePhysicalSupport

private theorem originalPieceInput_to_replay
    {source target : MoleculeData} (deletion : AllODeletion source target)
    (labels : NormalizedLineLabeling source.incidence) {d : ℕ}
    (reader : source.incidence.Line → PhasePoint d) :
    (fun particle => reader
      (deletion.lineEquiv.symm ((deletion.transportNormalizedLineLabeling labels).symm particle))) =
      deletion.definition73PhysicalConfigurationMeasurableEquiv d
        (fun particle => reader (labels.symm particle)) := by
  funext particle
  obtain ⟨line, rfl⟩ :=
    (deletion.lineEquiv.trans (deletion.transportNormalizedLineLabeling labels)).surjective particle
  change reader (deletion.lineEquiv.symm ((deletion.transportNormalizedLineLabeling labels).symm
    (deletion.transportNormalizedLineLabeling labels (deletion.lineEquiv line)))) = _
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  rw [deletion.transportNormalizedLineLabeling_apply labels line,
    deletion.definition73PhysicalConfigurationMeasurableEquiv_apply, Equiv.symm_apply_apply]

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (S : Section15StructuralSequence parameters ell H)
  (deleted : ∀ piece, AllODeletedCMolecule (S.pieces piece).1.data)
  (labels : NormalizedLineLabeling (equation588CandidateMoleculeData S).incidence)
  (originalLabels : ∀ piece, NormalizedLineLabeling (S.pieces piece).1.data.incidence)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

private abbrev replayLabels := fun piece =>
  (deleted piece).deletion.transportNormalizedLineLabeling (originalLabels piece)

private def originalPieceInput
    (initial : Configuration d (equation588CandidateMoleculeData S).incidence.lineCount)
    (piece : PositiveCumulantLayerIndex ell.1) :
    Configuration d (S.pieces piece).1.data.incidence.lineCount :=
  fun particle => equation594SourcePieceAllOStage S deleted labels (replayLabels S deleted originalLabels)
    hd positive tau (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
      (labels (equation588PieceLineToCandidateRaw S piece ((originalLabels piece).symm particle)))

private def originalPieceReplayTrajectory
    (initial : Configuration d (equation588CandidateMoleculeData S).incidence.lineCount)
    (piece : PositiveCumulantLayerIndex ell.1) :
    RawTrajectory d (S.pieces piece).1.data.incidence.lineCount :=
  fun time particle =>
    (alexanderModifiedDynamicsRegularRealization hd positive
      (section5CausalReplayGoverning (replayLabels S deleted originalLabels piece))).trajectory
      (fun p => equation594SourcePieceAllOStage S deleted labels (replayLabels S deleted originalLabels)
        hd positive tau (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
          (labels (equation588PieceLineToCandidateRaw S piece
            ((deleted piece).deletion.lineEquiv.symm ((replayLabels S deleted originalLabels piece).symm p)))))
      time ((replayLabels S deleted originalLabels piece)
        ((deleted piece).deletion.lineEquiv ((originalLabels piece).symm particle)))

private theorem originalPieceReplayTrajectory_eq
    (initial : Configuration d (equation588CandidateMoleculeData S).incidence.lineCount)
    (piece : PositiveCumulantLayerIndex ell.1) :
    originalPieceReplayTrajectory S deleted labels originalLabels hd positive tau initial piece =
      (fun time particle =>
        (alexanderModifiedDynamicsRegularRealization hd positive
          (section5CausalReplayGoverning (replayLabels S deleted originalLabels piece))).trajectory
          ((deleted piece).deletion.definition73PhysicalConfigurationMeasurableEquiv d
            (originalPieceInput S deleted labels originalLabels hd positive tau initial piece))
          time (finCongr (deleted piece).deletion.lineCount_eq particle)) := by
  funext time particle
  change (alexanderModifiedDynamicsRegularRealization hd positive
    (section5CausalReplayGoverning (replayLabels S deleted originalLabels piece))).trajectory
      _ time _ = _
  rw [originalPieceInput_to_replay (deleted piece).deletion (originalLabels piece)
    (fun line => equation594SourcePieceAllOStage S deleted labels (replayLabels S deleted originalLabels)
      hd positive tau (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
        (labels (equation588PieceLineToCandidateRaw S piece line))),
    (deleted piece).deletion.transportNormalizedLineLabeling_apply (originalLabels piece),
    Equiv.apply_symm_apply]
  rfl

private theorem ae_originalWhole_physicalSource_of_piecePhysical :
    ∀ᵐ initial : Configuration d (equation588CandidateMoleculeData S).incidence.lineCount ∂volume,
      (∀ piece : PositiveCumulantLayerIndex ell.1,
        originalPieceInput S deleted labels originalLabels hd positive tau initial piece ∈
          definition73PhysicalLabeledReductionTimeSet (S.pieces piece).1.data epsilon tau
            (originalLabels piece) Set.univ) →
      initial ∈ definition73PhysicalLabeledReductionTimeSet (equation588CandidateMoleculeData S)
        epsilon tau labels (definition73RealAssociatedTimeDomain (equation588CandidateMoleculeData S).layers tau) := by
  let properties := fun (piece : PositiveCumulantLayerIndex ell.1)
      (phases : Configuration d (S.pieces piece).1.data.incidence.lineCount) =>
    ∀ timeSet : Set (Definition73RealAtomTimes (S.pieces piece).1.data.incidence),
      phases ∈ definition73PhysicalLabeledReductionTimeSet (S.pieces piece).1.data epsilon tau
          (originalLabels piece) timeSet ↔
        ∃ reduction : AssociatedTopologicalReduction (S.pieces piece).1.data epsilon
            (fun time particle =>
              (alexanderModifiedDynamicsRegularRealization hd positive
                (section5CausalReplayGoverning (replayLabels S deleted originalLabels piece))).trajectory
                ((deleted piece).deletion.definition73PhysicalConfigurationMeasurableEquiv d phases)
                time (finCongr (deleted piece).deletion.lineCount_eq particle)) tau.1,
          reduction.lineParticleEquiv = originalLabels piece ∧ reduction.absoluteClockAtomTimes ∈ timeSet
  have almost : ∀ piece, ∀ᵐ phases ∂volume, properties piece phases := by
    intro piece
    have lowest : 1 ≤ (S.pieces piece).1.data.layers.bounds.ellLo := by
      rw [(S.piece_singleLayer piece).1]
      exact (Finset.mem_Icc.mp piece.2).1
    exact (deleted piece).deletion.section5_ae_initial_labeledReduction_iff_allOReplay hd lowest
      (originalLabels piece) (S.pieces piece).1.wellFormed.definition73AtomBranchPresentationFamily
      tau positive (S.pieces piece).1.wellFormed.parentAcyclic.definition73AtomLinearization
  let presentations := fun piece => (S.pieces piece).1.wellFormed.definition73AtomBranchPresentationFamily
  let wholeWF := equation588CandidateMoleculeData_wellFormed S
  have wholeGenericAE := wholeWF.parentAcyclic.definition73AtomLinearization.ae_definition73PhysicalInitial_actualReduction_regularContact_domain_injective
    wholeWF.linePathWellFormed wholeWF.definition73AtomBranchPresentationFamily
    (lt_of_lt_of_le (by decide : 0 < 2) hd) positive tau
  filter_upwards [ae_sourcePieceAllOStage_inputs S deleted labels (replayLabels S deleted originalLabels)
    originalLabels hd positive tau properties almost,
    ae_sourcePieceAllOStage_actualReduction_genericity S deleted labels (replayLabels S deleted originalLabels)
      originalLabels presentations hd positive tau,
    ae_sourcePieceAllOStage_originalReduction S deleted labels (replayLabels S deleted originalLabels)
      originalLabels hd positive tau, wholeGenericAE] with initial replay generic assemble wholeGeneric
  intro physicalPieces
  have selectedPieces : ∀ piece, ∃ reduction : AssociatedTopologicalReduction (S.pieces piece).1.data epsilon
      (originalPieceReplayTrajectory S deleted labels originalLabels hd positive tau initial piece) tau.1,
      reduction.lineParticleEquiv = originalLabels piece ∧ reduction.absoluteClockAtomTimes ∈
        definition73RealAssociatedTimeDomain (S.pieces piece).1.data.layers tau := by
    intro piece
    obtain ⟨gamma, reduction, initialized, named, _times⟩ := physicalPieces piece
    have domain := (generic piece gamma reduction initialized).2.1
    have fullPhysical : originalPieceInput S deleted labels originalLabels hd positive tau initial piece ∈
        definition73PhysicalLabeledReductionTimeSet (S.pieces piece).1.data epsilon tau
          (originalLabels piece) (definition73RealAssociatedTimeDomain (S.pieces piece).1.data.layers tau) :=
      ⟨gamma, reduction, initialized, named, domain⟩
    rw [originalPieceReplayTrajectory_eq]
    exact (replay piece (definition73RealAssociatedTimeDomain (S.pieces piece).1.data.layers tau)).mp fullPhysical
  choose reductions named _domains using selectedPieces
  obtain ⟨gamma, actual, initialized, actualNamed, _clocks⟩ := assemble reductions named
  have actualDomain := (wholeGeneric gamma actual initialized).2.1
  exact ⟨gamma, actual, initialized, actualNamed, actualDomain⟩

/-- ONE whole prefix-output conull set preserves the SAME original whole
physical source for EVERY supplied raw predecessor with actual original
physical support on all literal causal piece inputs. In the actual appended
consumer count=i; no full-layer advance or selected predecessor is substituted. -/
theorem ae_wholeCausalPrefix_everyOriginalPhysicalPredecessor
    (count : ℕ) (bounded : count ≤ ell.1) :
    ∀ᵐ output : Configuration d (equation588CandidateMoleculeData S).incidence.lineCount ∂volume,
      ∀ initial : Configuration d (equation588CandidateMoleculeData S).incidence.lineCount,
        equation594SourcePieceAllOStage S deleted labels
          (fun piece => (deleted piece).deletion.transportNormalizedLineLabeling (originalLabels piece))
          hd positive tau count bounded initial = output →
        (∀ piece : PositiveCumulantLayerIndex ell.1,
          (fun particle => equation594SourcePieceAllOStage S deleted labels
            (fun piece => (deleted piece).deletion.transportNormalizedLineLabeling (originalLabels piece))
            hd positive tau (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
              (labels (equation588PieceLineToCandidateRaw S piece ((originalLabels piece).symm particle)))) ∈
            definition73PhysicalLabeledReductionTimeSet (S.pieces piece).1.data epsilon tau
              (originalLabels piece) Set.univ) →
        initial ∈ definition73PhysicalLabeledReductionTimeSet (equation588CandidateMoleculeData S)
          epsilon tau labels (definition73RealAssociatedTimeDomain (equation588CandidateMoleculeData S).layers tau) := by
  let Good := fun initial : Configuration d (equation588CandidateMoleculeData S).incidence.lineCount =>
    (∀ piece : PositiveCumulantLayerIndex ell.1,
      originalPieceInput S deleted labels originalLabels hd positive tau initial piece ∈
        definition73PhysicalLabeledReductionTimeSet (S.pieces piece).1.data epsilon tau
          (originalLabels piece) Set.univ) →
    initial ∈ definition73PhysicalLabeledReductionTimeSet (equation588CandidateMoleculeData S)
      epsilon tau labels (definition73RealAssociatedTimeDomain (equation588CandidateMoleculeData S).layers tau)
  have almostGood : ∀ᵐ initial ∂volume, Good initial :=
    ae_originalWhole_physicalSource_of_piecePhysical S deleted labels originalLabels hd positive tau
  let bad := {initial : Configuration d (equation588CandidateMoleculeData S).incidence.lineCount | ¬ Good initial}
  have badNull : volume bad = 0 := ae_iff.mp almostGood
  have imageNull := volume_sourcePieceAllOStage_image_of_null S deleted labels
    (replayLabels S deleted originalLabels) hd positive tau count bounded bad badNull
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp imageNull] with output outside
  intro initial fiber physicalPieces
  have good : Good initial := by
    by_contra failure
    exact outside ⟨initial, failure, fiber⟩
  exact good physicalPieces

end WholePhysicalSupport

section TerminalInput

private def terminalNativeTransport {first second : LabeledMolecule} (same : first = second) :
    first.data.incidence.Line ≃ second.data.incidence.Line := by
  cases same
  exact Equiv.refl _

private theorem terminalNativeTransport_label {first second : LabeledMolecule}
    (same : first = second) (line : first.data.incidence.Line) :
    second.labels (terminalNativeTransport same line) = first.labels line := by
  cases same
  rfl

private def terminalRootTransport {first second : LabeledMolecule} (same : first = second) :
    RootLine first.data.layers ≃ RootLine second.data.layers := by
  cases same
  exact Equiv.refl _

private theorem terminalRootTransport_inverse_val {first second : LabeledMolecule}
    (same : first = second) (line : RootLine first.data.layers) :
    same.symm ▸ (terminalRootTransport same line).1 = line.1 := by
  cases same
  rfl

private theorem terminalRootTransport_label {first second : LabeledMolecule}
    (same : first = second) (line : RootLine first.data.layers) :
    second.labels (terminalRootTransport same line).1 = first.labels line.1 := by
  cases same
  rfl

private def terminalRetainedTransport {first second : LabeledMolecule} {R T : Finset ℕ}
    (samePiece : first = second) (sameRoots : R = T) :
    {line : first.data.incidence.Line // first.labels line ∉ R} ≃
      {line : second.data.incidence.Line // second.labels line ∉ T} := by
  cases samePiece
  cases sameRoots
  exact Equiv.refl _

private theorem terminalRetainedTransport_val {first second : LabeledMolecule} {R T : Finset ℕ}
    (samePiece : first = second) (sameRoots : R = T)
    (line : {line : first.data.incidence.Line // first.labels line ∉ R}) :
    (terminalRetainedTransport samePiece sameRoots line).1 = terminalNativeTransport samePiece line.1 := by
  cases samePiece
  cases sameRoots
  rfl

variable {parameters : Proposition325Parameters}
  {i : PositiveCumulantLayerIndex parameters.L} {s : ℕ}
  (nextBound : i.1 + 1 ≤ parameters.L)
  (M : Definition57OneLayerMolecule (i.1 + 1))
  (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
  (H : RetainedSets M.molecule.data.incidence.lineCount)
  (source : FullSource parameters i H.1)

private abbrev terminalInputLowerSequence
    {parameters : Proposition325Parameters} {i : PositiveCumulantLayerIndex parameters.L}
    {G : Finset ℕ} (source : FullSource parameters i G) :=
  actualJointBirthLowerSequence source
private abbrev terminalInputWholeSequence := actualJointBirthSequence nextBound M roots H source
private abbrev terminalInputLowerLast := equation587TerminalPositiveLayer i
private abbrev terminalInputWholeLast := equation587TerminalPositiveLayer (nextIndex i nextBound)
private abbrev terminalInputOldLast := actualJointBirthLowerPieceIndex nextBound (terminalInputLowerLast (i := i))

private theorem terminalInputPiece_eq :
    ((terminalInputWholeSequence nextBound M roots H source).pieces (terminalInputWholeLast nextBound)).1 =
      actualJointBirthTop M roots :=
  appendPiece_terminal
    (Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1)
    nextBound (actualJointBirthTop M roots) M.isSingleLayerAt (terminalInputWholeLast nextBound)
    (by change ¬ i.1 + 1 ≤ i.1; omega)

private theorem terminalInputPrevious_eq_H :
    (terminalInputWholeSequence nextBound M roots H source).roots
      (equation587PreviousRootIndex (terminalInputWholeLast nextBound)) = H.1 := by
  change appendRoots (Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1)
    nextBound (actualJointBirthTop M roots)
    (equation587PreviousRootIndex (terminalInputWholeLast nextBound)) = H.1
  rw [appendRoots_lower
    (Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1)
    nextBound (actualJointBirthTop M roots) _ (by change i.1 + 1 - 1 ≤ i.1; omega)]
  exact (Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1).terminalRoot_eq

/-- The unchanged original top line in the actual appended terminal piece. -/
def actualJointTerminalPieceLine (line : (actualJointBirthTop M roots).data.incidence.Line) :
    ((terminalInputWholeSequence nextBound M roots H source).pieces (terminalInputWholeLast nextBound)).1.data.incidence.Line :=
  terminalNativeTransport (terminalInputPiece_eq nextBound M roots H source).symm line

private theorem terminalBornOccurrence_val (line : actualJointBirthTopBorn M roots H) :
    (actualJointBirthTerminalOccurrence nextBound M roots H source line).1 =
      actualJointTerminalPieceLine nextBound M roots H source line.1 := by
  change (terminalRetainedTransport (terminalInputPiece_eq nextBound M roots H source).symm
    (terminalInputPrevious_eq_H nextBound M roots H source).symm line).1 = _
  exact terminalRetainedTransport_val _ _ line

private def terminalInputOriginalNames
    {parameters : Proposition325Parameters} {i : PositiveCumulantLayerIndex parameters.L}
    {G : Finset ℕ} (source : FullSource parameters i G) :
    RootLine ((terminalInputLowerSequence source).pieces (terminalInputLowerLast (i := i))).1.data.layers ≃
      {label : ℕ // label ∈
        (Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1).roots
          (equation587TerminalRootIndex i)} :=
  (LineLabeling.rootLineEquivRootLabelSet
    ((terminalInputLowerSequence source).pieces (terminalInputLowerLast (i := i))).1).trans
      (Equiv.subtypeEquivRight (fun label => by
        change label ∈
          ((Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1).pieces
            (equation587TerminalPositiveLayer i)).1.labels.rootLabelSet
            ((Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1).pieces
              (equation587TerminalPositiveLayer i)).1.data.layers ↔ _
        rw [(Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1).piece_rootLabelSet_eq,
          equation587CurrentRootIndex_terminal]))

private theorem terminalInputOriginalLabel_mem_H
    {parameters : Proposition325Parameters} {i : PositiveCumulantLayerIndex parameters.L}
    {G : Finset ℕ} (source : FullSource parameters i G)
    (line : RootLine ((terminalInputLowerSequence source).pieces (terminalInputLowerLast (i := i))).1.data.layers) :
    ((terminalInputLowerSequence source).pieces (terminalInputLowerLast (i := i))).1.labels line.1 ∈ G := by
  have member := (terminalInputOriginalNames source line).2
  change ((terminalInputLowerSequence source).pieces (terminalInputLowerLast (i := i))).1.labels line.1 ∈
    (Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1).roots
      (equation587TerminalRootIndex i) at member
  rw [(Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1).terminalRoot_eq] at member
  exact member

private theorem terminalInputOriginalHistory_reader
    {parameters : Proposition325Parameters} {i : PositiveCumulantLayerIndex parameters.L}
    {G : Finset ℕ} (source : FullSource parameters i G) (positiveG : ∀ label ∈ G, 1 ≤ label)
    {d : ℕ} (hd : 2 ≤ d)
    (fA : ApproximateOneParticleDensity d) (convention : InitialLinkBoundaryConvention)
    (output : Configuration d
      (Section15StructuralEngine.equation588CandidateMoleculeData (terminalInputLowerSequence source)).incidence.lineCount)
    (line : RootLine ((terminalInputLowerSequence source).pieces (terminalInputLowerLast (i := i))).1.data.layers) :
    (fullSourceHistoryCoordinates source.1 source.2 positiveG hd
      parameters.epsilon_positive parameters.tau fA (fun _ => convention) output).1
        (terminalInputOriginalNames source line) =
      output (Identity.equivFin (Section15StructuralEngine.equation588PieceLineToCandidateRaw
        (terminalInputLowerSequence source) (terminalInputLowerLast (i := i)) line.1)) := by
  rcases i with ⟨level, bounded⟩
  cases level with
  | zero => have positive := (Finset.mem_Icc.mp bounded).1; omega
  | succ n =>
    change output (Identity.equivFin (Section15StructuralEngine.equation588PieceLineToCandidateRaw
      (terminalInputLowerSequence source) (terminalInputLowerLast (i := ⟨n + 1, bounded⟩))
      ((terminalInputOriginalNames source).symm (terminalInputOriginalNames source line)).1)) = _
    rw [Equiv.symm_apply_apply]

private theorem jointOutput_lower_terminal_root {d : ℕ} (hd : 2 ≤ d)
    (fA : ApproximateOneParticleDensity d) (convention : InitialLinkBoundaryConvention)
    (input : Configuration d M.molecule.data.incidence.lineCount × History source.1 d i.1 le_rfl)
    (line : RootLine ((terminalInputLowerSequence source).pieces (terminalInputLowerLast (i := i))).1.data.layers) :
    actualPositiveLayerTruncationJointOutputChart M roots H source hd fA convention nextBound input
        (Identity.equivFin (actualJointBirthLineEquiv nextBound M roots H source
          (.inl (Section15StructuralEngine.equation588PieceLineToCandidateRaw
            (terminalInputLowerSequence source) (terminalInputLowerLast (i := i)) line.1)))) =
      retainedRootConfiguration H input.1
        ⟨((terminalInputLowerSequence source).pieces (terminalInputLowerLast (i := i))).1.labels line.1,
          terminalInputOriginalLabel_mem_H source line⟩ := by
  let output := actualPositiveLayerTruncationJointOutputChart M roots H source hd fA convention nextBound input
  let lower := ((actualJointBirthCoordinateEquiv nextBound M roots H source).symm output).1
  have history := actualPositiveLayerTruncationJointOutputChart_history M roots H source hd fA convention nextBound input
  have phase := congrFun (congrArg Prod.fst history) (terminalInputOriginalNames source line)
  rw [terminalInputOriginalHistory_reader source
    (fun _ member => (Finset.mem_Icc.mp (H.2 member)).1) hd fA convention] at phase
  change lower (Identity.equivFin (Section15StructuralEngine.equation588PieceLineToCandidateRaw
    (terminalInputLowerSequence source) (terminalInputLowerLast (i := i)) line.1)) =
      retainedRootConfiguration H input.1
        ⟨((terminalInputLowerSequence source).pieces (terminalInputLowerLast (i := i))).1.labels line.1,
          terminalInputOriginalLabel_mem_H source line⟩ at phase
  have chart := actualJointBirthCoordinateEquiv_lower nextBound M roots H source
    ((actualJointBirthCoordinateEquiv nextBound M roots H source).symm output)
    (Section15StructuralEngine.equation588PieceLineToCandidateRaw
      (terminalInputLowerSequence source) (terminalInputLowerLast (i := i)) line.1)
  rw [MeasurableEquiv.apply_symm_apply] at chart
  exact chart.trans phase

/-- Every original native top coordinate, including all retained H lines,
is the SAME physical current coordinate in the joint output chart. The H
branch uses the actual final interface and its original quotient generator. -/
theorem actualPositiveLayerTruncationJointOutputChart_terminalPiece
    {d : ℕ} (hd : 2 ≤ d) (fA : ApproximateOneParticleDensity d)
    (convention : InitialLinkBoundaryConvention)
    (input : Configuration d M.molecule.data.incidence.lineCount × History source.1 d i.1 le_rfl)
    (line : (actualJointBirthTop M roots).data.incidence.Line) :
    actualPositiveLayerTruncationJointOutputChart M roots H source hd fA convention nextBound input
        (Identity.equivFin (Section15StructuralEngine.equation588PieceLineToCandidateRaw
          (terminalInputWholeSequence nextBound M roots H source) (terminalInputWholeLast nextBound)
          (actualJointTerminalPieceLine nextBound M roots H source line))) =
      input.1 (remark513CanonicalPhysicalNormalizedLineLabeling M s roots line) := by
  by_cases retained : (actualJointBirthTop M roots).labels line ∈ H.1
  · let S := terminalInputWholeSequence nextBound M roots H source
    have adjacent : (terminalInputOldLast nextBound).1 + 1 = (terminalInputWholeLast nextBound).1 := rfl
    have rootsOld : S.roots (equation587CurrentRootIndex (terminalInputOldLast nextBound)) = H.1 := by
      rw [equation587CurrentRootIndex_eq_previousRootIndex_of_succ _ _ adjacent]
      exact terminalInputPrevious_eq_H nextBound M roots H source
    let topLine := actualJointTerminalPieceLine nextBound M roots H source line
    have labelTop : (S.pieces (terminalInputWholeLast nextBound)).1.labels topLine =
        (actualJointBirthTop M roots).labels line :=
      terminalNativeTransport_label (terminalInputPiece_eq nextBound M roots H source).symm line
    have member : topLine ∈ (S.pieces (terminalInputWholeLast nextBound)).1.labels.linesLabeledBy
        (S.roots (equation587CurrentRootIndex (terminalInputOldLast nextBound))) := by
      apply ((S.pieces (terminalInputWholeLast nextBound)).1.labels.mem_linesLabeledBy _ _).mpr
      rw [rootsOld, labelTop]
      exact retained
    let root := (S.interfaceLineEquiv (terminalInputOldLast nextBound) (terminalInputWholeLast nextBound) adjacent).symm ⟨topLine, member⟩
    have nextLine : (S.interfaceLineEquiv (terminalInputOldLast nextBound) (terminalInputWholeLast nextBound) adjacent root).1 = topLine :=
      congrArg Subtype.val ((S.interfaceLineEquiv (terminalInputOldLast nextBound) (terminalInputWholeLast nextBound) adjacent).apply_symm_apply
        ⟨topLine, member⟩)
    let oldRoot := terminalRootTransport
      (actualJointBirthLowerPiece_eq nextBound M roots H source (terminalInputLowerLast (i := i))) root
    have oldLine : actualJointBirthLowerPieceLine nextBound M roots H source (terminalInputLowerLast (i := i)) oldRoot.1 = root.1 := by
      rw [actualJointBirthLowerPieceLine_eq]
      exact terminalRootTransport_inverse_val _ root
    have owner := congrArg (Section15StructuralEngine.equation588PushoutLineEquivIdentity S)
      (Section15StructuralEngine.equation588PushoutLineMk_interface_eq S
        (terminalInputOldLast nextBound) (terminalInputWholeLast nextBound) adjacent root)
    change Section15StructuralEngine.equation588PieceLineToCandidateRaw S (terminalInputOldLast nextBound) root.1 =
      Section15StructuralEngine.equation588PieceLineToCandidateRaw S (terminalInputWholeLast nextBound)
        (S.interfaceLineEquiv (terminalInputOldLast nextBound) (terminalInputWholeLast nextBound) adjacent root).1 at owner
    rw [nextLine] at owner
    have embedded := actualJointBirthLineEquiv_lower_piece nextBound M roots H source (terminalInputLowerLast (i := i)) oldRoot.1
    rw [oldLine] at embedded
    rw [← owner, ← embedded, jointOutput_lower_terminal_root]
    have labelOld := terminalRootTransport_label
      (actualJointBirthLowerPiece_eq nextBound M roots H source (terminalInputLowerLast (i := i))) root
    have interfaceLabel := S.interfaceLineEquiv_label (terminalInputOldLast nextBound) (terminalInputWholeLast nextBound) adjacent root
    rw [nextLine, labelTop] at interfaceLabel
    have sameLabel : ((terminalInputLowerSequence source).pieces (terminalInputLowerLast (i := i))).1.labels oldRoot.1 =
        (actualJointBirthTop M roots).labels line := labelOld.trans interfaceLabel.symm
    unfold retainedRootConfiguration
    rw [paperConfigurationMeasurableEquiv_symm_apply]
    apply congrArg input.1
    apply Fin.ext
    rw [remark513CanonicalPhysicalNormalizedLineLabeling_apply_val]
    exact congrArg (fun label : ℕ => label - 1) sameLabel
  · let born : actualJointBirthTopBorn M roots H := ⟨line, retained⟩
    have owner := actualJointBirthLineEquiv_terminal nextBound M roots H source born
    rw [terminalBornOccurrence_val] at owner
    rw [← owner]
    exact actualPositiveLayerTruncationJointOutputChart_terminal M roots H source hd fA convention nextBound input born

end TerminalInput

section GainWeight

private theorem jointCorrectedBirthInput_eq_absoluteQ
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {G : Finset ℕ}
    (sequence : Section15StructuralSequence parameters ell G)
    (gain : InitialGainSet (Section15StructuralEngine.equation588CandidateMoleculeData sequence))
    {d : ℕ} (tau : PositiveLayerWidth) {epsilon : ℝ} (positive : 0 < epsilon)
    (fA : ApproximateOneParticleDensity d) (convention : InitialLinkBoundaryConvention)
    (initial : Configuration d
      (Section15StructuralEngine.equation588CandidateMoleculeData sequence).incidence.lineCount) :
    gain.factor d epsilon *
        sourcePieceUnsignedBirthInput sequence Identity.equivFin tau epsilon fA (fun _ => convention)
          (equation593InitialShearMeasurableEquiv Identity.equivFin (tau.1 : ℝ) initial) =
      |gain.associatedInputQ (by exact Nat.le_refl 1) Identity.equivFin tau fA
        (AdmissibleInitialLinkFactor.ofBoundary
          (Section15StructuralEngine.equation588CandidateMoleculeData_wellFormed sequence)
          Identity.equivFin epsilon (fun _ => convention)) initial| := by
  rw [sourcePieceUnsignedBirthInput_comp_initialShear sequence Identity.equivFin tau positive fA
    (fun _ => convention) initial]
  simp only [InitialGainSet.associatedInputQ, abs_mul,
    abs_of_pos (gain.factor_pos d positive), absoluteAssociatedInputQ]

variable {parameters : Proposition325Parameters}
  {i : PositiveCumulantLayerIndex parameters.L} {s : ℕ}
  (nextBound : i.1 + 1 ≤ parameters.L)
  (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
  (M : Definition57OneLayerMolecule (i.1 + 1))
  (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
  (topFull : M.molecule.data.IsFull)
  (topClause : MoleculeData.Definition320TruncationTopClause
    (parameters.fParameters (nextIndex i nextBound)) M.molecule.data M.molecule.wellFormed)
  (H : RetainedSets M.molecule.data.incidence.lineCount)
  (source : FullSource parameters i H.1)

private abbrev jointGainOriginalLower
    {parameters : Proposition325Parameters} {i : PositiveCumulantLayerIndex parameters.L}
    {G : Finset ℕ} (source : FullSource parameters i G) :=
  decoratedCandidate (normalizedSections parameters) source.1
private abbrev jointGainWhole := actualPositiveLayerTruncationDecorated nextBound M roots H source

include two topFull topClause in
private theorem actualJoint_originalGainFactor {d : ℕ} :
    (jointGainWhole nextBound M roots H source).gain.factor d parameters.epsilon =
      (jointGainOriginalLower source).gain.factor d parameters.epsilon := by
  have qualification := actualPositiveLayerTruncation_exactRepresentative
    nextBound two M roots topFull topClause H source
  rw [decoratedCandidate_gain_factor]
  exact congrArg (fun count => initialLinkFarFactor d parameters.epsilon ^ count) qualification.2.2.2

include two topFull topClause in
/-- Every original lower birth/H0/link input and literal top-born product
is the SAME actual corrected whole Q at the true joint birth chart. The
original isolated-gain cardinality is transported and spent exactly once.
This identity has no physical-support or desired-weight premise. -/
theorem actualPositiveLayerTruncationJointGainBirthInput_eq_correctedQ
    {d : ℕ} (fA : ApproximateOneParticleDensity d) (convention : InitialLinkBoundaryConvention)
    (initial : Configuration d (Section15StructuralEngine.equation588CandidateMoleculeData
      (actualJointBirthLowerSequence source)).incidence.lineCount)
    (born : actualJointBirthTopBorn M roots H → PhasePoint d) :
    (jointGainOriginalLower source).gain.factor d parameters.epsilon *
        sourcePieceUnsignedBirthInput (actualJointBirthLowerSequence source) Identity.equivFin
          parameters.tau parameters.epsilon fA (fun _ => convention)
          (equation593InitialShearMeasurableEquiv Identity.equivFin (parameters.tau.1 : ℝ) initial) *
        (∏ line : actualJointBirthTopBorn M roots H,
          |fA ((i.1 : ℝ≥0) * parameters.tau.1) (born line)|) =
      |(jointGainWhole nextBound M roots H source).gain.associatedInputQ
        (by exact Nat.le_refl 1) Identity.equivFin parameters.tau fA
        (AdmissibleInitialLinkFactor.ofBoundary
          (jointGainWhole nextBound M roots H source).molecule.wellFormed Identity.equivFin
          parameters.epsilon (fun _ => convention))
        (actualPositiveLayerTruncationJointBirthChart nextBound M roots H source (initial, born))| := by
  have gainRead := actualJoint_originalGainFactor nextBound two M roots topFull topClause H source (d := d)
  have birthRead := actualPositiveLayerTruncationJointBirthInput_eq_lower_mul_terminal
    nextBound M roots H source fA convention initial born
  calc
    _ = (jointGainWhole nextBound M roots H source).gain.factor d parameters.epsilon *
        (sourcePieceUnsignedBirthInput (actualJointBirthLowerSequence source) Identity.equivFin
          parameters.tau parameters.epsilon fA (fun _ => convention)
          (equation593InitialShearMeasurableEquiv Identity.equivFin (parameters.tau.1 : ℝ) initial) *
          (∏ line : actualJointBirthTopBorn M roots H,
            |fA ((i.1 : ℝ≥0) * parameters.tau.1) (born line)|)) := by
      rw [gainRead, mul_assoc]
    _ = (jointGainWhole nextBound M roots H source).gain.factor d parameters.epsilon *
        sourcePieceUnsignedBirthInput (actualJointBirthSequence nextBound M roots H source) Identity.equivFin
          parameters.tau parameters.epsilon fA (fun _ => convention)
          (equation593InitialShearMeasurableEquiv Identity.equivFin (parameters.tau.1 : ℝ)
            (actualPositiveLayerTruncationJointBirthChart nextBound M roots H source (initial, born))) :=
      congrArg (fun value => (jointGainWhole nextBound M roots H source).gain.factor d parameters.epsilon * value)
        birthRead.symm
    _ = _ := jointCorrectedBirthInput_eq_absoluteQ
      (actualJointBirthSequence nextBound M roots H source)
      (jointGainWhole nextBound M roots H source).gain parameters.tau parameters.epsilon_positive
      fA convention (actualPositiveLayerTruncationJointBirthChart nextBound M roots H source (initial, born))

-- This is only an intermediate pointwise indicator read. The actual joint
-- support theorem produces `physical`; it must never become a final-rate hypothesis.
include two topFull topClause in
private theorem actualJointGainBirthInput_eq_physicalQ
    {d : ℕ} (fA : ApproximateOneParticleDensity d) (convention : InitialLinkBoundaryConvention)
    (initial : Configuration d (Section15StructuralEngine.equation588CandidateMoleculeData
      (actualJointBirthLowerSequence source)).incidence.lineCount)
    (born : actualJointBirthTopBorn M roots H → PhasePoint d)
    (physical : actualPositiveLayerTruncationJointBirthChart nextBound M roots H source (initial, born) ∈
      definition73PhysicalLabeledReductionTimeSet
        (jointGainWhole nextBound M roots H source).molecule.data parameters.epsilon parameters.tau Identity.equivFin
        (definition73RealAssociatedTimeDomain (jointGainWhole nextBound M roots H source).molecule.data.layers parameters.tau)) :
    ENNReal.ofReal ((jointGainOriginalLower source).gain.factor d parameters.epsilon *
        sourcePieceUnsignedBirthInput (actualJointBirthLowerSequence source) Identity.equivFin
          parameters.tau parameters.epsilon fA (fun _ => convention)
          (equation593InitialShearMeasurableEquiv Identity.equivFin (parameters.tau.1 : ℝ) initial) *
        (∏ line : actualJointBirthTopBorn M roots H,
          |fA ((i.1 : ℝ≥0) * parameters.tau.1) (born line)|)) =
      (definition73PhysicalLabeledReductionTimeSet
        (jointGainWhole nextBound M roots H source).molecule.data parameters.epsilon parameters.tau Identity.equivFin
        (definition73RealAssociatedTimeDomain (jointGainWhole nextBound M roots H source).molecule.data.layers parameters.tau)).indicator
        (fun wholeInitial => ENNReal.ofReal
          |(jointGainWhole nextBound M roots H source).gain.associatedInputQ
            (by exact Nat.le_refl 1) Identity.equivFin parameters.tau fA
            (AdmissibleInitialLinkFactor.ofBoundary
              (jointGainWhole nextBound M roots H source).molecule.wellFormed Identity.equivFin
              parameters.epsilon (fun _ => convention)) wholeInitial|)
        (actualPositiveLayerTruncationJointBirthChart nextBound M roots H source (initial, born)) := by
  exact (congrArg ENNReal.ofReal
    (actualPositiveLayerTruncationJointGainBirthInput_eq_correctedQ
      nextBound two M roots topFull topClause H source fA convention initial born)).trans
    (Set.indicator_of_mem physical (fun wholeInitial => ENNReal.ofReal
      |(jointGainWhole nextBound M roots H source).gain.associatedInputQ
        (by exact Nat.le_refl 1) Identity.equivFin parameters.tau fA
        (AdmissibleInitialLinkFactor.ofBoundary
          (jointGainWhole nextBound M roots H source).molecule.wellFormed Identity.equivFin
          parameters.epsilon (fun _ => convention)) wholeInitial|)).symm

end GainWeight

section ActualSupport

private def supportNativeTransport {first second : LabeledMolecule} (same : first = second) :
    first.data.incidence.Line ≃ second.data.incidence.Line := by
  cases same
  exact Equiv.refl _

private theorem supportNativeTransport_apply {first second : LabeledMolecule}
    (same : first = second) (line : first.data.incidence.Line) :
    supportNativeTransport same line = same ▸ line := by
  cases same
  rfl

-- Equality of native pieces only transports their SAME physical input.
-- It does not assert physical support for a new trajectory or input.
private theorem physicalUniv_of_sameNativeInput
    {first second : LabeledMolecule} (same : first = second)
    {d : ℕ} {epsilon : ℝ} (tau : PositiveLayerWidth)
    (firstInput : Configuration d first.data.incidence.lineCount)
    (secondInput : Configuration d second.data.incidence.lineCount)
    (read : ∀ line : first.data.incidence.Line,
      secondInput (Identity.equivFin (supportNativeTransport same line)) =
        firstInput (Identity.equivFin line))
    (physical : firstInput ∈ definition73PhysicalLabeledReductionTimeSet first.data
      epsilon tau Identity.equivFin Set.univ) :
    secondInput ∈ definition73PhysicalLabeledReductionTimeSet second.data
      epsilon tau Identity.equivFin Set.univ := by
  cases same
  have sameInput : secondInput = firstInput := by
    funext particle
    simpa only [supportNativeTransport, Equiv.refl_apply, Equiv.apply_symm_apply] using
      read (Identity.equivFin.symm particle)
  rw [sameInput]
  exact physical

private def causalOriginalPieceInput
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {G : Finset ℕ}
    (S : Section15StructuralSequence parameters ell G)
    (full : ∀ piece, (S.pieces piece).1.data.IsFull)
    {d : ℕ} (hd : 2 ≤ d)
    (initial : Configuration d (equation588CandidateMoleculeData S).incidence.lineCount)
    (piece : PositiveCumulantLayerIndex ell.1) :
    Configuration d (S.pieces piece).1.data.incidence.lineCount :=
  fun particle => equation594SourcePieceAllOStage S (section5FullSourcePieceDeletion S full)
    Identity.equivFin
    (fun k => (section5FullSourcePieceDeletion S full k).deletion.transportNormalizedLineLabeling Identity.equivFin)
    hd parameters.epsilon_positive parameters.tau (piece.1 - 1)
      ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
        (Identity.equivFin (equation588PieceLineToCandidateRaw S piece (Identity.equivFin.symm particle)))

variable {parameters : Proposition325Parameters}
  {i : PositiveCumulantLayerIndex parameters.L} {s : ℕ}
  (nextBound : i.1 + 1 ≤ parameters.L)
  (M : Definition57OneLayerMolecule (i.1 + 1))
  (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
  (H : RetainedSets M.molecule.data.incidence.lineCount)
  (source : FullSource parameters i H.1)

private abbrev supportLower {parameters : Proposition325Parameters}
    {i : PositiveCumulantLayerIndex parameters.L} {G : Finset ℕ}
    (candidate : FullSource parameters i G) := actualJointBirthLowerSequence candidate
private abbrev supportWhole := actualJointBirthSequence nextBound M roots H source
private abbrev supportLast := equation587TerminalPositiveLayer (nextIndex i nextBound)

private theorem supportTerminalPiece_eq :
    ((supportWhole nextBound M roots H source).pieces (supportLast nextBound)).1 =
      actualJointBirthTop M roots :=
  appendPiece_terminal
    (Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1)
    nextBound (actualJointBirthTop M roots) M.isSingleLayerAt (supportLast nextBound)
    (by change ¬ i.1 + 1 ≤ i.1; omega)

-- The unchanged lower full certificate and actual top full certificate
-- produce every ordinary appended piece certificate internally.
private theorem actualSupportWholeFull (topFull : M.molecule.data.IsFull) :
    ∀ piece, ((supportWhole nextBound M roots H source).pieces piece).1.data.IsFull := by
  intro piece
  by_cases old : piece.1 ≤ i.1
  · let prior : PositiveCumulantLayerIndex i.1 :=
      ⟨piece.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp piece.2).1, old⟩⟩
    have pieceEq : actualJointBirthLowerPieceIndex nextBound prior = piece := Subtype.ext rfl
    rw [← pieceEq, actualJointBirthLowerPiece_eq]
    exact source.2 prior
  · have pieceEq : piece = supportLast nextBound := by
      apply Subtype.ext
      have bounded := (Finset.mem_Icc.mp piece.2).2
      change piece.1 = i.1 + 1
      change piece.1 ≤ i.1 + 1 at bounded
      omega
    rw [pieceEq, supportTerminalPiece_eq]
    exact topFull

private theorem causalLowerPiece_nativeInput
    (full : ∀ piece, ((supportWhole nextBound M roots H source).pieces piece).1.data.IsFull)
    {d : ℕ} (hd : 2 ≤ d)
    (initial : Configuration d (equation588CandidateMoleculeData (supportLower source)).incidence.lineCount)
    (born : actualJointBirthTopBorn M roots H → PhasePoint d)
    (piece : PositiveCumulantLayerIndex i.1)
    (line : ((supportLower source).pieces piece).1.data.incidence.Line) :
    causalOriginalPieceInput (supportWhole nextBound M roots H source) full hd
        (actualPositiveLayerTruncationJointBirthChart nextBound M roots H source (initial, born))
        (actualJointBirthLowerPieceIndex nextBound piece)
        (Identity.equivFin (actualJointBirthLowerPieceLine nextBound M roots H source piece line)) =
      causalOriginalPieceInput (supportLower source) source.2 hd initial piece (Identity.equivFin line) := by
  simp only [causalOriginalPieceInput, Equiv.symm_apply_apply]
  have before : piece.1 - 1 ≤ i.1 :=
    (Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2
  change equation594SourcePieceAllOStage (supportWhole nextBound M roots H source)
    (section5FullSourcePieceDeletion (supportWhole nextBound M roots H source) full)
    Identity.equivFin
    (fun k => (section5FullSourcePieceDeletion (supportWhole nextBound M roots H source) full k).deletion.transportNormalizedLineLabeling Identity.equivFin)
    hd parameters.epsilon_positive parameters.tau (piece.1 - 1) _
    (actualPositiveLayerTruncationJointBirthChart nextBound M roots H source (initial, born))
      (Identity.equivFin (equation588PieceLineToCandidateRaw (supportWhole nextBound M roots H source)
        (actualJointBirthLowerPieceIndex nextBound piece)
        (actualJointBirthLowerPieceLine nextBound M roots H source piece line))) = _
  rw [actualPositiveLayerTruncationJointBirthChart_causal_prefix nextBound M roots H source
    full hd (piece.1 - 1) before]
  rw [← actualJointBirthLineEquiv_lower_piece nextBound M roots H source piece line]
  exact actualJointBirthCoordinateEquiv_lower nextBound M roots H source _
    (equation588PieceLineToCandidateRaw (supportLower source) piece line)

private theorem causalLowerPiece_physicalInput
    (full : ∀ piece, ((supportWhole nextBound M roots H source).pieces piece).1.data.IsFull)
    {d : ℕ} (hd : 2 ≤ d)
    (initial : Configuration d (equation588CandidateMoleculeData (supportLower source)).incidence.lineCount)
    (born : actualJointBirthTopBorn M roots H → PhasePoint d)
    (piece : PositiveCumulantLayerIndex i.1)
    (physical : causalOriginalPieceInput (supportLower source) source.2 hd initial piece ∈
      definition73PhysicalLabeledReductionTimeSet ((supportLower source).pieces piece).1.data
        parameters.epsilon parameters.tau Identity.equivFin Set.univ) :
    causalOriginalPieceInput (supportWhole nextBound M roots H source) full hd
        (actualPositiveLayerTruncationJointBirthChart nextBound M roots H source (initial, born))
        (actualJointBirthLowerPieceIndex nextBound piece) ∈
      definition73PhysicalLabeledReductionTimeSet
        ((supportWhole nextBound M roots H source).pieces (actualJointBirthLowerPieceIndex nextBound piece)).1.data
        parameters.epsilon parameters.tau Identity.equivFin Set.univ := by
  apply physicalUniv_of_sameNativeInput
    (actualJointBirthLowerPiece_eq nextBound M roots H source piece).symm parameters.tau _ _ _ physical
  intro line
  have sameNative : supportNativeTransport
      (actualJointBirthLowerPiece_eq nextBound M roots H source piece).symm line =
      actualJointBirthLowerPieceLine nextBound M roots H source piece line := by
    rw [actualJointBirthLowerPieceLine_eq]
    exact supportNativeTransport_apply _ line
  rw [sameNative]
  exact causalLowerPiece_nativeInput nextBound M roots H source full hd initial born piece line

-- This is the needed refl-data particle reader of the published
-- isoTransport_segmentPieceEquiv_particle, specialized to this actual top.
-- The bottom native segment identifies its original particle owner.
private theorem topReindexedLine
    {d : ℕ} {gamma delta : RawTrajectory d M.molecule.data.incidence.lineCount}
    {particles : Equiv.Perm (Fin M.molecule.data.incidence.lineCount)}
    (conjugate : TrajectoryConjugate gamma delta particles)
    (actual : AssociatedTopologicalReduction M.molecule.data parameters.epsilon gamma parameters.tau.1)
    (line : M.molecule.data.incidence.Line) :
    (actual.isoTransport (MoleculeDataIso.refl M.molecule.data) conjugate M.molecule.wellFormed).lineParticleEquiv
        line = particles (actual.lineParticleEquiv line) := by
  let edge := (M.molecule.wellFormed.lineEndWellFormed.bottomEndOf line).1
  have moved := AssociatedTopologicalReduction.isoTransport_segmentPieceEquiv_particle
    (MoleculeDataIso.refl M.molecule.data) conjugate M.molecule.wellFormed actual
    (M.molecule.data.incidence.maximalOvSegmentOf edge)
  rw [(MoleculeDataIso.refl M.molecule.data).incidenceIso.cSkeletonEdgeEquiv_maximalOvSegmentOf,
    (actual.isoTransport (MoleculeDataIso.refl M.molecule.data) conjugate M.molecule.wellFormed).segmentPiece_particle_eq_lineParticle,
    actual.segmentPiece_particle_eq_lineParticle,
    M.molecule.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf] at moved
  have sameEdge : (MoleculeDataIso.refl M.molecule.data).incidenceIso.edgeEquiv edge = edge := rfl
  rw [sameEdge, M.molecule.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf] at moved
  exact moved

private theorem physicalCanonicalTop_to_native
    {d : ℕ} (current : Configuration d M.molecule.data.incidence.lineCount)
    (physical : current ∈ definition73PhysicalLabeledReductionTimeSet M.molecule.data
      parameters.epsilon parameters.tau (remark513CanonicalPhysicalNormalizedLineLabeling M s roots)
      Set.univ) :
    (fun particle => current (remark513CanonicalPhysicalNormalizedLineLabeling M s roots
      (Identity.equivFin.symm particle))) ∈
      definition73PhysicalLabeledReductionTimeSet (actualJointBirthTop M roots).data
        parameters.epsilon parameters.tau Identity.equivFin Set.univ := by
  let particles := (remark513CanonicalPhysicalNormalizedLineLabeling M s roots).symm.trans
    (Identity.equivFin : NormalizedLineLabeling M.molecule.data.incidence)
  obtain ⟨gamma, actual, initialized, named, _times⟩ := physical
  let delta := finiteLabelTrajectoryEquiv particles gamma
  have conjugate : TrajectoryConjugate gamma delta particles := by
    intro time particle
    change gamma time particle = gamma time (particles.symm (particles particle))
    rw [Equiv.symm_apply_apply]
  let moved := actual.isoTransport (MoleculeDataIso.refl M.molecule.data) conjugate M.molecule.wellFormed
  have movedNamed : moved.lineParticleEquiv = Identity.equivFin := by
    apply Equiv.ext
    intro line
    rw [topReindexedLine M conjugate actual line, named]
    change Identity.equivFin
      ((remark513CanonicalPhysicalNormalizedLineLabeling M s roots).symm
        (remark513CanonicalPhysicalNormalizedLineLabeling M s roots line)) = Identity.equivFin line
    rw [Equiv.symm_apply_apply]
  refine ⟨delta, moved, ?_, movedNamed, Set.mem_univ _⟩
  funext particle
  change gamma 0 (particles.symm particle) = _
  rw [initialized]
  rfl

private theorem causalTerminalPiece_physicalInput
    (full : ∀ piece, ((supportWhole nextBound M roots H source).pieces piece).1.data.IsFull)
    {d : ℕ} (hd : 2 ≤ d) (fA : ApproximateOneParticleDensity d)
    (convention : InitialLinkBoundaryConvention)
    (input : Configuration d M.molecule.data.incidence.lineCount × History source.1 d i.1 le_rfl)
    (initial : Configuration d (equation588CandidateMoleculeData (supportLower source)).incidence.lineCount)
    (fiber : equation594SourcePieceAllOStage (supportWhole nextBound M roots H source)
      (section5FullSourcePieceDeletion (supportWhole nextBound M roots H source) full)
      Identity.equivFin
      (fun k => (section5FullSourcePieceDeletion (supportWhole nextBound M roots H source) full k).deletion.transportNormalizedLineLabeling Identity.equivFin)
      hd parameters.epsilon_positive parameters.tau i.1 (Nat.le_succ i.1)
      (actualPositiveLayerTruncationJointBirthChart nextBound M roots H source
        (initial, fun line => input.1 (remark513CanonicalPhysicalNormalizedLineLabeling M s roots line.1))) =
        actualPositiveLayerTruncationJointOutputChart M roots H source hd fA convention nextBound input)
    (topPhysical : input.1 ∈ definition73PhysicalLabeledReductionTimeSet M.molecule.data
      parameters.epsilon parameters.tau (remark513CanonicalPhysicalNormalizedLineLabeling M s roots)
      Set.univ) :
    causalOriginalPieceInput (supportWhole nextBound M roots H source) full hd
        (actualPositiveLayerTruncationJointBirthChart nextBound M roots H source
          (initial, fun line => input.1 (remark513CanonicalPhysicalNormalizedLineLabeling M s roots line.1)))
        (supportLast nextBound) ∈
      definition73PhysicalLabeledReductionTimeSet
        ((supportWhole nextBound M roots H source).pieces (supportLast nextBound)).1.data
        parameters.epsilon parameters.tau Identity.equivFin Set.univ := by
  apply physicalUniv_of_sameNativeInput
    (supportTerminalPiece_eq nextBound M roots H source).symm parameters.tau _ _ _
    (physicalCanonicalTop_to_native M roots input.1 topPhysical)
  intro line
  change causalOriginalPieceInput (supportWhole nextBound M roots H source) full hd
      (actualPositiveLayerTruncationJointBirthChart nextBound M roots H source
        (initial, fun line => input.1 (remark513CanonicalPhysicalNormalizedLineLabeling M s roots line.1)))
      (supportLast nextBound)
      (Identity.equivFin (actualJointTerminalPieceLine nextBound M roots H source line)) = _
  simp only [causalOriginalPieceInput, Equiv.symm_apply_apply]
  change equation594SourcePieceAllOStage (supportWhole nextBound M roots H source)
    (section5FullSourcePieceDeletion (supportWhole nextBound M roots H source) full)
    Identity.equivFin
    (fun k => (section5FullSourcePieceDeletion (supportWhole nextBound M roots H source) full k).deletion.transportNormalizedLineLabeling Identity.equivFin)
    hd parameters.epsilon_positive parameters.tau i.1 _
    (actualPositiveLayerTruncationJointBirthChart nextBound M roots H source
      (initial, fun line => input.1 (remark513CanonicalPhysicalNormalizedLineLabeling M s roots line.1)))
    (Identity.equivFin (equation588PieceLineToCandidateRaw (supportWhole nextBound M roots H source)
      (supportLast nextBound) (actualJointTerminalPieceLine nextBound M roots H source line))) = _
  rw [fiber]
  exact actualPositiveLayerTruncationJointOutputChart_terminalPiece nextBound M roots H source
    hd fA convention input line

/-- ONE original current/history AE set controls EVERY original supported
lower predecessor. The SAME birth chart initial belongs to the original
whole physical time domain and is in the actual causal count=i raw fiber
over the SAME joint output. Neither conclusion is supplied as a premise. -/
theorem ae_actualJoint_everySupportedLowerPredecessor
    {d : ℕ} (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (convention : InitialLinkBoundaryConvention)
    (topFull : M.molecule.data.IsFull) :
    let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
    let lower := supportLower source
    let whole := supportWhole nextBound M roots H source
    let full := actualSupportWholeFull nextBound M roots H source topFull
    let deleted := section5FullSourcePieceDeletion lower source.2
    let wholeDeleted := section5FullSourcePieceDeletion whole full
    ∀ᵐ input : Configuration d M.molecule.data.incidence.lineCount × History source.1 d i.1 le_rfl ∂volume,
      input.1 ∈ definition73PhysicalLabeledReductionTimeSet M.molecule.data parameters.epsilon parameters.tau
        (remark513CanonicalPhysicalNormalizedLineLabeling M s roots) Set.univ →
      ∀ (output initial : Configuration d (equation588CandidateMoleculeData lower).incidence.lineCount),
        fullSourceHistoryCoordinates source.1 source.2
            (fun _ member => (Finset.mem_Icc.mp (H.2 member)).1) hd
            parameters.epsilon_positive parameters.tau fA (fun _ => convention) output =
          (Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration
            (Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1)
            (retainedRootConfiguration H input.1), input.2) →
        stage lower deleted Identity.equivFin (fun _ => Identity.equivFin) hd
          parameters.epsilon_positive parameters.tau i.1 le_rfl initial = output →
        (∀ piece, stage lower deleted Identity.equivFin (fun _ => Identity.equivFin) hd
          parameters.epsilon_positive parameters.tau (piece.1 - 1)
          ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial ∈
            pieceSupport lower piece (deleted piece) Identity.equivFin Identity.equivFin hd
              parameters.epsilon_positive parameters.tau) →
        let born := fun line : actualJointBirthTopBorn M roots H =>
          input.1 (remark513CanonicalPhysicalNormalizedLineLabeling M s roots line.1)
        let jointInitial := actualPositiveLayerTruncationJointBirthChart nextBound M roots H source (initial, born)
        equation594SourcePieceAllOStage whole wholeDeleted Identity.equivFin
          (fun piece => (wholeDeleted piece).deletion.transportNormalizedLineLabeling Identity.equivFin)
          hd parameters.epsilon_positive parameters.tau i.1 (Nat.le_succ i.1) jointInitial =
            actualPositiveLayerTruncationJointOutputChart M roots H source hd fA convention nextBound input ∧
        jointInitial ∈ definition73PhysicalLabeledReductionTimeSet (equation588CandidateMoleculeData whole)
          parameters.epsilon parameters.tau Identity.equivFin
          (definition73RealAssociatedTimeDomain (equation588CandidateMoleculeData whole).layers parameters.tau) := by
  dsimp only
  let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
  let lower := supportLower source
  let whole := supportWhole nextBound M roots H source
  let full := actualSupportWholeFull nextBound M roots H source topFull
  let deleted := section5FullSourcePieceDeletion lower source.2
  let wholeDeleted := section5FullSourcePieceDeletion whole full
  have wholeAE := (measurePreserving_actualPositiveLayerTruncationJointOutputChart
    M roots H source hd fA convention nextBound).quasiMeasurePreserving.ae
      (ae_wholeCausalPrefix_everyOriginalPhysicalPredecessor whole wholeDeleted Identity.equivFin
        (fun _ => Identity.equivFin) hd parameters.epsilon_positive parameters.tau i.1 (Nat.le_succ i.1))
  filter_upwards [wholeAE,
    section6_ae_actualPreviousHistory_everySupportedFiber_originalEndpoint
      parameters hd two f0 finite convention i H source]
    with input wholeGood endpoint
  intro topPhysical output initial read fiber supported
  obtain ⟨reductions, named, _gamma, _actual, _initialized, _actualNamed,
    _endpoint, stages, _histories, _roots, _joined⟩ := endpoint output initial read fiber supported
  let born := fun line : actualJointBirthTopBorn M roots H =>
    input.1 (remark513CanonicalPhysicalNormalizedLineLabeling M s roots line.1)
  let jointInitial := actualPositiveLayerTruncationJointBirthChart nextBound M roots H source (initial, born)
  have lowerFiber : equation594SourcePieceAllOStage lower deleted Identity.equivFin
      (fun piece => (deleted piece).deletion.transportNormalizedLineLabeling Identity.equivFin)
      hd parameters.epsilon_positive parameters.tau i.1 le_rfl initial = output :=
    (stages i.1 le_rfl).symm.trans fiber
  have assembly := actualPositiveLayerTruncationJointOutputChart_of_history_read
    M roots H source hd fA convention nextBound input output read
  have wholeFiber : equation594SourcePieceAllOStage whole wholeDeleted Identity.equivFin
      (fun piece => (wholeDeleted piece).deletion.transportNormalizedLineLabeling Identity.equivFin)
      hd parameters.epsilon_positive parameters.tau i.1 (Nat.le_succ i.1) jointInitial =
      actualPositiveLayerTruncationJointOutputChart M roots H source hd fA convention nextBound input := by
    change equation594SourcePieceAllOStage whole wholeDeleted Identity.equivFin
      (fun piece => (wholeDeleted piece).deletion.transportNormalizedLineLabeling Identity.equivFin)
      hd parameters.epsilon_positive parameters.tau i.1 (Nat.le_succ i.1)
      (actualPositiveLayerTruncationJointBirthChart nextBound M roots H source (initial, born)) = _
    rw [actualPositiveLayerTruncationJointBirthChart_causal_prefix nextBound M roots H source
      full hd i.1 le_rfl initial born, lowerFiber]
    exact assembly.symm
  refine ⟨wholeFiber, wholeGood jointInitial wholeFiber ?_⟩
  intro piece
  change causalOriginalPieceInput whole full hd jointInitial piece ∈ _
  by_cases old : piece.1 ≤ i.1
  · let prior : PositiveCumulantLayerIndex i.1 :=
      ⟨piece.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp piece.2).1, old⟩⟩
    have pieceEq : actualJointBirthLowerPieceIndex nextBound prior = piece := Subtype.ext rfl
    have lowerPhysical : causalOriginalPieceInput lower source.2 hd initial prior ∈
        definition73PhysicalLabeledReductionTimeSet (lower.pieces prior).1.data parameters.epsilon
          parameters.tau Identity.equivFin Set.univ := by
      have initialized := Definition322323GeometricDynamicsIntegral.geometricAllOTrajectory_zero
        (deleted prior) Identity.equivFin hd parameters.epsilon_positive parameters.tau
        (fun particle => stage lower deleted Identity.equivFin (fun _ => Identity.equivFin) hd
          parameters.epsilon_positive parameters.tau (prior.1 - 1)
          ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp prior.2).2) initial
          (Identity.equivFin (equation588PieceLineToCandidateRaw lower prior (Identity.equivFin.symm particle))))
      have originalPhysical : (fun particle => stage lower deleted Identity.equivFin (fun _ => Identity.equivFin)
          hd parameters.epsilon_positive parameters.tau (prior.1 - 1)
          ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp prior.2).2) initial
          (Identity.equivFin (equation588PieceLineToCandidateRaw lower prior (Identity.equivFin.symm particle)))) ∈
          definition73PhysicalLabeledReductionTimeSet (lower.pieces prior).1.data parameters.epsilon
            parameters.tau Identity.equivFin Set.univ :=
        ⟨_, reductions prior, initialized, named prior, Set.mem_univ _⟩
      have inputRead : causalOriginalPieceInput lower source.2 hd initial prior =
          (fun particle => stage lower deleted Identity.equivFin (fun _ => Identity.equivFin) hd
            parameters.epsilon_positive parameters.tau (prior.1 - 1)
            ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp prior.2).2) initial
            (Identity.equivFin (equation588PieceLineToCandidateRaw lower prior (Identity.equivFin.symm particle)))) := by
        funext particle
        exact congrFun (stages (prior.1 - 1)
          ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp prior.2).2)).symm
            (Identity.equivFin (equation588PieceLineToCandidateRaw lower prior (Identity.equivFin.symm particle)))
      exact inputRead.symm ▸ originalPhysical
    have lifted := causalLowerPiece_physicalInput nextBound M roots H source full hd initial born prior lowerPhysical
    rw [pieceEq] at lifted
    exact lifted
  · have pieceEq : piece = supportLast nextBound := by
      apply Subtype.ext
      have bounded := (Finset.mem_Icc.mp piece.2).2
      change piece.1 = i.1 + 1
      change piece.1 ≤ i.1 + 1 at bounded
      omega
    subst piece
    exact causalTerminalPiece_physicalInput nextBound M roots H source full hd fA convention
      input initial wholeFiber topPhysical

end ActualSupport

section HistoryWeight

private theorem jointWeightRetainedPositive {q : ℕ} (H : RetainedSets q) :
    ∀ label ∈ H.1, 1 ≤ label :=
  fun _ member => (Finset.mem_Icc.mp (H.2 member)).1

private theorem jointOfRealTsum_le_tsumOfReal {X : Type*} (weight : X → ℝ)
    (nonnegative : ∀ point, 0 ≤ weight point) :
    ENNReal.ofReal (∑' point, weight point) ≤ ∑' point, ENNReal.ofReal (weight point) := by
  by_cases summable : Summable weight
  · exact (ENNReal.ofReal_tsum_of_nonneg nonnegative summable).le
  · rw [tsum_eq_zero_of_not_summable summable, ENNReal.ofReal_zero]
    exact bot_le

section TopCurrent
variable {ell s : ℕ} (M : Definition57OneLayerMolecule ell)
  (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
  (H : RetainedSets M.molecule.data.incidence.lineCount)

private def jointWeightTopPaperNames :
    (actualJointBirthTop M roots).data.incidence.Line ≃
      Definition46ParticleLabel M.molecule.data.incidence.lineCount :=
  Equiv.ofBijective (fun line => ⟨(actualJointBirthTop M roots).labels line, by
    have member := ((actualJointBirthTop M roots).labels.mem_labelSet
      ((actualJointBirthTop M roots).labels line)).mpr ⟨line, rfl⟩
    rw [remark513CanonicalOneLayerNormalizedLabelSet M s roots] at member
    change (actualJointBirthTop M roots).labels line ∈
      Finset.Icc 1 M.molecule.data.incidence.particleLineNumber at member
    rw [M.molecule.data.incidence.particleLineNumber_eq_lineCount] at member
    exact member⟩) ⟨by
    intro first second same
    exact (actualJointBirthTop M roots).labels.injective (congrArg Subtype.val same), by
    intro label
    have member : label.1 ∈ (actualJointBirthTop M roots).labels.labelSet := by
      rw [remark513CanonicalOneLayerNormalizedLabelSet M s roots]
      change label.1 ∈ Finset.Icc 1 M.molecule.data.incidence.particleLineNumber
      rw [M.molecule.data.incidence.particleLineNumber_eq_lineCount]
      exact label.2
    obtain ⟨line, named⟩ := ((actualJointBirthTop M roots).labels.mem_labelSet label.1).mp member
    exact ⟨line, Subtype.ext named⟩⟩

private theorem jointWeightTopPaperNames_phase {d : ℕ}
    (current : Configuration d M.molecule.data.incidence.lineCount)
    (line : (actualJointBirthTop M roots).data.incidence.Line) :
    current (remark513CanonicalPhysicalNormalizedLineLabeling M s roots line) =
      (paperConfigurationMeasurableEquiv d M.molecule.data.incidence.lineCount).symm current
        (jointWeightTopPaperNames M roots line) := by
  rw [paperConfigurationMeasurableEquiv_symm_apply]
  apply congrArg current
  apply Fin.ext
  change (remark513CanonicalPhysicalNormalizedLineLabeling M s roots line).1 =
    (jointWeightTopPaperNames M roots line).1 - 1
  rw [remark513CanonicalPhysicalNormalizedLineLabeling_apply_val]
  rfl

/-- The actual native TopBorn factors at the SAME physical current are
exactly the original retained-complement tensor. Canonical normalization
supplies the full label bijection; no phase-matching premise is used. -/
theorem actualJointTopBornProduct_eq_retainedComplementTensor
    {d : ℕ} (factor : PhasePoint d → ℝ)
    (current : Configuration d M.molecule.data.incidence.lineCount) :
    (∏ line : actualJointBirthTopBorn M roots H,
      |factor (current (remark513CanonicalPhysicalNormalizedLineLabeling M s roots line.1))|) =
      retainedComplementTensor H factor current := by
  let fullFactor := fun line : (actualJointBirthTop M roots).data.incidence.Line =>
    if (actualJointBirthTop M roots).labels line ∈ H.1 then (1 : ℝ)
      else |factor (current (remark513CanonicalPhysicalNormalizedLineLabeling M s roots line))|
  have retainedOne :
      (∏ line : {line : (actualJointBirthTop M roots).data.incidence.Line //
          (actualJointBirthTop M roots).labels line ∈ H.1}, fullFactor line.1) = 1 := by
    apply Finset.prod_eq_one
    intro line _
    exact ite_eq_left line.2
  have bornRead : (∏ line : actualJointBirthTopBorn M roots H, fullFactor line.1) =
      ∏ line : actualJointBirthTopBorn M roots H,
        |factor (current (remark513CanonicalPhysicalNormalizedLineLabeling M s roots line.1))| := by
    apply Finset.prod_congr rfl
    intro line _
    exact ite_eq_right line.2
  have partition := Fintype.prod_subtype_mul_prod_subtype
    (fun line : (actualJointBirthTop M roots).data.incidence.Line =>
      (actualJointBirthTop M roots).labels line ∈ H.1) fullFactor
  have nativeProduct :
      (∏ line : actualJointBirthTopBorn M roots H,
        |factor (current (remark513CanonicalPhysicalNormalizedLineLabeling M s roots line.1))|) =
        ∏ line : (actualJointBirthTop M roots).data.incidence.Line, fullFactor line := by
    calc
      _ = ∏ line : actualJointBirthTopBorn M roots H, fullFactor line.1 := bornRead.symm
      _ = (∏ line : {line : (actualJointBirthTop M roots).data.incidence.Line //
              (actualJointBirthTop M roots).labels line ∈ H.1}, fullFactor line.1) *
          ∏ line : actualJointBirthTopBorn M roots H, fullFactor line.1 := by
        rw [retainedOne, one_mul]
      _ = _ := partition
  rw [nativeProduct]
  change (∏ line, fullFactor line) =
    ∏ label : Definition46ParticleLabel M.molecule.data.incidence.lineCount,
      if label.1 ∈ H.1 then 1 else
        |factor ((paperConfigurationMeasurableEquiv d M.molecule.data.incidence.lineCount).symm current label)|
  refine Fintype.prod_equiv (jointWeightTopPaperNames M roots) _ _ ?_
  intro line
  change (if (actualJointBirthTop M roots).labels line ∈ H.1 then 1 else
      |factor (current (remark513CanonicalPhysicalNormalizedLineLabeling M s roots line))|) =
    if (actualJointBirthTop M roots).labels line ∈ H.1 then 1 else
      |factor ((paperConfigurationMeasurableEquiv d M.molecule.data.incidence.lineCount).symm current
        (jointWeightTopPaperNames M roots line))|
  split_ifs
  · rfl
  · exact congrArg (fun point : PhasePoint d => |factor point|)
      (jointWeightTopPaperNames_phase M roots current line)

end TopCurrent

variable {parameters : Proposition325Parameters}
  {i : PositiveCumulantLayerIndex parameters.L} {s : ℕ}
  (nextBound : i.1 + 1 ≤ parameters.L)
  (M : Definition57OneLayerMolecule (i.1 + 1))
  (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
  (H : RetainedSets M.molecule.data.incidence.lineCount)
  (source : FullSource parameters i H.1)

/-- At the actual joint output chart, the SAME original lower geometric
history times its current complement is bounded by the ENNReal sum over
ALL original lower geometric predecessors. Every summand keeps its literal
piece-support indicator, original T1 birth input and one original gain.
No support, finite-fiber, summability or desired bound is a premise. -/
theorem actualPositiveLayerTruncationJointHistory_mul_complement_le_rawFiber
    {d : ℕ} (hd : 2 ≤ d) (fA : ApproximateOneParticleDensity d)
    (convention : InitialLinkBoundaryConvention)
    (input : Configuration d M.molecule.data.incidence.lineCount × History source.1 d i.1 le_rfl) :
    let lower := actualJointBirthLowerSequence source
    let deleted := section5FullSourcePieceDeletion lower source.2
    let lowerStage := Section5GeometricSourceStages.stage lower deleted Identity.equivFin
      (fun _ => Identity.equivFin) hd parameters.epsilon_positive parameters.tau
    let supported := {initial | ∀ piece, lowerStage (piece.1 - 1)
      ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial ∈
        pieceSupport lower piece (deleted piece) Identity.equivFin Identity.equivFin hd
          parameters.epsilon_positive parameters.tau}
    let lowerOutput := ((actualJointBirthCoordinateEquiv nextBound M roots H source).symm
      (actualPositiveLayerTruncationJointOutputChart M roots H source hd fA convention nextBound input)).1
    let bornProduct := ∏ line : actualJointBirthTopBorn M roots H,
      |fA ((i.1 : ℝ≥0) * parameters.tau.1)
        (input.1 (remark513CanonicalPhysicalNormalizedLineLabeling M s roots line.1))|
    ENNReal.ofReal
      (geometricHistoryKernel source.1 source.2 (jointWeightRetainedPositive H) hd
        parameters.epsilon_positive parameters.tau fA (fun _ => convention) i.1 le_rfl
        (Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration
          (Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1)
          (retainedRootConfiguration H input.1), input.2) *
        retainedComplementTensor H (fA ((i.1 : ℝ≥0) * parameters.tau.1)) input.1) ≤
      (∏ piece : PositiveCumulantLayerIndex i.1,
        ENNReal.ofReal (associatedIntegralEpsilonFactor d (lower.pieces piece).1.data parameters.epsilon)) *
      ∑' initial : {initial // lowerStage i.1 le_rfl initial = lowerOutput},
        ENNReal.ofReal (supported.indicator
          (fun initial => (decoratedCandidate (normalizedSections parameters) source.1).gain.factor d parameters.epsilon *
            sourcePieceUnsignedBirthInput lower Identity.equivFin parameters.tau parameters.epsilon fA
              (fun _ => convention)
              (equation593InitialShearMeasurableEquiv Identity.equivFin (parameters.tau.1 : ℝ) initial) *
            bornProduct) initial.1) := by
  let lower := actualJointBirthLowerSequence source
  let deleted := section5FullSourcePieceDeletion lower source.2
  let lowerStage := Section5GeometricSourceStages.stage lower deleted Identity.equivFin
    (fun _ => Identity.equivFin) hd parameters.epsilon_positive parameters.tau
  let supported := {initial | ∀ piece, lowerStage (piece.1 - 1)
    ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial ∈
      pieceSupport lower piece (deleted piece) Identity.equivFin Identity.equivFin hd
        parameters.epsilon_positive parameters.tau}
  let lowerOutput := ((actualJointBirthCoordinateEquiv nextBound M roots H source).symm
    (actualPositiveLayerTruncationJointOutputChart M roots H source hd fA convention nextBound input)).1
  let Fiber := {initial // lowerStage i.1 le_rfl initial = lowerOutput}
  let bornProduct := ∏ line : actualJointBirthTopBorn M roots H,
    |fA ((i.1 : ℝ≥0) * parameters.tau.1)
      (input.1 (remark513CanonicalPhysicalNormalizedLineLabeling M s roots line.1))|
  let density := fun phase => (decoratedCandidate (normalizedSections parameters) source.1).gain.factor d parameters.epsilon *
    sourcePieceUnsignedBirthInput lower Identity.equivFin parameters.tau parameters.epsilon fA (fun _ => convention) phase
  let eps := ∏ piece : PositiveCumulantLayerIndex i.1,
    associatedIntegralEpsilonFactor d (lower.pieces piece).1.data parameters.epsilon
  let base := fun initial : Fiber => supported.indicator
    (fun initial => density (equation593InitialShearMeasurableEquiv Identity.equivFin (parameters.tau.1 : ℝ) initial)) initial.1
  let summand := fun initial : Fiber => supported.indicator
    (fun initial => density (equation593InitialShearMeasurableEquiv Identity.equivFin (parameters.tau.1 : ℝ) initial) * bornProduct) initial.1
  let literal := (Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration
    (Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1)
    (retainedRootConfiguration H input.1), input.2)
  let kernel := geometricHistoryKernel source.1 source.2 (jointWeightRetainedPositive H) hd
    parameters.epsilon_positive parameters.tau fA (fun _ => convention) i.1 le_rfl
  have historyRead := actualPositiveLayerTruncationJointOutputChart_history
    M roots H source hd fA convention nextBound input
  have kernelRead := fullSource_geometricHistory_eq_operatorProduct source.1 source.2
    (jointWeightRetainedPositive H) hd parameters.epsilon_positive parameters.tau fA (fun _ => convention) lowerOutput
  rw [historyRead] at kernelRead
  have realRead : kernel literal = eps * ∑' initial : Fiber, base initial := by
    change kernel literal = eps * operatorProduct lower deleted Identity.equivFin
      (fun _ => Identity.equivFin) hd parameters.epsilon_positive parameters.tau density lowerOutput at kernelRead
    rw [operatorProduct_eq_rawFiber] at kernelRead
    exact kernelRead
  have bornRead : bornProduct = retainedComplementTensor H (fA ((i.1 : ℝ≥0) * parameters.tau.1)) input.1 :=
    actualJointTopBornProduct_eq_retainedComplementTensor M roots H _ input.1
  have realProduct : kernel literal * retainedComplementTensor H
      (fA ((i.1 : ℝ≥0) * parameters.tau.1)) input.1 = eps * ∑' initial : Fiber, summand initial := by
    rw [realRead, ← bornRead]
    calc
      _ = eps * ((∑' initial : Fiber, base initial) * bornProduct) := mul_assoc _ _ _
      _ = eps * (∑' initial : Fiber, base initial * bornProduct) := by rw [tsum_mul_right]
      _ = eps * ∑' initial : Fiber, summand initial := by
        apply congrArg (fun value => eps * value)
        apply tsum_congr
        intro initial
        by_cases member : initial.1 ∈ supported
        · simp only [base, summand, Set.indicator_of_mem member]
        · simp only [base, summand, Set.indicator_of_notMem member, zero_mul]
  have bornNonnegative : 0 ≤ bornProduct :=
    Finset.prod_nonneg (fun _ _ => abs_nonneg _)
  have summandNonnegative (initial : Fiber) : 0 ≤ summand initial := by
    apply Set.indicator_nonneg
    intro raw _
    apply mul_nonneg _ bornNonnegative
    apply mul_nonneg ((decoratedCandidate (normalizedSections parameters) source.1).gain.factor_pos
      d parameters.epsilon_positive).le
    rw [sourcePieceUnsignedBirthInput_comp_initialShear lower Identity.equivFin parameters.tau
      parameters.epsilon_positive fA (fun _ => convention) raw]
    exact abs_nonneg _
  have epsNonnegative : 0 ≤ eps :=
    Finset.prod_nonneg (fun _ _ => (associatedIntegralEpsilonFactor_pos parameters.epsilon_positive).le)
  have epsRead : ENNReal.ofReal eps = ∏ piece : PositiveCumulantLayerIndex i.1,
      ENNReal.ofReal (associatedIntegralEpsilonFactor d (lower.pieces piece).1.data parameters.epsilon) :=
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => (associatedIntegralEpsilonFactor_pos parameters.epsilon_positive).le)
  change ENNReal.ofReal (kernel literal * retainedComplementTensor H
      (fA ((i.1 : ℝ≥0) * parameters.tau.1)) input.1) ≤
    (∏ piece : PositiveCumulantLayerIndex i.1,
      ENNReal.ofReal (associatedIntegralEpsilonFactor d (lower.pieces piece).1.data parameters.epsilon)) *
      ∑' initial : Fiber, ENNReal.ofReal (summand initial)
  rw [realProduct, ENNReal.ofReal_mul epsNonnegative, epsRead]
  exact mul_le_mul_right (jointOfRealTsum_le_tsumOfReal summand summandNonnegative) _

end HistoryWeight

-- Private analytic step of the actual supported predecessor injection.
private theorem supportedRawFiber_le_wholeRawFiber
    {Lower Whole : Type*} (lowerFlow : Lower → Lower) (wholeFlow : Whole → Whole)
    (lowerOutput : Lower) (wholeOutput : Whole) (supported : Set Lower)
    (input : Lower → Whole) (injective : Function.Injective input)
    (commutes : ∀ initial, lowerFlow initial = lowerOutput → initial ∈ supported →
      wholeFlow (input initial) = wholeOutput)
    (lowerWeight : Lower → ℝ≥0∞) (wholeWeight : Whole → ℝ≥0∞)
    (weights : ∀ initial, lowerFlow initial = lowerOutput → initial ∈ supported →
      lowerWeight initial ≤ wholeWeight (input initial)) :
    (∑' predecessor : {initial // lowerFlow initial = lowerOutput},
      supported.indicator lowerWeight predecessor.1) ≤
      ∑' predecessor : {initial // wholeFlow initial = wholeOutput}, wholeWeight predecessor.1 := by
  let good : Set {initial // lowerFlow initial = lowerOutput} :=
    {predecessor | predecessor.1 ∈ supported}
  let lift : good → {initial // wholeFlow initial = wholeOutput} :=
    fun predecessor => ⟨input predecessor.1.1,
      commutes predecessor.1.1 predecessor.1.2 predecessor.2⟩
  have liftInjective : Function.Injective lift := by
    intro first second same
    apply Subtype.ext
    apply Subtype.ext
    exact injective (congrArg Subtype.val same)
  have restricted :
      (∑' predecessor : {initial // lowerFlow initial = lowerOutput},
        supported.indicator lowerWeight predecessor.1) =
        ∑' predecessor : good, lowerWeight predecessor.1.1 := by
    change (∑' predecessor : {initial // lowerFlow initial = lowerOutput},
      supported.indicator lowerWeight predecessor.1) =
      ∑' predecessor : good,
        (fun predecessor : {initial // lowerFlow initial = lowerOutput} => lowerWeight predecessor.1)
          predecessor.1
    rw [tsum_subtype good (fun predecessor : {initial // lowerFlow initial = lowerOutput} =>
      lowerWeight predecessor.1)]
    apply tsum_congr
    intro predecessor
    by_cases inside : predecessor.1 ∈ supported
    · rw [Set.indicator_of_mem inside, Set.indicator_of_mem (show predecessor ∈ good from inside)]
    · rw [Set.indicator_of_notMem inside, Set.indicator_of_notMem (show predecessor ∉ good from inside)]
  rw [restricted]
  exact (ENNReal.tsum_le_tsum (fun predecessor : good =>
    weights predecessor.1.1 predecessor.1.2 predecessor.2)).trans
      (ENNReal.tsum_comp_le_tsum_of_injective liftInjective
        (fun predecessor : {initial // wholeFlow initial = wholeOutput} => wholeWeight predecessor.1))

section OriginalPaperJoint

private theorem jointPaperRetainedPositive {q : ℕ} (H : RetainedSets q) :
    ∀ label ∈ H.1, 1 ≤ label :=
  fun _ member => (Finset.mem_Icc.mp (H.2 member)).1

private theorem jointPaperEqualCarrier_preserving {first second : Finset ℕ}
    (same : first = second) (d : ℕ) :
    MeasurePreserving
      (fun phases : LabelConfiguration d second => fun label : {label : ℕ // label ∈ first} =>
        phases ⟨label.1, Eq.mp (congrArg (fun carrier : Finset ℕ => label.1 ∈ carrier) same) label.2⟩)
      volume volume := by
  subst second
  exact MeasurePreserving.id _

private theorem ae_actualJoint_paperHistory_nonnegative_le_geometric
    {parameters : Proposition325Parameters}
    {i : PositiveCumulantLayerIndex parameters.L} {d q : ℕ}
    (H : RetainedSets q) (source : FullSource parameters i H.1)
    (hd : 2 ≤ d) (fA : ApproximateOneParticleDensity d)
    (convention : InitialLinkBoundaryConvention) :
    ∀ᵐ input : Configuration d q × History source.1 d i.1 le_rfl ∂volume,
      let literal := (Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration
        (Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1)
        (retainedRootConfiguration H input.1), input.2)
      0 ≤ paperHistoryKernel source.1 source.2 (jointPaperRetainedPositive H) hd
          parameters.epsilon_positive parameters.tau fA (fun _ => convention) i.1 le_rfl literal ∧
        paperHistoryKernel source.1 source.2 (jointPaperRetainedPositive H) hd
            parameters.epsilon_positive parameters.tau fA (fun _ => convention) i.1 le_rfl literal ≤
          geometricHistoryKernel source.1 source.2 (jointPaperRetainedPositive H) hd
            parameters.epsilon_positive parameters.tau fA (fun _ => convention) i.1 le_rfl literal := by
  let regular := Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1
  let terminal := Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration regular (d := d)
  let Past := History source.1 d i.1 le_rfl
  have terminalPreserving : MeasurePreserving terminal volume volume :=
    jointPaperEqualCarrier_preserving regular.terminalRoot_eq d
  have terminalJoint : MeasureTheory.QuasiMeasurePreserving (Prod.map terminal (id : Past → Past)) volume volume :=
    MeasureTheory.QuasiMeasurePreserving.prodMap terminalPreserving.quasiMeasurePreserving
      (MeasurePreserving.id (volume : Measure Past)).quasiMeasurePreserving
  have retainedJoint : MeasureTheory.QuasiMeasurePreserving
      (Prod.map (retainedRootConfiguration (d := d) H) (id : Past → Past)) volume volume :=
    MeasureTheory.QuasiMeasurePreserving.prodMap (retainedRoot_quasiMeasurePreserving H)
      (MeasurePreserving.id (volume : Measure Past)).quasiMeasurePreserving
  have comparison := ae_paperHistoryKernel_geometric_comparison source.1 source.2
    (jointPaperRetainedPositive H) hd parameters.epsilon_positive parameters.tau fA
    (fun _ => convention) i.1 le_rfl
  exact retainedJoint.ae (terminalJoint.ae comparison)

end OriginalPaperJoint

section EpsilonRead

private theorem jointFull_nonrootEpsilonFactor_eq_root_mul_all
    (d : ℕ) (data : MoleculeData) (wf : data.WellFormed) (full : data.IsFull)
    {epsilon : ℝ} (positive : 0 < epsilon) :
    ENNReal.ofReal (associatedIntegralEpsilonFactor d data epsilon) =
      ENNReal.ofReal (epsilon ^ ((d - 1) * Fintype.card (RootLine data.layers))) *
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) := by
  rw [← ENNReal.ofReal_mul (pow_pos positive _).le]
  apply congrArg ENNReal.ofReal
  have algebra := proposition75_full_epsilon_prefactor_algebra d data wf full
    (Equiv.refl (RootLine data.layers)) positive
  rw [definition75_nonrootCarrier_card_eq_nonrootLineNumber] at algebra
  have rootExponent : (((d - 1 : ℕ) : ℤ) * (Fintype.card (RootLine data.layers) : ℤ)) =
      (((d - 1) * Fintype.card (RootLine data.layers) : ℕ) : ℤ) := by
    norm_cast
  rw [rootExponent, zpow_natCast] at algebra
  calc
    associatedIntegralEpsilonFactor d data epsilon =
        epsilon ^ (-((d - 1 : ℕ) : ℤ) * (data.layers.nonrootLineNumber : ℤ)) := by
      unfold associatedIntegralEpsilonFactor associatedIntegralEpsilonExponent
      congr 1
      push_cast
      ring
    _ = _ := algebra.symm

variable {parameters : Proposition325Parameters}
  {i : PositiveCumulantLayerIndex parameters.L} {s : ℕ}
  (nextBound : i.1 + 1 ≤ parameters.L)
  (M : Definition57OneLayerMolecule (i.1 + 1))
  (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
  (H : RetainedSets M.molecule.data.incidence.lineCount)
  (source : FullSource parameters i H.1)

private theorem jointEpsilonTerminalPiece_eq :
    ((actualJointBirthSequence nextBound M roots H source).pieces
      (equation587TerminalPositiveLayer (nextIndex i nextBound))).1 =
        actualJointBirthTop M roots :=
  appendPiece_terminal
    (Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1)
    nextBound (actualJointBirthTop M roots) M.isSingleLayerAt
    (equation587TerminalPositiveLayer (nextIndex i nextBound))
    (by change ¬ i.1 + 1 ≤ i.1; omega)

private theorem actualJoint_nonrootEpsilonFactor_eq_top_mul_lower (d : ℕ) :
    associatedIntegralEpsilonFactor d
        (Section15StructuralEngine.equation588CandidateMoleculeData
          (actualJointBirthSequence nextBound M roots H source)) parameters.epsilon =
      associatedIntegralEpsilonFactor d M.molecule.data parameters.epsilon *
        associatedIntegralEpsilonFactor d
          (Section15StructuralEngine.equation588CandidateMoleculeData (actualJointBirthLowerSequence source))
          parameters.epsilon := by
  let whole := actualJointBirthSequence nextBound M roots H source
  let lower := actualJointBirthLowerSequence source
  have wholeFactor := (Classical.choose_spec
    (Boltzmann.HardSphere.Section15StructuralEngine.Section5SpliceMeasure.structuralSplice_nonrootVolume_epsilon_and_finalShear whole d parameters.epsilon
      parameters.epsilon_positive)).2.2.1
  have lowerFactor := (Classical.choose_spec
    (Boltzmann.HardSphere.Section15StructuralEngine.Section5SpliceMeasure.structuralSplice_nonrootVolume_epsilon_and_finalShear lower d parameters.epsilon
      parameters.epsilon_positive)).2.2.1
  let pieceWeight := fun piece : PositiveCumulantLayerIndex (i.1 + 1) =>
    associatedIntegralEpsilonFactor d (whole.pieces piece).1.data parameters.epsilon
  let oldWeight := fun piece : PositiveCumulantLayerIndex i.1 =>
    associatedIntegralEpsilonFactor d (lower.pieces piece).1.data parameters.epsilon
  have oldRead (index : Fin i.1) :
      pieceWeight ((paperParticleLabelEquivFin (i.1 + 1)).symm index.castSucc) =
        oldWeight ((paperParticleLabelEquivFin i.1).symm index) := by
    have included : (paperParticleLabelEquivFin (i.1 + 1)).symm index.castSucc =
        actualJointBirthLowerPieceIndex nextBound ((paperParticleLabelEquivFin i.1).symm index) :=
      Subtype.ext rfl
    change associatedIntegralEpsilonFactor d
        (whole.pieces ((paperParticleLabelEquivFin (i.1 + 1)).symm index.castSucc)).1.data parameters.epsilon = _
    rw [included, actualJointBirthLowerPiece_eq]
  have lastRead : pieceWeight ((paperParticleLabelEquivFin (i.1 + 1)).symm (Fin.last i.1)) =
      associatedIntegralEpsilonFactor d M.molecule.data parameters.epsilon := by
    have last : (paperParticleLabelEquivFin (i.1 + 1)).symm (Fin.last i.1) =
        equation587TerminalPositiveLayer (nextIndex i nextBound) := Subtype.ext rfl
    change associatedIntegralEpsilonFactor d
      (whole.pieces ((paperParticleLabelEquivFin (i.1 + 1)).symm (Fin.last i.1))).1.data parameters.epsilon = _
    rw [last, jointEpsilonTerminalPiece_eq]
    rfl
  have pieceProduct : (∏ piece, pieceWeight piece) =
      associatedIntegralEpsilonFactor d M.molecule.data parameters.epsilon * ∏ piece, oldWeight piece := by
    calc
      _ = ∏ index : Fin (i.1 + 1), pieceWeight ((paperParticleLabelEquivFin (i.1 + 1)).symm index) :=
        ((paperParticleLabelEquivFin (i.1 + 1)).symm.prod_comp pieceWeight).symm
      _ = (∏ index : Fin i.1,
            pieceWeight ((paperParticleLabelEquivFin (i.1 + 1)).symm index.castSucc)) *
          pieceWeight ((paperParticleLabelEquivFin (i.1 + 1)).symm (Fin.last i.1)) :=
        Fin.prod_univ_castSucc _
      _ = (∏ index : Fin i.1, oldWeight ((paperParticleLabelEquivFin i.1).symm index)) *
          associatedIntegralEpsilonFactor d M.molecule.data parameters.epsilon := by
        rw [lastRead]
        exact congrArg (fun value => value * associatedIntegralEpsilonFactor d M.molecule.data parameters.epsilon)
          (Finset.prod_congr rfl (fun index _ => oldRead index))
      _ = associatedIntegralEpsilonFactor d M.molecule.data parameters.epsilon *
          ∏ index : Fin i.1, oldWeight ((paperParticleLabelEquivFin i.1).symm index) :=
        mul_comm _ _
      _ = _ := congrArg
        (fun value : ℝ => associatedIntegralEpsilonFactor d M.molecule.data parameters.epsilon * value)
        ((paperParticleLabelEquivFin i.1).symm.prod_comp oldWeight)
  calc
    _ = ∏ piece, pieceWeight piece := wholeFactor
    _ = associatedIntegralEpsilonFactor d M.molecule.data parameters.epsilon * ∏ piece, oldWeight piece := pieceProduct
    _ = _ := by rw [← lowerFactor]

private theorem actualJoint_nonrootEpsilonFactor_eq_top_mul_pieceProduct (d : ℕ) :
    associatedIntegralEpsilonFactor d
      (Section15StructuralEngine.equation588CandidateMoleculeData
        (actualJointBirthSequence nextBound M roots H source)) parameters.epsilon =
      associatedIntegralEpsilonFactor d M.molecule.data parameters.epsilon *
        ∏ piece : PositiveCumulantLayerIndex i.1,
          associatedIntegralEpsilonFactor d ((actualJointBirthLowerSequence source).pieces piece).1.data
            parameters.epsilon := by
  have lowerFactor := (Classical.choose_spec
    (Boltzmann.HardSphere.Section15StructuralEngine.Section5SpliceMeasure.structuralSplice_nonrootVolume_epsilon_and_finalShear (actualJointBirthLowerSequence source)
      d parameters.epsilon parameters.epsilon_positive)).2.2.1
  rw [actualJoint_nonrootEpsilonFactor_eq_top_mul_lower nextBound M roots H source d, lowerFactor]

private theorem actualJoint_nonrootEpsilonFactor_ofReal_eq_top_mul_pieceProduct (d : ℕ) :
    ENNReal.ofReal (associatedIntegralEpsilonFactor d
      (Section15StructuralEngine.equation588CandidateMoleculeData
        (actualJointBirthSequence nextBound M roots H source)) parameters.epsilon) =
      ENNReal.ofReal (associatedIntegralEpsilonFactor d M.molecule.data parameters.epsilon) *
        ∏ piece : PositiveCumulantLayerIndex i.1, ENNReal.ofReal
          (associatedIntegralEpsilonFactor d ((actualJointBirthLowerSequence source).pieces piece).1.data
            parameters.epsilon) := by
  rw [actualJoint_nonrootEpsilonFactor_eq_top_mul_pieceProduct nextBound M roots H source d,
    ENNReal.ofReal_mul (associatedIntegralEpsilonFactor_pos parameters.epsilon_positive).le]
  congr 1
  exact ENNReal.ofReal_prod_of_nonneg
    (fun _ _ => (associatedIntegralEpsilonFactor_pos parameters.epsilon_positive).le)

private theorem actualJoint_nonrootEpsilonFactor_ofReal_eq_root_mul_all
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (topFull : M.molecule.data.IsFull)
    (topClause : MoleculeData.Definition320TruncationTopClause
      (parameters.fParameters (nextIndex i nextBound)) M.molecule.data M.molecule.wellFormed)
    (d : ℕ) :
    let decorated := actualPositiveLayerTruncationDecorated nextBound M roots H source
    ENNReal.ofReal (associatedIntegralEpsilonFactor d decorated.molecule.data parameters.epsilon) =
      ENNReal.ofReal (parameters.epsilon ^ ((d - 1) * Fintype.card (RootLine decorated.molecule.data.layers))) *
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d decorated.molecule.data.incidence parameters.epsilon) := by
  let decorated := actualPositiveLayerTruncationDecorated nextBound M roots H source
  have qualified := actualPositiveLayerTruncation_exactRepresentative nextBound two M roots topFull topClause H source
  exact jointFull_nonrootEpsilonFactor_eq_root_mul_all d decorated.molecule.data
    decorated.molecule.wellFormed qualified.2.2.1 parameters.epsilon_positive

end EpsilonRead

section ActualRawConsumer

variable {parameters : Proposition325Parameters}
  {i : PositiveCumulantLayerIndex parameters.L} {s : ℕ}
  (nextBound : i.1 + 1 ≤ parameters.L)
  (M : Definition57OneLayerMolecule (i.1 + 1))
  (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
  (H : RetainedSets M.molecule.data.incidence.lineCount)
  (source : FullSource parameters i H.1)

private def actualJointLowerRawMagnitude {d : ℕ} (hd : 2 ≤ d)
    (fA : ApproximateOneParticleDensity d) (convention : InitialLinkBoundaryConvention)
    (input : Configuration d M.molecule.data.incidence.lineCount × History source.1 d i.1 le_rfl) : ℝ≥0∞ :=
  let lower := actualJointBirthLowerSequence source
  let deleted := section5FullSourcePieceDeletion lower source.2
  let lowerStage := stage lower deleted Identity.equivFin (fun _ => Identity.equivFin)
    hd parameters.epsilon_positive parameters.tau
  let supported : Set (Configuration d (equation588CandidateMoleculeData lower).incidence.lineCount) :=
    {initial | ∀ piece, lowerStage (piece.1 - 1)
      ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial ∈
        pieceSupport lower piece (deleted piece) Identity.equivFin Identity.equivFin
          hd parameters.epsilon_positive parameters.tau}
  let lowerOutput := ((actualJointBirthCoordinateEquiv nextBound M roots H source).symm
    (actualPositiveLayerTruncationJointOutputChart M roots H source hd fA convention nextBound input)).1
  ∑' predecessor : {initial // lowerStage i.1 le_rfl initial = lowerOutput},
    supported.indicator (fun initial => ENNReal.ofReal
      ((decoratedCandidate (normalizedSections parameters) source.1).gain.factor d parameters.epsilon *
        sourcePieceUnsignedBirthInput lower Identity.equivFin parameters.tau parameters.epsilon fA
          (fun _ => convention)
          (equation593InitialShearMeasurableEquiv Identity.equivFin (parameters.tau.1 : ℝ) initial) *
        ∏ line : actualJointBirthTopBorn M roots H,
          |fA ((i.1 : ℝ≥0) * parameters.tau.1)
            (input.1 (remark513CanonicalPhysicalNormalizedLineLabeling M s roots line.1))|)) predecessor.1

private def actualJointWholePhysicalWeight {d : ℕ}
    (fA : ApproximateOneParticleDensity d) (convention : InitialLinkBoundaryConvention) :
    Configuration d (equation588CandidateMoleculeData
      (actualJointBirthSequence nextBound M roots H source)).incidence.lineCount → ℝ≥0∞ :=
  let decorated := actualPositiveLayerTruncationDecorated nextBound M roots H source
  (definition73PhysicalLabeledReductionTimeSet decorated.molecule.data parameters.epsilon
    parameters.tau Identity.equivFin
    (definition73RealAssociatedTimeDomain decorated.molecule.data.layers parameters.tau)).indicator
      (fun initial => ENNReal.ofReal |decorated.gain.associatedInputQ (by exact Nat.le_refl 1)
        Identity.equivFin parameters.tau fA
        (AdmissibleInitialLinkFactor.ofBoundary decorated.molecule.wellFormed Identity.equivFin
          parameters.epsilon (fun _ => convention)) initial|)

private def actualJointWholeRawMagnitude {d : ℕ} (hd : 2 ≤ d)
    (topFull : M.molecule.data.IsFull) (fA : ApproximateOneParticleDensity d)
    (convention : InitialLinkBoundaryConvention)
    (output : Configuration d (equation588CandidateMoleculeData
      (actualJointBirthSequence nextBound M roots H source)).incidence.lineCount) : ℝ≥0∞ :=
  let whole := actualJointBirthSequence nextBound M roots H source
  let full := actualSupportWholeFull nextBound M roots H source topFull
  let deleted := section5FullSourcePieceDeletion whole full
  ∑' predecessor : {initial // equation594SourcePieceAllOStage whole deleted Identity.equivFin
      (fun piece => (deleted piece).deletion.transportNormalizedLineLabeling Identity.equivFin)
      hd parameters.epsilon_positive parameters.tau i.1 (Nat.le_succ i.1) initial = output},
    actualJointWholePhysicalWeight nextBound M roots H source fA convention predecessor.1

-- The complete original geometric fiber is injected, after producing
-- its SAME physical support and SAME corrected Q weight for each summand.
private theorem ae_actualJoint_lowerRaw_le_wholeRaw {d : ℕ} (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (convention : InitialLinkBoundaryConvention) (topFull : M.molecule.data.IsFull)
    (topClause : MoleculeData.Definition320TruncationTopClause
      (parameters.fParameters (nextIndex i nextBound)) M.molecule.data M.molecule.wellFormed) :
    let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
    ∀ᵐ input : Configuration d M.molecule.data.incidence.lineCount × History source.1 d i.1 le_rfl ∂volume,
      input.1 ∈ definition73PhysicalLabeledReductionTimeSet M.molecule.data parameters.epsilon
        parameters.tau (remark513CanonicalPhysicalNormalizedLineLabeling M s roots) Set.univ →
      actualJointLowerRawMagnitude nextBound M roots H source hd fA convention input ≤
        actualJointWholeRawMagnitude nextBound M roots H source hd topFull fA convention
          (actualPositiveLayerTruncationJointOutputChart M roots H source hd fA convention nextBound input) := by
  dsimp only
  let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
  let lower := actualJointBirthLowerSequence source
  let whole := actualJointBirthSequence nextBound M roots H source
  let full := actualSupportWholeFull nextBound M roots H source topFull
  let deleted := section5FullSourcePieceDeletion lower source.2
  let wholeDeleted := section5FullSourcePieceDeletion whole full
  let lowerStage := stage lower deleted Identity.equivFin (fun _ => Identity.equivFin)
    hd parameters.epsilon_positive parameters.tau
  let wholeFlow := equation594SourcePieceAllOStage whole wholeDeleted Identity.equivFin
    (fun piece => (wholeDeleted piece).deletion.transportNormalizedLineLabeling Identity.equivFin)
    hd parameters.epsilon_positive parameters.tau i.1 (Nat.le_succ i.1)
  let supported : Set (Configuration d (equation588CandidateMoleculeData lower).incidence.lineCount) :=
    {initial | ∀ piece, lowerStage (piece.1 - 1)
      ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial ∈
        pieceSupport lower piece (deleted piece) Identity.equivFin Identity.equivFin
          hd parameters.epsilon_positive parameters.tau}
  let outputChart := actualPositiveLayerTruncationJointOutputChart M roots H source hd fA convention nextBound
  filter_upwards [ae_actualJoint_everySupportedLowerPredecessor nextBound M roots H source
    hd two f0 finite convention topFull] with input original
  intro topPhysical
  let born := fun line : actualJointBirthTopBorn M roots H =>
    input.1 (remark513CanonicalPhysicalNormalizedLineLabeling M s roots line.1)
  let lowerOutput := ((actualJointBirthCoordinateEquiv nextBound M roots H source).symm
    (outputChart input)).1
  let birth := actualPositiveLayerTruncationJointBirthChart (d := d) nextBound M roots H source
  let weight := fun initial => ENNReal.ofReal
    ((decoratedCandidate (normalizedSections parameters) source.1).gain.factor d parameters.epsilon *
      sourcePieceUnsignedBirthInput lower Identity.equivFin parameters.tau parameters.epsilon fA
        (fun _ => convention)
        (equation593InitialShearMeasurableEquiv Identity.equivFin (parameters.tau.1 : ℝ) initial) *
      ∏ line : actualJointBirthTopBorn M roots H, |fA ((i.1 : ℝ≥0) * parameters.tau.1) (born line)|)
  have read := actualPositiveLayerTruncationJointOutputChart_history
    M roots H source hd fA convention nextBound input
  change (∑' predecessor : {initial // lowerStage i.1 le_rfl initial = lowerOutput},
    supported.indicator weight predecessor.1) ≤
    ∑' predecessor : {initial // wholeFlow initial = outputChart input},
      actualJointWholePhysicalWeight nextBound M roots H source fA convention predecessor.1
  refine supportedRawFiber_le_wholeRawFiber (lowerStage i.1 le_rfl) wholeFlow
    lowerOutput (outputChart input) supported (fun initial => birth (initial, born)) ?_ ?_
    weight (actualJointWholePhysicalWeight nextBound M roots H source fA convention) ?_
  · intro first second same
    exact congrArg Prod.fst (birth.injective same)
  · intro initial fiber physical
    exact (original topPhysical lowerOutput initial read fiber physical).1
  · intro initial fiber physical
    have wholePhysical := (original topPhysical lowerOutput initial read fiber physical).2
    exact le_of_eq (actualJointGainBirthInput_eq_physicalQ nextBound two M roots topFull topClause
      H source fA convention initial born wholePhysical)

private theorem actualJoint_lowerRaw_lintegral_le_fullPLUS {d : ℕ} (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (convention : InitialLinkBoundaryConvention) (topFull : M.molecule.data.IsFull)
    (topClause : MoleculeData.Definition320TruncationTopClause
      (parameters.fParameters (nextIndex i nextBound)) M.molecule.data M.molecule.wellFormed) :
    let decorated := actualPositiveLayerTruncationDecorated nextBound M roots H source
    let qualification := actualPositiveLayerTruncation_exactRepresentative nextBound two M roots topFull topClause H source
    let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
    let event := definition73PhysicalLabeledReductionTimeSet (d := d) M.molecule.data parameters.epsilon parameters.tau
      (remark513CanonicalPhysicalNormalizedLineLabeling M s roots)
      (definition73RealAssociatedTimeDomain M.molecule.data.layers parameters.tau)
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d decorated.molecule.data.incidence parameters.epsilon) *
      (∫⁻ input : Configuration d M.molecule.data.incidence.lineCount × History source.1 d i.1 le_rfl,
        event.indicator (fun current => actualJointLowerRawMagnitude nextBound M roots H source hd fA convention
          (current, input.2)) input.1) ≤
      ENNReal.ofReal (decorated.gain.factor d parameters.epsilon) *
        decorated.molecule.wellFormed.parentAcyclic.definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
          qualification.2.2.1 decorated.molecule.wellFormed.linePathWellFormed
          decorated.molecule.wellFormed.definition73AtomBranchPresentationFamily parameters.epsilon
          (fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
            (definition73FullProofPlusMagnitudeInput qualification.2.2.1 qualification.1.1.symm.le Identity.equivFin
              parameters.tau fA (AdmissibleInitialLinkFactor.ofBoundary decorated.molecule.wellFormed Identity.equivFin
                parameters.epsilon (fun _ => convention))) input)) := by
  dsimp only
  let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
  let whole := actualJointBirthSequence nextBound M roots H source
  let full := actualSupportWholeFull nextBound M roots H source topFull
  let deleted := section5FullSourcePieceDeletion whole full
  let outputChart := actualPositiveLayerTruncationJointOutputChart M roots H source hd fA convention nextBound
  let mass := actualJointWholeRawMagnitude nextBound M roots H source hd topFull fA convention
  let event := definition73PhysicalLabeledReductionTimeSet (d := d) M.molecule.data parameters.epsilon parameters.tau
    (remark513CanonicalPhysicalNormalizedLineLabeling M s roots)
    (definition73RealAssociatedTimeDomain M.molecule.data.layers parameters.tau)
  have bound : (∫⁻ input : Configuration d M.molecule.data.incidence.lineCount × History source.1 d i.1 le_rfl,
      event.indicator (fun current => actualJointLowerRawMagnitude nextBound M roots H source hd fA convention
        (current, input.2)) input.1) ≤ ∫⁻ input, mass (outputChart input) := by
    apply lintegral_mono_ae
    filter_upwards [ae_actualJoint_lowerRaw_le_wholeRaw nextBound M roots H source hd two f0 finite
      convention topFull topClause] with input original
    by_cases inside : input.1 ∈ event
    · rw [Set.indicator_of_mem inside]
      apply original
      obtain ⟨gamma, reduction, initialized, named, _times⟩ := inside
      exact ⟨gamma, reduction, initialized, named, Set.mem_univ _⟩
    · rw [Set.indicator_of_notMem inside]
      exact bot_le
  have volume := (measurePreserving_actualPositiveLayerTruncationJointOutputChart
    M roots H source hd fA convention nextBound).lintegral_comp_emb outputChart.measurableEmbedding mass
  have weighted := mul_le_mul_right bound
    (ENNReal.ofReal (definition73AssociatedEpsilonFactor d
      (actualPositiveLayerTruncationDecorated nextBound M roots H source).molecule.data.incidence parameters.epsilon))
  rw [volume] at weighted
  exact weighted.trans (le_of_eq
    (actualPositiveLayerTruncation_prefixPhysicalMass_eq_fullPLUS parameters hd two f0 finite i nextBound
      M roots topFull topClause H source deleted
      (fun piece => (deleted piece).deletion.transportNormalizedLineLabeling Identity.equivFin)
      (fun _ => convention)).2)

end ActualRawConsumer

section ActualPaperConsumer

private theorem jointOfReal_indicator {X : Type*} (support : Set X) (weight : X → ℝ) (input : X) :
    ENNReal.ofReal (support.indicator weight input) =
      support.indicator (fun input => ENNReal.ofReal (weight input)) input := by
  by_cases member : input ∈ support
  · simp only [Set.indicator_of_mem member]
  · simp only [Set.indicator_of_notMem member, ENNReal.ofReal_zero]

variable {parameters : Proposition325Parameters}
  {i : PositiveCumulantLayerIndex parameters.L} {s : ℕ}
  (nextBound : i.1 + 1 ≤ parameters.L)
  (M : Definition57OneLayerMolecule (i.1 + 1))
  (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
  (H : RetainedSets M.molecule.data.incidence.lineCount)
  (source : FullSource parameters i H.1)

/-- The original retained PAPER history in the actual positive truncation
source is bounded by the SAME full approved PLUS. The true joint source
chart, ALL supported original predecessors and their original Q weights
produce this bound. The original top/lower epsilon coefficients are read
as the literal root factor, and the isolated initial gain is used once. -/
theorem actualPositiveLayerTruncation_originalJointPaper_lintegral_le_fullPLUS
    {d : ℕ} (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (convention : InitialLinkBoundaryConvention) (topFull : M.molecule.data.IsFull)
    (topClause : MoleculeData.Definition320TruncationTopClause
      (parameters.fParameters (nextIndex i nextBound)) M.molecule.data M.molecule.wellFormed) :
    let decorated := actualPositiveLayerTruncationDecorated nextBound M roots H source
    let qualification := actualPositiveLayerTruncation_exactRepresentative nextBound two M roots topFull topClause H source
    let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
    let event := definition73PhysicalLabeledReductionTimeSet (d := d) M.molecule.data parameters.epsilon parameters.tau
      (remark513CanonicalPhysicalNormalizedLineLabeling M s roots)
      (definition73RealAssociatedTimeDomain M.molecule.data.layers parameters.tau)
    ENNReal.ofReal (associatedIntegralEpsilonFactor d M.molecule.data parameters.epsilon) *
      (∫⁻ input : Configuration d M.molecule.data.incidence.lineCount × History source.1 d i.1 le_rfl,
        event.indicator (fun current => ENNReal.ofReal
          (paperHistoryKernel source.1 source.2 (fun _ member => (Finset.mem_Icc.mp (H.2 member)).1)
            hd parameters.epsilon_positive parameters.tau fA (fun _ => convention) i.1 le_rfl
            (Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration
              (Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1)
              (retainedRootConfiguration H current), input.2) *
            retainedComplementTensor H (fA ((i.1 : ℝ≥0) * parameters.tau.1)) current)) input.1) ≤
      ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
        ENNReal.ofReal (decorated.gain.factor d parameters.epsilon) *
          decorated.molecule.wellFormed.parentAcyclic.definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
            qualification.2.2.1 decorated.molecule.wellFormed.linePathWellFormed
            decorated.molecule.wellFormed.definition73AtomBranchPresentationFamily parameters.epsilon
            (fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
              (definition73FullProofPlusMagnitudeInput qualification.2.2.1 qualification.1.1.symm.le Identity.equivFin
                parameters.tau fA (AdmissibleInitialLinkFactor.ofBoundary decorated.molecule.wellFormed Identity.equivFin
                  parameters.epsilon (fun _ => convention))) input)) := by
  dsimp only
  let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
  let decorated := actualPositiveLayerTruncationDecorated nextBound M roots H source
  let lower := actualJointBirthLowerSequence source
  let event := definition73PhysicalLabeledReductionTimeSet (d := d) M.molecule.data parameters.epsilon parameters.tau
    (remark513CanonicalPhysicalNormalizedLineLabeling M s roots)
    (definition73RealAssociatedTimeDomain M.molecule.data.layers parameters.tau)
  let eps := ∏ piece : PositiveCumulantLayerIndex i.1, ENNReal.ofReal
    (associatedIntegralEpsilonFactor d (lower.pieces piece).1.data parameters.epsilon)
  let raw := actualJointLowerRawMagnitude nextBound M roots H source hd fA convention
  let literal := fun input : Configuration d M.molecule.data.incidence.lineCount × History source.1 d i.1 le_rfl =>
    (Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration
      (Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1)
      (retainedRootConfiguration H input.1), input.2)
  let paper := fun input => paperHistoryKernel source.1 source.2
    (fun _ member => (Finset.mem_Icc.mp (H.2 member)).1) hd parameters.epsilon_positive parameters.tau
    fA (fun _ => convention) i.1 le_rfl (literal input)
  let geometric := fun input => geometricHistoryKernel source.1 source.2
    (fun _ member => (Finset.mem_Icc.mp (H.2 member)).1) hd parameters.epsilon_positive parameters.tau
    fA (fun _ => convention) i.1 le_rfl (literal input)
  let complement := retainedComplementTensor H (fA ((i.1 : ℝ≥0) * parameters.tau.1))
  have comparison : (∫⁻ input : Configuration d M.molecule.data.incidence.lineCount × History source.1 d i.1 le_rfl,
      event.indicator (fun current => ENNReal.ofReal (paper (current, input.2) * complement current)) input.1) ≤
      ∫⁻ input : Configuration d M.molecule.data.incidence.lineCount × History source.1 d i.1 le_rfl,
        eps * event.indicator (fun current => raw (current, input.2)) input.1 := by
    apply lintegral_mono_ae
    filter_upwards [ae_actualJoint_paperHistory_nonnegative_le_geometric H source hd fA convention]
      with input original
    change 0 ≤ paper input ∧ paper input ≤ geometric input at original
    by_cases member : input.1 ∈ event
    · rw [Set.indicator_of_mem member, Set.indicator_of_mem member]
      have complementNonnegative : 0 ≤ complement input.1 := by
        apply Finset.prod_nonneg
        intro label _
        split_ifs
        · exact zero_le_one
        · exact abs_nonneg _
      have originalBound : ENNReal.ofReal (paper input * complement input.1) ≤
          ENNReal.ofReal (geometric input * complement input.1) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right original.2 complementNonnegative)
      have historyBound := actualPositiveLayerTruncationJointHistory_mul_complement_le_rawFiber
        nextBound M roots H source hd fA convention input
      simp_rw [jointOfReal_indicator] at historyBound
      exact originalBound.trans historyBound
    · rw [Set.indicator_of_notMem member, Set.indicator_of_notMem member, mul_zero]
  have factorRead : eps = ENNReal.ofReal
      (∏ piece : PositiveCumulantLayerIndex i.1,
        associatedIntegralEpsilonFactor d (lower.pieces piece).1.data parameters.epsilon) :=
    (ENNReal.ofReal_prod_of_nonneg
      (fun _ _ => (associatedIntegralEpsilonFactor_pos parameters.epsilon_positive).le)).symm
  have pull : (∫⁻ input : Configuration d M.molecule.data.incidence.lineCount × History source.1 d i.1 le_rfl,
      eps * event.indicator (fun current => raw (current, input.2)) input.1) =
      eps * ∫⁻ input : Configuration d M.molecule.data.incidence.lineCount × History source.1 d i.1 le_rfl,
        event.indicator (fun current => raw (current, input.2)) input.1 := by
    rw [factorRead]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have scaled := mul_le_mul_right (comparison.trans_eq pull)
    (ENNReal.ofReal (associatedIntegralEpsilonFactor d M.molecule.data parameters.epsilon))
  rw [← mul_assoc, ← actualJoint_nonrootEpsilonFactor_ofReal_eq_top_mul_pieceProduct
    nextBound M roots H source d] at scaled
  have qualified := actualPositiveLayerTruncation_exactRepresentative nextBound two M roots topFull topClause H source
  have rootCount : Fintype.card (RootLine decorated.molecule.data.layers) = s :=
    (fintypeCard_rootLine decorated.molecule.data.layers).trans
      (rootLineNumber_eq_of_rootLabelSet_eq_Icc decorated.molecule s qualified.2.1)
  have rootRead := actualJoint_nonrootEpsilonFactor_ofReal_eq_root_mul_all
    nextBound M roots H source two topFull topClause d
  change ENNReal.ofReal (associatedIntegralEpsilonFactor d decorated.molecule.data parameters.epsilon) =
    ENNReal.ofReal (parameters.epsilon ^ ((d - 1) * Fintype.card (RootLine decorated.molecule.data.layers))) *
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d decorated.molecule.data.incidence parameters.epsilon)
    at rootRead
  rw [rootCount, Nat.mul_comm (d - 1) s] at rootRead
  have mass := actualJoint_lowerRaw_lintegral_le_fullPLUS nextBound M roots H source hd two f0 finite
    convention topFull topClause
  have sameWhole := mul_le_mul_right mass (ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))))
  rw [← mul_assoc, ← rootRead] at sameWhole
  exact (scaled.trans sameWhole).trans_eq (mul_assoc _ _ _).symm

end ActualPaperConsumer

section ActualPaperTerm

variable {parameters : Proposition325Parameters}
  {i : PositiveCumulantLayerIndex parameters.L} {s : ℕ}
  (nextBound : i.1 + 1 ≤ parameters.L)
  (M : Definition57OneLayerMolecule (i.1 + 1))
  (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
  (H : RetainedSets M.molecule.data.incidence.lineCount)
  (source : FullSource parameters i H.1)

private theorem actualJoint_originalPaperTerm_lintegral_eq_joint
    {d : ℕ} (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (convention : InitialLinkBoundaryConvention) :
    let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
    let event := definition73PhysicalLabeledReductionTimeSet (d := d) M.molecule.data parameters.epsilon parameters.tau
      (remark513CanonicalPhysicalNormalizedLineLabeling M s roots)
      (definition73RealAssociatedTimeDomain M.molecule.data.layers parameters.tau)
    (∫⁻ current : Configuration d M.molecule.data.incidence.lineCount in event,
      ENNReal.ofReal (retainedComplementTensor H (fA ((i.1 : ℝ≥0) * parameters.tau.1)) current *
        fullSourcePaperValue source (fun _ member => (Finset.mem_Icc.mp (H.2 member)).1)
          hd parameters.epsilon_positive parameters.tau fA (fun _ => convention)
          (retainedRootConfiguration H current))) =
      ∫⁻ input : Configuration d M.molecule.data.incidence.lineCount × History source.1 d i.1 le_rfl,
        event.indicator (fun current => ENNReal.ofReal
          (paperHistoryKernel source.1 source.2 (fun _ member => (Finset.mem_Icc.mp (H.2 member)).1)
            hd parameters.epsilon_positive parameters.tau fA (fun _ => convention) i.1 le_rfl
            (Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration
              (Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1)
              (retainedRootConfiguration H current), input.2) *
            retainedComplementTensor H (fA ((i.1 : ℝ≥0) * parameters.tau.1)) current)) input.1 := by
  dsimp only
  let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
  let Current := Configuration d M.molecule.data.incidence.lineCount
  let Past := History source.1 d i.1 le_rfl
  let positiveH : ∀ label ∈ H.1, 1 ≤ label :=
    fun _ member => (Finset.mem_Icc.mp (H.2 member)).1
  let terminal := Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration
    (Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1) (d := d)
  let prior := fun input : LabelConfiguration d H.1 × Past =>
    paperHistoryKernel source.1 source.2 positiveH hd parameters.epsilon_positive parameters.tau
      fA (fun _ => convention) i.1 le_rfl (terminal input.1, input.2)
  let paper := fun input : Current × Past => prior (retainedRootConfiguration H input.1, input.2)
  let complement := retainedComplementTensor H (fA ((i.1 : ℝ≥0) * parameters.tau.1))
  let event := definition73PhysicalLabeledReductionTimeSet (d := d) M.molecule.data parameters.epsilon parameters.tau
    (remark513CanonicalPhysicalNormalizedLineLabeling M s roots)
    (definition73RealAssociatedTimeDomain M.molecule.data.layers parameters.tau)
  let joint := fun input : Current × Past =>
    event.indicator (fun current => ENNReal.ofReal (paper (current, input.2) * complement current)) input.1
  have spec := actualMeasurableLayerApproximation_spec parameters hd two f0 finite
  have initialL1 : Integrable (fA 0) := by
    simpa only [Nat.cast_zero, zero_mul] using (spec.2 0 (Nat.zero_le _)).2.1
  have factorL1 : ∀ n : ℕ, n + 1 ≤ i.1 → Integrable (fA ((n : ℝ≥0) * parameters.tau.1)) := by
    intro n bounded
    exact (spec.2 n ((Nat.le_succ n).trans
      (bounded.trans (Finset.mem_Icc.mp i.2).2))).2.1
  have capPositive : ∀ piece : PositiveCumulantLayerIndex i.1, 1 ≤ parameters.Lambda piece.1 := by
    intro piece
    have bounds := Finset.mem_Icc.mp piece.2
    exact (by omega : 1 ≤ 2).trans
      (two piece.1 bounds.1 (bounds.2.trans (Finset.mem_Icc.mp i.2).2))
  have law := fullSourcePaperHistory_L1_and_ae_nestedIntegral (ell := i)
    source.1 source.2 positiveH hd parameters.epsilon_positive parameters.tau fA
    (fun _ => convention) parameters.epsilon_lt_one.le capPositive f0 finite initialL1 factorL1
  have sectionL1 : ∀ᵐ current : Current ∂volume,
      Integrable (fun history : Past => paper (current, history)) :=
    (retainedRoot_quasiMeasurePreserving H).ae law.1.prod_right_ae
  have paperSections := Measure.ae_ae_of_ae_prod
    (ae_actualJoint_paperHistory_nonnegative_le_geometric H source hd fA convention)
  have termRead := ae_actualPreviousCorrelationPaperTerm_eq_jointHistory parameters hd two f0 finite
    convention i M.molecule (remark513CanonicalPhysicalNormalizedLineLabeling M s roots) H source
  have lowest : 1 ≤ M.molecule.data.layers.bounds.ellLo := by
    rw [M.isSingleLayerAt.1]
    omega
  have eventMeasurable : NullMeasurableSet event volume :=
    M.molecule.wellFormed.nullMeasurableSet_definition73PhysicalLabeledReductionTimeSet
      hd lowest (remark513CanonicalPhysicalNormalizedLineLabeling M s roots)
      M.molecule.wellFormed.definition73AtomBranchPresentationFamily parameters.tau
      parameters.epsilon_positive (definition73RealAssociatedTimeDomain M.molecule.data.layers parameters.tau)
      (fun _ inside => inside) M.molecule.wellFormed.parentAcyclic.definition73AtomLinearization
      (measurableSet_definition73RealAssociatedTimeDomain M.molecule.data.layers parameters.tau)
  have complementNonnegative (current : Current) : 0 ≤ complement current := by
    apply Finset.prod_nonneg
    intro label _
    split_ifs
    · exact zero_le_one
    · exact abs_nonneg _
  have complementMeasurable : Measurable complement := by
    dsimp only [complement, retainedComplementTensor]
    apply Finset.measurable_prod
    intro label _
    by_cases retained : label.1 ∈ H.1
    · simp only [ite_eq_left retained]
      exact measurable_const
    · simp only [ite_eq_right retained]
      exact ((fA.measurable_phase _).comp
        ((measurable_pi_apply label).comp
          (paperConfigurationMeasurableEquiv d M.molecule.data.incidence.lineCount).symm.measurable)).abs
  have rootJoint : MeasureTheory.QuasiMeasurePreserving
      (Prod.map (retainedRootConfiguration (d := d) H) (id : Past → Past)) volume volume :=
    MeasureTheory.QuasiMeasurePreserving.prodMap (retainedRoot_quasiMeasurePreserving H)
      (MeasurePreserving.id (volume : Measure Past)).quasiMeasurePreserving
  have paperMeasurable : AEMeasurable paper volume :=
    law.1.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving rootJoint
  have jointMeasurable : AEMeasurable joint volume := by
    have original := (paperMeasurable.mul
      (complementMeasurable.comp measurable_fst).aemeasurable).ennreal_ofReal
    have pulledEvent : NullMeasurableSet (Prod.fst ⁻¹' event) (volume : Measure (Current × Past)) :=
      eventMeasurable.preimage Measure.quasiMeasurePreserving_fst
    convert original.indicator₀ pulledEvent using 1
    funext input
    by_cases member : input.1 ∈ event
    · simp only [joint, Set.indicator_of_mem member,
        Set.indicator_of_mem (show input ∈ Prod.fst ⁻¹' event from member)]
      rfl
    · simp only [joint, Set.indicator_of_notMem member,
        Set.indicator_of_notMem (show input ∉ Prod.fst ⁻¹' event from member)]
  have sectionRead : ∀ᵐ current : Current ∂volume,
      event.indicator (fun current => ENNReal.ofReal (complement current *
        fullSourcePaperValue source positiveH hd parameters.epsilon_positive parameters.tau fA
          (fun _ => convention) (retainedRootConfiguration H current))) current =
        ∫⁻ history : Past, joint (current, history) := by
    filter_upwards [sectionL1, paperSections, termRead] with current integrable positive read
    by_cases member : current ∈ event
    · simp only [Set.indicator_of_mem member]
      have read' : complement current *
          fullSourcePaperValue source positiveH hd parameters.epsilon_positive parameters.tau fA
            (fun _ => convention) (retainedRootConfiguration H current) =
          ∫ history : Past, complement current * paper (current, history) := by
        have literalRead : event.indicator (fun current => complement current *
            fullSourcePaperValue source positiveH hd parameters.epsilon_positive parameters.tau fA
              (fun _ => convention) (retainedRootConfiguration H current)) current =
            ∫ history : Past, event.indicator
              (fun current => complement current * paper (current, history)) current := read
        simpa only [Set.indicator_of_mem member] using literalRead
      rw [read']
      change ∀ᵐ history : Past ∂volume, 0 ≤ paper (current, history) ∧ _ at positive
      have nonnegative : ∀ᵐ history : Past ∂volume, 0 ≤ complement current * paper (current, history) :=
        positive.mono (fun _ compared => mul_nonneg (complementNonnegative current) compared.1)
      rw [ofReal_integral_eq_lintegral_ofReal (integrable.const_mul (complement current)) nonnegative]
      apply lintegral_congr
      intro history
      simp only [joint, Set.indicator_of_mem member]
      exact congrArg ENNReal.ofReal (mul_comm _ _)
    · simp only [Set.indicator_of_notMem member, joint, lintegral_zero]
  change (∫⁻ current in event, ENNReal.ofReal (complement current *
      fullSourcePaperValue source positiveH hd parameters.epsilon_positive parameters.tau fA
        (fun _ => convention) (retainedRootConfiguration H current))) = ∫⁻ input, joint input
  rw [← lintegral_indicator₀ eventMeasurable]
  exact (lintegral_congr_ae sectionRead).trans (lintegral_prod joint jointMeasurable).symm

/-- The original (3.20) retained PAPER source term, integrated over the
original top physical event in the actual current variable, is bounded by
the SAME root-weighted full PLUS with the actual isolated gain once. The
original history identity, L1 and positivity are produced internally. -/
theorem actualPositiveLayerTruncation_originalPaperTerm_lintegral_le_fullPLUS
    {d : ℕ} (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (convention : InitialLinkBoundaryConvention) (topFull : M.molecule.data.IsFull)
    (topClause : MoleculeData.Definition320TruncationTopClause
      (parameters.fParameters (nextIndex i nextBound)) M.molecule.data M.molecule.wellFormed) :
    let decorated := actualPositiveLayerTruncationDecorated nextBound M roots H source
    let qualification := actualPositiveLayerTruncation_exactRepresentative nextBound two M roots topFull topClause H source
    let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
    let event := definition73PhysicalLabeledReductionTimeSet (d := d) M.molecule.data parameters.epsilon parameters.tau
      (remark513CanonicalPhysicalNormalizedLineLabeling M s roots)
      (definition73RealAssociatedTimeDomain M.molecule.data.layers parameters.tau)
    ENNReal.ofReal (associatedIntegralEpsilonFactor d M.molecule.data parameters.epsilon) *
      (∫⁻ current : Configuration d M.molecule.data.incidence.lineCount in event,
        ENNReal.ofReal (retainedComplementTensor H (fA ((i.1 : ℝ≥0) * parameters.tau.1)) current *
          fullSourcePaperValue source (fun _ member => (Finset.mem_Icc.mp (H.2 member)).1)
            hd parameters.epsilon_positive parameters.tau fA (fun _ => convention)
            (retainedRootConfiguration H current))) ≤
      ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
        ENNReal.ofReal (decorated.gain.factor d parameters.epsilon) *
          decorated.molecule.wellFormed.parentAcyclic.definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
            qualification.2.2.1 decorated.molecule.wellFormed.linePathWellFormed
            decorated.molecule.wellFormed.definition73AtomBranchPresentationFamily parameters.epsilon
            (fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
              (definition73FullProofPlusMagnitudeInput qualification.2.2.1 qualification.1.1.symm.le Identity.equivFin
                parameters.tau fA (AdmissibleInitialLinkFactor.ofBoundary decorated.molecule.wellFormed Identity.equivFin
                  parameters.epsilon (fun _ => convention))) input)) := by
  dsimp only
  rw [actualJoint_originalPaperTerm_lintegral_eq_joint M roots H source hd two f0 finite convention]
  exact actualPositiveLayerTruncation_originalJointPaper_lintegral_le_fullPLUS
    nextBound M roots H source hd two f0 finite convention topFull topClause

end ActualPaperTerm

end
end Boltzmann.Estimates.Section6ActualPositiveLayerTruncationJointSource
