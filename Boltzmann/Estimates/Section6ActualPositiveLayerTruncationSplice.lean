module

public import Boltzmann.Estimates.Section6ActualPreviousHistoryEndpoint
public import Boltzmann.Estimates.Section6ActualRootPaddingReplaySource
public import Boltzmann.HardSphere.Section15ExceptionalSequenceSource
public import Boltzmann.HardSphere.Section15TerminalAnchoredRoots
public import Boltzmann.HardSphere.Section5SpliceInitialReadback
public import Boltzmann.HardSphere.Section5AlexanderReplayReductionSupport
public import Boltzmann.HardSphere.Remark513Equation532PaperCoordinates

/-!
# The actual positive-layer truncation splice

The corrected full PAPER history and the SAME actual terminal physical
source supply the whole structural splice. Its physical initial reader
undoes the literal birth T1 on every line. In particular a line born only
in the terminal layer is not inserted at clock zero with its current phase.
Canonical normalization is the existing Remark 5.13 normalization: it fixes
every original root label pointwise and stays in the same Definition 3.3
class. Terminal regularity is never assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6ActualPositiveLayerTruncationSplice
open Classical MeasureTheory MeasureTheory.Measure Boltzmann.Molecule Boltzmann.Statistical
open Boltzmann.HardSphere Boltzmann.HardSphere.Section4ActualAE
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5ActualMeasurableLayerApproximation
open Section5InitialGainFullSourcePaperSum Section5InitialGainRecursiveSource
open Section5InitialGainFullSourcePaperHistory Section5InitialGainFullSourceHistoryCoordinates
open Section5InitialGainPaperHistoryGeometricReadback Section5InitialGainGeometricHistoryProduct
open Section5FullSourcePaperHistory (normalizedSections)
open Section15StructuralEngine Section5SpliceState Section5SpliceInitialReadback
open Section5GeometricSourceStages Section5GeometricSourceStagesAE Section5GeometricSourceNullImages
open Section6ActualTruncationPreviousCorrelationSource Section6ActualPreviousHistoryEndpoint
open scoped NNReal ENNReal BigOperators
noncomputable section

variable {parameters : Proposition325Parameters}
  {i : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

private def birthOccurrence
    {ell : PositiveCumulantLayerIndex parameters.L} {roots : Finset ℕ}
    (S : Section15StructuralSequence parameters ell roots)
    (line : (equation588CandidateMoleculeData S).incidence.Line) :
    Equation588PushoutLineOccurrence S ((equation588PushoutLineEquivIdentity S).symm line) :=
  (equation588PushoutLineOccurrenceEquivIndex S _).symm (equation588FirstOccurrenceIndex S _)

/-- The actual current phase is transported back by precisely the line's
original birth clock. This private reader is consumed below, including
all-empty owners and terminal-only births. -/
private def spliceInitial
    {ell : PositiveCumulantLayerIndex parameters.L} {roots : Finset ℕ}
    (S : Section15StructuralSequence parameters ell roots)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData S).incidence)
    {d : ℕ} (tau : PositiveLayerWidth)
    (trajectories : ∀ piece, RawTrajectory d (S.pieces piece).1.data.incidence.lineCount)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (S.pieces piece).1.data.incidence) :
    Configuration d (equation588CandidateMoleculeData S).incidence.lineCount :=
  fun particle =>
    let birth := birthOccurrence S (labels.symm particle)
    Kinetic.freeTransport (-(((birth.1.1.1 : ℝ) - 1) * (tau.1 : ℝ)))
      (trajectories birth.1.1 0 (pieceLabels birth.1.1 birth.1.2))

private theorem splice_bottom_birthPhases
    {ell : PositiveCumulantLayerIndex parameters.L} {roots : Finset ℕ}
    (S : Section15StructuralSequence parameters ell roots)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData S).incidence)
    {d : ℕ} {epsilon : ℝ} (tau : PositiveLayerWidth)
    (trajectories : ∀ piece, RawTrajectory d (S.pieces piece).1.data.incidence.lineCount)
    (reductions : ∀ piece, AssociatedTopologicalReduction (S.pieces piece).1.data epsilon
      (trajectories piece) tau.1)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (S.pieces piece).1.data.incidence)
    (named : ∀ piece, (reductions piece).lineParticleEquiv = pieceLabels piece)
    (domains : ∀ piece, (reductions piece).absoluteClockAtomTimes ∈
      definition73RealAssociatedTimeDomain (S.pieces piece).1.data.layers tau)
    (matching : ∀ (current next : PositiveCumulantLayerIndex ell.1) (adjacent : current.1 + 1 = next.1)
      (line : RootLine (S.pieces current).1.data.layers),
      trajectories next 0 ((reductions next).lineParticleEquiv
        (S.interfaceLineEquiv current next adjacent line).1) =
      trajectories current tau.1 ((reductions current).lineParticleEquiv line.1)) :
    let states := fun piece => ((reductions piece).absoluteClockEdgePhase, (reductions piece).absoluteClockAtomTimes)
    let initial := spliceInitial S labels tau trajectories pieceLabels
    let state := structuralSpliceState S states (fun line => initial (labels line))
    ∀ line : (equation588CandidateMoleculeData S).incidence.Line,
      state.1 ((equation588CandidateMoleculeData_wellFormed S).lineEndWellFormed.bottomEndOf line).1 =
        initial (labels line) := by
  let states := fun piece => ((reductions piece).absoluteClockEdgePhase, (reductions piece).absoluteClockAtomTimes)
  let phases : Equation588TaggedEdge S → PhasePoint d := fun edge => (states edge.1).1 edge.2
  let initial := spliceInitial S labels tau trajectories pieceLabels
  let emptyPhases := fun line => initial (labels line)
  let state := structuralSpliceState S states emptyPhases
  have compatible := Section5CompressionPhases.actualPieceReductions_compressionEndPhases
    S trajectories reductions domains matching
  have interfaces : ∀ interface : Equation588InterfaceOccurrence S,
      phases ⟨interface.1.1,
        ((S.pieces interface.1.1).1.wellFormed.lineEndWellFormed.topEndOf interface.2.1).1⟩ =
      phases ⟨Section15StructuralEngine.equation588AdjacentInterfaceNext interface.1,
        ((S.pieces (Section15StructuralEngine.equation588AdjacentInterfaceNext interface.1)).1.wellFormed.lineEndWellFormed.bottomEndOf
          (S.interfaceLineEquiv interface.1.1 (Section15StructuralEngine.equation588AdjacentInterfaceNext interface.1)
            (Section15StructuralEngine.equation588AdjacentInterface_succ_next interface.1) interface.2).1).1⟩ := by
    intro interface
    exact adjacent_absolute_phases S trajectories reductions domains interface.1.1
      (Section15StructuralEngine.equation588AdjacentInterfaceNext interface.1) (Section15StructuralEngine.equation588AdjacentInterface_succ_next interface.1)
      interface.2 (matching _ _ _ _)
  dsimp only
  intro line
  let owner := (equation588PushoutLineEquivIdentity S).symm line
  have lineName : equation588PushoutLineEquivIdentity S owner = line :=
    (equation588PushoutLineEquivIdentity S).apply_symm_apply line
  let wf := equation588CandidateMoleculeData_wellFormed S
  let bottom := wf.lineEndWellFormed.bottomEndOf line
  change state.1 bottom.1 = initial (labels line)
  by_cases nonempty : Equation588PushoutLineHasNonemptyOccurrence S owner
  · let birth := birthOccurrence S line
    let first := equation588FirstNonemptyOccurrence S owner nonempty
    have firstPiece : birth.1.1 = (equation588FirstOccurrenceIndex S owner).1 :=
      congrArg Subtype.val ((equation588PushoutLineOccurrenceEquivIndex S owner).apply_symm_apply _)
    have ordered : birth.1.1.1 ≤ first.1.1.1 := by
      have result := equation588FirstOccurrenceIndex_le S owner
        (equation588PushoutLineOccurrenceEquivIndex S owner first)
      change (equation588FirstOccurrenceIndex S owner).1.1 ≤ first.1.1.1 at result
      rw [firstPiece]
      exact result
    have prefixPhase := prefix_bottom_eq_of_interfaces S phases interfaces owner birth first ordered
      (fun occurrence _ before => equation588_no_nonemptyOccurrence_before_first S owner nonempty occurrence before)
    have firstRead := splice_first_bottom_phase S states emptyPhases compatible owner nonempty
    have birthRead := (reductions birth.1.1).absoluteClockEdgePhase_bottomEndOf_eq_initial birth.1.2
    change phases (equation588PushoutLineOccurrenceBottomEdge birth) =
      Kinetic.freeTransport (-(reductions birth.1.1).realClockOrigin)
        (trajectories birth.1.1 0 ((reductions birth.1.1).lineParticleEquiv birth.1.2)) at birthRead
    rw [named] at birthRead
    have origin : (reductions birth.1.1).realClockOrigin =
        ((birth.1.1.1 : ℝ) - 1) * (tau.1 : ℝ) := by
      unfold AssociatedTopologicalReduction.realClockOrigin
      rw [(S.piece_singleLayer birth.1.1).1]
    rw [origin] at birthRead
    have initialRead : initial (labels line) =
        Kinetic.freeTransport (-(((birth.1.1.1 : ℝ) - 1) * (tau.1 : ℝ)))
          (trajectories birth.1.1 0 (pieceLabels birth.1.1 birth.1.2)) := by
      dsimp only [initial, spliceInitial]
      rw [labels.symm_apply_apply line]
    have bottomName := equation588CandidateRaw_bottomEnd_eq_firstBottom owner nonempty bottom.1 bottom.2
      (wf.lineEndWellFormed.lineOfEdge_bottomEndOf line |>.trans lineName.symm)
    rw [bottomName, initialRead]
    exact firstRead.trans (prefixPhase.symm.trans birthRead)
  · have allEmpty := not_not.mp
      (fun notEmpty => nonempty ((equation588PushoutLineHasNonemptyOccurrence_iff_not_allEmpty S owner).mpr notEmpty))
    let emptyLine : Equation588AllEmptyPushoutLine S := ⟨owner, allEmpty⟩
    have empty : (equation588CandidateMoleculeData S).incidence.edgeForm bottom.1 = .emptyEnd := by
      have result := equation588CandidateRaw_allEmpty_bottomEndOf_form S emptyLine
      change (equation588CandidateRawIncidence S).edgeForm
        ((equation588CandidateRawIncidence_lineEndWellFormed S).bottomEndOf
          (equation588PushoutLineEquivIdentity S owner)).1 = .emptyEnd at result
      rw [lineName] at result
      exact result
    have noPort : ¬ ∃ port, (equation588CandidateRawIncidence S).portEdge port = bottom.1 := by
      rintro ⟨port, atEdge⟩
      have member := (RawIncidence.mem_portsOfEdge _ _ _).mpr atEdge
      erw [RawIncidence.portsOfEdge_eq_empty_of_emptyEnd _ wf.linePathWellFormed.emptyEndArity empty] at member
      exact Finset.notMem_empty _ member
    have bottomOwner := wf.lineEndWellFormed.lineOfEdge_bottomEndOf line
    change (if hasPort : ∃ port, (equation588CandidateRawIncidence S).portEdge port = bottom.1 then
      _ else emptyPhases ((equation588CandidateMoleculeData S).incidence.lineOfEdge bottom.1)) = _
    rw [dite_eq_right noPort, bottomOwner]

/-- The private assembler consumes only internally produced actual piece
reductions. It returns the SAME whole physical source with its explicit
original-clock initial tuple; no ordered/reverse-support backend is rebuilt. -/
private theorem actual_birthSplice_mem_physicalSource
    {ell : PositiveCumulantLayerIndex parameters.L} {roots : Finset ℕ}
    (S : Section15StructuralSequence parameters ell roots)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData S).incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (trajectories : ∀ piece, RawTrajectory d (S.pieces piece).1.data.incidence.lineCount)
    (reductions : ∀ piece, AssociatedTopologicalReduction (S.pieces piece).1.data epsilon
      (trajectories piece) tau.1)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (S.pieces piece).1.data.incidence)
    (named : ∀ piece, (reductions piece).lineParticleEquiv = pieceLabels piece)
    (regular : ∀ piece atom, ((reductions piece).absoluteClockEdgePhase,
        (reductions piece).absoluteClockAtomTimes) ∈
        ((S.pieces piece).1.wellFormed.definition73AtomBranchPresentationFamily atom).definition73RegularContactStateSet epsilon)
    (domains : ∀ piece, (reductions piece).absoluteClockAtomTimes ∈
      definition73RealAssociatedTimeDomain (S.pieces piece).1.data.layers tau)
    (injective : ∀ piece, Function.Injective (reductions piece).absoluteClockAtomTimes)
    (matching : ∀ (current next : PositiveCumulantLayerIndex ell.1) (adjacent : current.1 + 1 = next.1)
      (line : RootLine (S.pieces current).1.data.layers),
      trajectories next 0 ((reductions next).lineParticleEquiv
        (S.interfaceLineEquiv current next adjacent line).1) =
      trajectories current tau.1 ((reductions current).lineParticleEquiv line.1)) :
    spliceInitial S labels tau trajectories pieceLabels ∈
      definition73PhysicalLabeledReductionTimeSet (equation588CandidateMoleculeData S) epsilon tau labels
        (definition73RealAssociatedTimeDomain (equation588CandidateMoleculeData S).layers tau) := by
  let states := fun piece => ((reductions piece).absoluteClockEdgePhase, (reductions piece).absoluteClockAtomTimes)
  let initial := spliceInitial S labels tau trajectories pieceLabels
  let emptyPhases := fun line => initial (labels line)
  let state := structuralSpliceState S states emptyPhases
  let data := equation588CandidateMoleculeData S
  let wf := equation588CandidateMoleculeData_wellFormed S
  let shifted := (definition73AllEdgeClockOriginMeasurableEquiv
    (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm state
  let gamma := wf.linePathWellFormed.definition73AssembledTrajectory labels shifted.1 shifted.2
  have compatible := Section5CompressionPhases.actualPieceReductions_compressionEndPhases
    S trajectories reductions domains matching
  obtain ⟨actual, actualNamed, actualPhases, actualTimes⟩ :=
    structuralSpliceState_actualReduction S labels hd positive tau states emptyPhases compatible
      (fun piece => (S.pieces piece).1.wellFormed.definition73AtomBranchPresentationFamily)
      regular domains injective
  have wholeDomain := state_domain S tau states emptyPhases domains
  have bottom := splice_bottom_birthPhases S labels tau trajectories reductions pieceLabels named domains matching
  have originZero : actual.realClockOrigin = 0 := by
    simp only [AssociatedTopologicalReduction.realClockOrigin,
      show (equation588CandidateMoleculeData S).layers.bounds.ellLo = 1 from rfl,
      Nat.cast_one, sub_self, zero_mul]
  refine ⟨gamma, actual, ?_, actualNamed, ?_⟩
  · funext particle
    let line := labels.symm particle
    have read := actual.absoluteClockEdgePhase_bottomEndOf_eq_initial line
    change actual.absoluteClockEdgePhase _ = Kinetic.freeTransport (-actual.realClockOrigin)
      (gamma 0 (actual.lineParticleEquiv line)) at read
    rw [actualPhases, originZero, neg_zero, Kinetic.freeTransport_zero, actualNamed, bottom line] at read
    simpa only [line, Equiv.apply_symm_apply] using read.symm
  · rwa [actualTimes]

private theorem retained_positive {q : ℕ} (H : RetainedSets q) :
    ∀ label ∈ H.1, 1 ≤ label :=
  fun _ member => (Finset.mem_Icc.mp (H.2 member)).1

private def lowerPieceTrajectory
    (source : FullSource parameters i H)
    {d : ℕ} (hd : 2 ≤ d) (tau : PositiveLayerWidth)
    (initial : Configuration d
      (equation588CandidateMoleculeData (Section15StructuralSequence.ofRegular
        (Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1))).incidence.lineCount)
    (piece : PositiveCumulantLayerIndex i.1) :
    RawTrajectory d
      ((Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1).pieces piece).1.data.incidence.lineCount :=
  let regular := Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1
  let structural := Section15StructuralSequence.ofRegular regular
  let deleted := section5FullSourcePieceDeletion structural source.2
  Definition322323GeometricDynamicsIntegral.geometricAllOTrajectory (deleted piece) Identity.equivFin hd
    parameters.epsilon_positive tau
    (fun particle => stage structural deleted Identity.equivFin (fun _ => Identity.equivFin) hd
      parameters.epsilon_positive tau (piece.1 - 1)
      ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
      (Identity.equivFin (equation588PieceLineToCandidateRaw structural piece
        (Identity.equivFin.symm particle))))

/-- A forward-null-image exclusion applies to EVERY predecessor in the
actual original stage fiber. Consequently the predecessor chosen by the
already proved endpoint theorem has the original physical genericity.
The output chart is the existing volume chart, with its exact readback. -/
private theorem ae_history_originalPredecessors_generic
    {d q : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (convention : InitialLinkBoundaryConvention)
    (i : PositiveCumulantLayerIndex parameters.L) (H : RetainedSets q)
    (source : FullSource parameters i H.1) :
    let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
    let regular := Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1
    let S := Section15StructuralSequence.ofRegular regular
    let deleted := section5FullSourcePieceDeletion S source.2
    ∀ᵐ input : Configuration d q × History source.1 d i.1 le_rfl ∂volume,
      ∀ (output initial : Configuration d (equation588CandidateMoleculeData S).incidence.lineCount),
        fullSourceHistoryCoordinates source.1 source.2 (retained_positive H) hd
            parameters.epsilon_positive parameters.tau fA (fun _ => convention) output =
          (Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration regular
            (retainedRootConfiguration H input.1), input.2) →
        stage S deleted Identity.equivFin (fun _ => Identity.equivFin) hd
          parameters.epsilon_positive parameters.tau i.1 le_rfl initial = output →
        ∀ (piece : PositiveCumulantLayerIndex i.1)
          (actual : AssociatedTopologicalReduction (regular.pieces piece).1.data parameters.epsilon
            (lowerPieceTrajectory source hd parameters.tau initial piece) parameters.tau.1),
          (∀ atom, (actual.absoluteClockEdgePhase, actual.absoluteClockAtomTimes) ∈
            ((regular.pieces piece).1.wellFormed.definition73AtomBranchPresentationFamily atom).definition73RegularContactStateSet
              parameters.epsilon) ∧
          actual.absoluteClockAtomTimes ∈
            definition73RealAssociatedTimeDomain (regular.pieces piece).1.data.layers parameters.tau ∧
          Function.Injective actual.absoluteClockAtomTimes := by
  dsimp only
  let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
  let regular := Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1
  let S := Section15StructuralSequence.ofRegular regular
  let whole := equation588CandidateMoleculeData S
  let deleted := section5FullSourcePieceDeletion S source.2
  let labels : NormalizedLineLabeling whole.incidence := Identity.equivFin
  let pieceLabels := fun piece =>
    (Identity.equivFin : NormalizedLineLabeling (regular.pieces piece).1.data.incidence)
  let presentations := fun piece => (regular.pieces piece).1.wellFormed.definition73AtomBranchPresentationFamily
  let Good := fun initial : Configuration d whole.incidence.lineCount =>
    ∀ (piece : PositiveCumulantLayerIndex i.1)
      (actual : AssociatedTopologicalReduction (regular.pieces piece).1.data parameters.epsilon
        (lowerPieceTrajectory source hd parameters.tau initial piece) parameters.tau.1),
      (∀ atom, (actual.absoluteClockEdgePhase, actual.absoluteClockAtomTimes) ∈
        (presentations piece atom).definition73RegularContactStateSet parameters.epsilon) ∧
      actual.absoluteClockAtomTimes ∈
        definition73RealAssociatedTimeDomain (regular.pieces piece).1.data.layers parameters.tau ∧
      Function.Injective actual.absoluteClockAtomTimes
  have goodAE : ∀ᵐ initial ∂volume, Good initial := by
    filter_upwards [ae_actualReduction_genericity S deleted labels pieceLabels presentations hd
      parameters.epsilon_positive parameters.tau] with initial generic
    intro piece actual
    exact generic piece _ actual
      (Definition322323GeometricDynamicsIntegral.geometricAllOTrajectory_zero _ _ hd
        parameters.epsilon_positive parameters.tau _)
  let bad := {initial : Configuration d whole.incidence.lineCount | ¬ Good initial}
  have badNull : volume bad = 0 := ae_iff.mp goodAE
  have imageNull := volume_stage_image_of_null S deleted labels pieceLabels hd parameters.epsilon_positive
    parameters.tau i.1 le_rfl bad badNull
  have outputAE : ∀ᵐ output : Configuration d whole.incidence.lineCount ∂volume,
      ∀ initial, stage S deleted labels pieceLabels hd parameters.epsilon_positive parameters.tau
        i.1 le_rfl initial = output → Good initial := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp imageNull] with output outside
    intro initial fiber
    by_contra failure
    exact outside ⟨initial, failure, fiber⟩
  let boundary := fun _ : (forest (normalizedSections parameters) source.1).Edge => convention
  let historyChart := fullSourcePiecesToHistory source.1 source.2 (retained_positive H) hd
    parameters.epsilon_positive parameters.tau fA boundary
  obtain ⟨coordinates, owners, coordinatesPreserving, _factor, _shear⟩ :=
    Section5SpliceMeasure.structuralSplice_nonrootVolume_epsilon_and_finalShear S d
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
  have jointAE := rootsPreserving.ae (outputPreserving.quasiMeasurePreserving.ae outputAE)
  filter_upwards [jointAE] with input everyPredecessor
  intro output initial read fiber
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
  exact everyPredecessor initial (fiber.trans sameOutput)

def nextIndex {parameters : Proposition325Parameters}
    (i : PositiveCumulantLayerIndex parameters.L)
    (nextBound : i.1 + 1 ≤ parameters.L) :
    PositiveCumulantLayerIndex parameters.L :=
  ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨by omega, nextBound⟩⟩

def priorIndex {parameters : Proposition325Parameters}
    {i : PositiveCumulantLayerIndex parameters.L}
    (nextBound : i.1 + 1 ≤ parameters.L)
    (k : PositiveCumulantLayerIndex (nextIndex i nextBound).1)
    (bounded : k.1 ≤ i.1) : PositiveCumulantLayerIndex i.1 :=
  ⟨k.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp k.2).1, bounded⟩⟩

def appendRoots {parameters : Proposition325Parameters}
    {i : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (regular : Equation587ExactRegularRepresentativeSequence parameters i H)
    (nextBound : i.1 + 1 ≤ parameters.L) (top : LabeledMolecule)
    (k : CumulantLayerIndex (nextIndex i nextBound).1) : Finset ℕ :=
  if bounded : k.1 ≤ i.1 then
    regular.roots ⟨k.1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, bounded⟩⟩
  else top.labels.rootLabelSet top.data.layers

theorem appendRoots_lower {parameters : Proposition325Parameters}
    {i : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (regular : Equation587ExactRegularRepresentativeSequence parameters i H)
    (nextBound : i.1 + 1 ≤ parameters.L) (top : LabeledMolecule)
    (k : CumulantLayerIndex (nextIndex i nextBound).1) (bounded : k.1 ≤ i.1) :
    appendRoots regular nextBound top k =
      regular.roots ⟨k.1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, bounded⟩⟩ := by
  simp only [appendRoots, dite_eq_left bounded]

def appendPiece {parameters : Proposition325Parameters}
    {i : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (regular : Equation587ExactRegularRepresentativeSequence parameters i H)
    (nextBound : i.1 + 1 ≤ parameters.L) (top : LabeledMolecule)
    (topLayer : Definition57IsSingleLayerAt (i.1 + 1) top)
    (k : PositiveCumulantLayerIndex (nextIndex i nextBound).1) :
    Section15StructuralPiece k.1
      (appendRoots regular nextBound top (equation587CurrentRootIndex k)) := by
  by_cases bounded : k.1 ≤ i.1
  · let old := priorIndex nextBound k bounded
    refine ⟨(regular.pieces old).1, (regular.pieces old).2.1.2.1, ?_⟩
    change (regular.pieces old).1.labels.rootLabelSet
      (regular.pieces old).1.data.layers =
        if bounded : k.1 ≤ i.1 then
          regular.roots ⟨k.1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, bounded⟩⟩
        else top.labels.rootLabelSet top.data.layers
    rw [dite_eq_left bounded]
    exact regular.piece_rootLabelSet_eq old
  · have terminal : k.1 = i.1 + 1 := by
      have upper := (Finset.mem_Icc.mp k.2).2
      change k.1 ≤ i.1 + 1 at upper
      omega
    refine ⟨top, ?_, ?_⟩
    · simpa only [terminal] using topLayer
    · change top.labels.rootLabelSet top.data.layers =
        if bounded : k.1 ≤ i.1 then
          regular.roots ⟨k.1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, bounded⟩⟩
        else top.labels.rootLabelSet top.data.layers
      rw [dite_eq_right bounded]

theorem appendPiece_lower {parameters : Proposition325Parameters}
    {i : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (regular : Equation587ExactRegularRepresentativeSequence parameters i H)
    (nextBound : i.1 + 1 ≤ parameters.L) (top : LabeledMolecule)
    (topLayer : Definition57IsSingleLayerAt (i.1 + 1) top)
    (k : PositiveCumulantLayerIndex (nextIndex i nextBound).1) (bounded : k.1 ≤ i.1) :
    (appendPiece regular nextBound top topLayer k).1 =
      (regular.pieces (priorIndex nextBound k bounded)).1 := by
  simp only [appendPiece, dite_eq_left bounded]

theorem appendPiece_terminal {parameters : Proposition325Parameters}
    {i : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (regular : Equation587ExactRegularRepresentativeSequence parameters i H)
    (nextBound : i.1 + 1 ≤ parameters.L) (top : LabeledMolecule)
    (topLayer : Definition57IsSingleLayerAt (i.1 + 1) top)
    (k : PositiveCumulantLayerIndex (nextIndex i nextBound).1)
    (outside : ¬ k.1 ≤ i.1) :
    (appendPiece regular nextBound top topLayer k).1 = top := by
  simp only [appendPiece, dite_eq_right outside]

def appendSequence {parameters : Proposition325Parameters}
    {i : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (regular : Equation587ExactRegularRepresentativeSequence parameters i H)
    (nextBound : i.1 + 1 ≤ parameters.L) (top : LabeledMolecule)
    (topLayer : Definition57IsSingleLayerAt (i.1 + 1) top)
    (previous : H ⊆ top.labels.labelSet) :
    Section15StructuralSequence parameters (nextIndex i nextBound)
      (top.labels.rootLabelSet top.data.layers) where
  roots := appendRoots regular nextBound top
  pieces := appendPiece regular nextBound top topLayer
  previousRoot_subset_labelSet k := by
    by_cases bounded : k.1 ≤ i.1
    · rw [appendPiece_lower regular nextBound top topLayer k bounded]
      have previousBound : (equation587PreviousRootIndex k).1 ≤ i.1 :=
        (Nat.sub_le k.1 1).trans bounded
      rw [appendRoots_lower regular nextBound top _ previousBound]
      exact regular.previousRoot_subset_labelSet (priorIndex nextBound k bounded)
    · rw [appendPiece_terminal regular nextBound top topLayer k bounded]
      have terminal : k.1 = i.1 + 1 := by
        have upper := (Finset.mem_Icc.mp k.2).2
        change k.1 ≤ i.1 + 1 at upper
        omega
      have previousValue : (equation587PreviousRootIndex k).1 = i.1 := by
        simp only [equation587PreviousRootIndex_value, terminal, Nat.add_sub_cancel]
      have previousBound : (equation587PreviousRootIndex k).1 ≤ i.1 :=
        previousValue.le
      rw [appendRoots_lower regular nextBound top _ previousBound]
      have sameIndex :
          (⟨(equation587PreviousRootIndex k).1,
            Finset.mem_Icc.mpr ⟨Nat.zero_le _, previousBound⟩⟩ :
              CumulantLayerIndex i.1) = equation587TerminalRootIndex i := by
        apply Subtype.ext
        exact previousValue
      rw [sameIndex, regular.terminalRoot_eq]
      exact previous
  terminalRoot_eq := by
    change (if bounded : i.1 + 1 ≤ i.1 then _ else _) = _
    rw [dite_eq_right (by omega)]

private def appendedTrajectories
    (regular : Equation587ExactRegularRepresentativeSequence parameters i H)
    (nextBound : i.1 + 1 ≤ parameters.L) (top : LabeledMolecule)
    (topLayer : Definition57IsSingleLayerAt (i.1 + 1) top) (previous : H ⊆ top.labels.labelSet)
    {d : ℕ} (lower : ∀ piece, RawTrajectory d (regular.pieces piece).1.data.incidence.lineCount)
    (terminal : RawTrajectory d top.data.incidence.lineCount)
    (piece : PositiveCumulantLayerIndex (nextIndex i nextBound).1) :
    RawTrajectory d ((appendSequence regular nextBound top topLayer previous).pieces piece).1.data.incidence.lineCount := by
  by_cases bounded : piece.1 ≤ i.1
  · simpa only [appendSequence, appendPiece, dite_eq_left bounded] using lower (priorIndex nextBound piece bounded)
  · simpa only [appendSequence, appendPiece, dite_eq_right bounded] using terminal

private def appendedLabels
    (regular : Equation587ExactRegularRepresentativeSequence parameters i H)
    (nextBound : i.1 + 1 ≤ parameters.L) (top : LabeledMolecule)
    (topLayer : Definition57IsSingleLayerAt (i.1 + 1) top) (previous : H ⊆ top.labels.labelSet)
    (terminal : NormalizedLineLabeling top.data.incidence)
    (piece : PositiveCumulantLayerIndex (nextIndex i nextBound).1) :
    NormalizedLineLabeling ((appendSequence regular nextBound top topLayer previous).pieces piece).1.data.incidence := by
  by_cases bounded : piece.1 ≤ i.1
  · simpa only [appendSequence, appendPiece, dite_eq_left bounded] using
      (Identity.equivFin : NormalizedLineLabeling (regular.pieces (priorIndex nextBound piece bounded)).1.data.incidence)
  · simpa only [appendSequence, appendPiece, dite_eq_right bounded] using terminal

private def appendedReductions
    (regular : Equation587ExactRegularRepresentativeSequence parameters i H)
    (nextBound : i.1 + 1 ≤ parameters.L) (top : LabeledMolecule)
    (topLayer : Definition57IsSingleLayerAt (i.1 + 1) top) (previous : H ⊆ top.labels.labelSet)
    {d : ℕ} (tau : PositiveLayerWidth)
    (lower : ∀ piece, RawTrajectory d (regular.pieces piece).1.data.incidence.lineCount)
    (terminal : RawTrajectory d top.data.incidence.lineCount)
    (lowerReduction : ∀ piece, AssociatedTopologicalReduction (regular.pieces piece).1.data parameters.epsilon
      (lower piece) tau.1)
    (terminalReduction : AssociatedTopologicalReduction top.data parameters.epsilon terminal tau.1)
    (piece : PositiveCumulantLayerIndex (nextIndex i nextBound).1) :
    AssociatedTopologicalReduction ((appendSequence regular nextBound top topLayer previous).pieces piece).1.data
      parameters.epsilon (appendedTrajectories regular nextBound top topLayer previous lower terminal piece) tau.1 := by
  by_cases bounded : piece.1 ≤ i.1
  · simp only [appendedTrajectories, appendSequence, appendPiece, dite_eq_left bounded]
    convert lowerReduction (priorIndex nextBound piece bounded) using 1
    · simp only [dite_eq_left bounded]
    · exact cast_heq _ (lower (priorIndex nextBound piece bounded))
  · simp only [appendedTrajectories, appendSequence, appendPiece, dite_eq_right bounded]
    convert terminalReduction using 1
    · simp only [dite_eq_right bounded]
    · exact cast_heq _ terminal

/-- Dependent transports of the SAME actual reduction retain its particle
reader. This only eliminates the piece-data and trajectory casts. -/
private theorem reduction_named_of_heq
    {first second : MoleculeData} {d : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth}
    {firstGamma : RawTrajectory d first.incidence.lineCount}
    {secondGamma : RawTrajectory d second.incidence.lineCount}
    {firstReduction : AssociatedTopologicalReduction first epsilon firstGamma tau.1}
    {secondReduction : AssociatedTopologicalReduction second epsilon secondGamma tau.1}
    {firstLabels : NormalizedLineLabeling first.incidence}
    {secondLabels : NormalizedLineLabeling second.incidence}
    (dataEq : first = second) (gammaEq : HEq firstGamma secondGamma)
    (reductionEq : HEq firstReduction secondReduction) (labelsEq : HEq firstLabels secondLabels)
    (named : secondReduction.lineParticleEquiv = secondLabels) :
    firstReduction.lineParticleEquiv = firstLabels := by
  cases dataEq
  cases eq_of_heq gammaEq
  cases eq_of_heq reductionEq
  rw [eq_of_heq labelsEq]
  exact named

/-- The regular-contact, clock-domain and injectivity predicates read the
same cast actual reduction; well-formedness proofs are propositionally unique. -/
private theorem reduction_generic_of_heq
    {first second : MoleculeData} {d : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth}
    (firstWF : first.WellFormed) (secondWF : second.WellFormed)
    {firstGamma : RawTrajectory d first.incidence.lineCount}
    {secondGamma : RawTrajectory d second.incidence.lineCount}
    {firstReduction : AssociatedTopologicalReduction first epsilon firstGamma tau.1}
    {secondReduction : AssociatedTopologicalReduction second epsilon secondGamma tau.1}
    (dataEq : first = second) (gammaEq : HEq firstGamma secondGamma)
    (reductionEq : HEq firstReduction secondReduction)
    (generic : (∀ atom, (secondReduction.absoluteClockEdgePhase, secondReduction.absoluteClockAtomTimes) ∈
      (secondWF.definition73AtomBranchPresentationFamily atom).definition73RegularContactStateSet epsilon) ∧
      secondReduction.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain second.layers tau ∧
      Function.Injective secondReduction.absoluteClockAtomTimes) :
    (∀ atom, (firstReduction.absoluteClockEdgePhase, firstReduction.absoluteClockAtomTimes) ∈
      (firstWF.definition73AtomBranchPresentationFamily atom).definition73RegularContactStateSet epsilon) ∧
      firstReduction.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain first.layers tau ∧
      Function.Injective firstReduction.absoluteClockAtomTimes := by
  cases dataEq
  cases eq_of_heq gammaEq
  cases eq_of_heq reductionEq
  exact generic

/-- Read a phase through only the actual piece, trajectory, labeling and
line transports. The query time and the physical phase do not change. -/
private theorem phase_read_of_heq
    {first second : MoleculeData} {d : ℕ}
    {firstGamma : RawTrajectory d first.incidence.lineCount}
    {secondGamma : RawTrajectory d second.incidence.lineCount}
    {firstLabels : NormalizedLineLabeling first.incidence}
    {secondLabels : NormalizedLineLabeling second.incidence}
    {firstLine : first.incidence.Line} {secondLine : second.incidence.Line}
    (dataEq : first = second) (gammaEq : HEq firstGamma secondGamma)
    (labelsEq : HEq firstLabels secondLabels) (lineEq : HEq firstLine secondLine)
    (query : ℝ≥0) :
    firstGamma query (firstLabels firstLine) = secondGamma query (secondLabels secondLine) := by
  cases dataEq
  cases eq_of_heq gammaEq
  cases eq_of_heq labelsEq
  cases eq_of_heq lineEq
  rfl

private def pieceLineTransport {first second : LabeledMolecule}
    (pieceEq : first = second) (line : first.data.incidence.Line) :
    second.data.incidence.Line := pieceEq ▸ line

private theorem pieceLineTransport_heq {first second : LabeledMolecule}
    (pieceEq : first = second) (line : first.data.incidence.Line) :
    HEq (pieceLineTransport pieceEq line) line := by
  cases pieceEq
  rfl

private def pieceRootLineTransport {first second : LabeledMolecule}
    (pieceEq : first = second) (line : RootLine first.data.layers) :
    RootLine second.data.layers := pieceEq ▸ line

private theorem pieceRootLineTransport_heq {first second : LabeledMolecule}
    (pieceEq : first = second) (line : RootLine first.data.layers) :
    HEq (pieceRootLineTransport pieceEq line).1 line.1 := by
  cases pieceEq
  rfl

private theorem piece_label_read_of_heq {first second : LabeledMolecule}
    {firstLine : first.data.incidence.Line} {secondLine : second.data.incidence.Line}
    (pieceEq : first = second) (lineEq : HEq firstLine secondLine) :
    first.labels firstLine = second.labels secondLine := by
  cases pieceEq
  rw [eq_of_heq lineEq]

private abbrev rootRegular {parameters : Proposition325Parameters}
    {i : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (source : FullSource parameters i H) :=
  Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1

private abbrev rootStructural {parameters : Proposition325Parameters}
    {i : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (source : FullSource parameters i H) :=
  Section15StructuralSequence.ofRegular (rootRegular source)

private abbrev rootWhole {parameters : Proposition325Parameters}
    {i : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (source : FullSource parameters i H) :=
  Section15StructuralEngine.equation588CandidateMoleculeData (rootStructural source)

private abbrev rootTerminal {parameters : Proposition325Parameters}
    {i : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (source : FullSource parameters i H) :=
  ((rootRegular source).pieces (equation587TerminalPositiveLayer i)).1

private theorem lowerTerminal_rootLabel_mem {parameters : Proposition325Parameters}
    {i : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (source : FullSource parameters i H)
    (line : RootLine (rootTerminal source).data.layers) :
    (rootTerminal source).labels line.1 ∈ H := by
  have member : (rootTerminal source).labels line.1 ∈
      (rootTerminal source).labels.rootLabelSet (rootTerminal source).data.layers :=
    ((rootTerminal source).labels.mem_rootLabelSet (rootTerminal source).data.layers _).mpr
      ⟨line.1, line.2, rfl⟩
  change (rootTerminal source).labels line.1 ∈
    ((rootRegular source).pieces (equation587TerminalPositiveLayer i)).1.labels.rootLabelSet
      ((rootRegular source).pieces (equation587TerminalPositiveLayer i)).1.data.layers at member
  rw [(rootRegular source).piece_rootLabelSet_eq,
    equation587CurrentRootIndex_terminal, (rootRegular source).terminalRoot_eq] at member
  exact member

private def lowerTerminalToCandidateRoot {parameters : Proposition325Parameters}
    {i : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (source : FullSource parameters i H) :
    RootLine (rootTerminal source).data.layers ≃ RootLine (rootWhole source).layers :=
  (Section15StructuralEngine.equation588TerminalRootLineEquivCandidateRootLines
      (rootStructural source)).trans
    (Equiv.subtypeEquivRight (fun line => (rootWhole source).layers.mem_rootLines line))

private theorem literalRootChart_terminal {d q : ℕ}
    {parameters : Proposition325Parameters} {i : PositiveCumulantLayerIndex parameters.L}
    {H : RetainedSets q} (source : FullSource parameters i H.1)
    (current : Configuration d q) (line : RootLine (rootTerminal source).data.layers) :
    fullSourceLiteralRootChart source.1 (retainedRootConfiguration H current)
        (lowerTerminalToCandidateRoot source line) =
      current (definition46ParticleLabelEquivFin q
        ⟨(rootTerminal source).labels line.1, H.2 (lowerTerminal_rootLabel_mem source line)⟩) := by
  rw [fullSourceLiteralRootChart_apply]
  change retainedRootConfiguration H current
      ⟨(rootTerminal source).labels
          ((lowerTerminalToCandidateRoot source).symm
            (lowerTerminalToCandidateRoot source line)).1,
        lowerTerminal_rootLabel_mem source _⟩ = _
  rw [Equiv.symm_apply_apply]
  dsimp only [retainedRootConfiguration]
  rw [paperConfigurationMeasurableEquiv_symm_apply]
  rfl

/-- Consume exactly the literal endpoint readback already proved by the
actual previous-history endpoint theorem. No matching law is assumed. -/
private theorem originalEndpoint_terminalRoot_readback {d q : ℕ}
    {parameters : Proposition325Parameters} {i : PositiveCumulantLayerIndex parameters.L}
    {H : RetainedSets q} (source : FullSource parameters i H.1)
    (current : Configuration d q) (rootState : MoleculeRootConfiguration d (rootWhole source))
    (readback : ∀ label : {label : ℕ // label ∈ H.1},
      (fullSourceLiteralRootChart (d := d) source.1).symm rootState label =
        retainedRootConfiguration H current label)
    (line : RootLine (rootTerminal source).data.layers) :
    rootState (lowerTerminalToCandidateRoot source line) =
      current (definition46ParticleLabelEquivFin q
        ⟨(rootTerminal source).labels line.1, H.2 (lowerTerminal_rootLabel_mem source line)⟩) := by
  have same : (fullSourceLiteralRootChart (d := d) source.1).symm rootState =
      retainedRootConfiguration H current := funext readback
  have rootState_eq : rootState =
      fullSourceLiteralRootChart source.1 (retainedRootConfiguration H current) := by
    rw [← same, MeasurableEquiv.apply_symm_apply]
  rw [rootState_eq]
  exact literalRootChart_terminal source current line


private theorem canonical_previous_included
    {s q : ℕ} (M : Definition57OneLayerMolecule (i.1 + 1))
    (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
    (count : M.molecule.data.incidence.lineCount = q) (retained : RetainedSets q) :
    retained.1 ⊆ (remark513NormalizedOneLayerMolecule M s roots).molecule.labels.labelSet := by
  have normalized := remark513CanonicalOneLayerNormalizedLabelSet M s roots
  change (remark513NormalizedOneLayerMolecule M s roots).molecule.labels.labelSet =
    Finset.Icc 1 M.molecule.data.incidence.particleLineNumber at normalized
  rw [normalized, M.molecule.data.incidence.particleLineNumber_eq_lineCount, count]
  exact retained.2

private theorem canonical_top_named_particle
    {s : ℕ} (M : Definition57OneLayerMolecule (i.1 + 1))
    (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
    (line : M.molecule.data.incidence.Line)
    (member : (remark513NormalizedOneLayerMolecule M s roots).molecule.labels line ∈
      Finset.Icc 1 M.molecule.data.incidence.lineCount) :
    remark513CanonicalPhysicalNormalizedLineLabeling M s roots line =
      definition46ParticleLabelEquivFin M.molecule.data.incidence.lineCount
        ⟨(remark513NormalizedOneLayerMolecule M s roots).molecule.labels line, member⟩ := by
  apply Fin.ext
  rfl

/-- SAME current terminal physical source plus the corrected positive PAPER
history produces a true original whole physical source. The terminal is
canonically normalized only on nonroots; all original roots [1,s] remain
pointwise fixed and in the same Definition-3.3 class. Every whole initial
coordinate is the inverse T1 of its actual birth phase. The source-law,
phase matching, regularity, clocks and target rate are not caller premises. -/
theorem section6_ae_actualPositiveLayerTruncationSplice
    {d s : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (convention : InitialLinkBoundaryConvention)
    (i : PositiveCumulantLayerIndex parameters.L) (nextBound : i.1 + 1 ≤ parameters.L)
    (M : Definition57OneLayerMolecule (i.1 + 1))
    (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
    (onlyC : M.molecule.data.IsCMolecule)
    (H : RetainedSets M.molecule.data.incidence.lineCount)
    (source : FullSource parameters i H.1) :
    let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
    let regular := Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1
    let top := (remark513NormalizedOneLayerMolecule M s roots).molecule
    let topLabels := remark513CanonicalPhysicalNormalizedLineLabeling M s roots
    let topLayer : Definition57IsSingleLayerAt (i.1 + 1) top := M.isSingleLayerAt
    let previous := canonical_previous_included M roots rfl H
    let S := appendSequence regular nextBound top topLayer previous
    let whole := S.terminalAnchoredCandidate
    ∀ᵐ input : Configuration d M.molecule.data.incidence.lineCount × History source.1 d i.1 le_rfl ∂volume,
      input.1 ∈ definition73PhysicalLabeledReductionTimeSet M.molecule.data parameters.epsilon parameters.tau
          topLabels (definition73RealAssociatedTimeDomain M.molecule.data.layers parameters.tau) →
      0 < paperHistoryKernel source.1 source.2 (retained_positive H) hd
          parameters.epsilon_positive parameters.tau fA (fun _ => convention) i.1 le_rfl
          (Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration regular
            (retainedRootConfiguration H input.1), input.2) →
      whole.labels.rootLabelSet whole.data.layers = Finset.Icc 1 s ∧
      Nonempty (LabeledMoleculeIso M.molecule top) ∧
      ∃ lowerInitial : Configuration d (equation588CandidateMoleculeData
          (Section15StructuralSequence.ofRegular regular)).incidence.lineCount,
        let terminalTrajectory := (alexanderModifiedDynamicsRegularRealization hd parameters.epsilon_positive
          (section5CausalReplayGoverning topLabels)).trajectory input.1
        let trajectories := appendedTrajectories regular nextBound top topLayer previous
          (lowerPieceTrajectory source hd parameters.tau lowerInitial) terminalTrajectory
        let pieceLabels := appendedLabels regular nextBound top topLayer previous topLabels
        spliceInitial S Identity.equivFin parameters.tau trajectories pieceLabels ∈
          definition73PhysicalLabeledReductionTimeSet whole.data parameters.epsilon parameters.tau Identity.equivFin
            (definition73RealAssociatedTimeDomain whole.data.layers parameters.tau) := by
  dsimp only
  let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
  let regular := Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1
  let lowerS := Section15StructuralSequence.ofRegular regular
  let deleted := section5FullSourcePieceDeletion lowerS source.2
  let top := (remark513NormalizedOneLayerMolecule M s roots).molecule
  let topLabels := remark513CanonicalPhysicalNormalizedLineLabeling M s roots
  let topLayer : Definition57IsSingleLayerAt (i.1 + 1) top := M.isSingleLayerAt
  let previous := canonical_previous_included M roots rfl H
  let S := appendSequence regular nextBound top topLayer previous
  let whole := S.terminalAnchoredCandidate
  let realization := alexanderModifiedDynamicsRegularRealization hd parameters.epsilon_positive
    (section5CausalReplayGoverning topLabels)
  let topPresentations := top.wellFormed.definition73AtomBranchPresentationFamily
  have topGeneric := top.wellFormed.parentAcyclic.definition73AtomLinearization.ae_definition73PhysicalInitial_actualReduction_regularContact_domain_injective
      top.wellFormed.linePathWellFormed topPresentations
      (lt_of_lt_of_le (by decide : 0 < 2) hd) parameters.epsilon_positive parameters.tau
  have topReplay := top.wellFormed.section5_ae_initial_labeledReduction_iff_alexanderReplay hd
    (by rw [topLayer.1]; omega) topLabels topPresentations parameters.tau parameters.epsilon_positive
    onlyC top.wellFormed.parentAcyclic.definition73AtomLinearization
  have projection := quasiMeasurePreserving_fst
    (μ := (volume : Measure (Configuration d top.data.incidence.lineCount)))
    (ν := (volume : Measure (History source.1 d i.1 le_rfl)))
  have topGenericJoint := projection.ae topGeneric
  have topReplayJoint := projection.ae topReplay
  filter_upwards [section6_ae_actualPreviousHistory_originalEndpoint parameters hd two f0 finite convention i H source,
    ae_history_originalPredecessors_generic parameters hd two f0 finite convention i H source,
    topGenericJoint, topReplayJoint]
    with input endpoint generic genericTop replayTop
  intro topMember positivePaper
  obtain ⟨output, lowerInitial, read, fiber, lowerReductions, lowerNamed, lowerGamma, _lowerActual,
    _lowerInitialized, _lowerActualNamed, _physicalEndpoint, _stages, histories, rootEndpoint, _joined⟩ :=
    endpoint positivePaper
  obtain ⟨topReduction, topNamed, _topDomain⟩ :=
    (replayTop (definition73RealAssociatedTimeDomain top.data.layers parameters.tau)).mp topMember
  let terminalTrajectory := realization.trajectory input.1
  have topInitial : terminalTrajectory 0 = input.1 := realization.trajectory_zero input.1
  have lowerGeneric := generic output lowerInitial read fiber
  let lowerTrajectory := lowerPieceTrajectory source hd parameters.tau lowerInitial
  let trajectories := appendedTrajectories regular nextBound top topLayer previous lowerTrajectory terminalTrajectory
  let pieceLabels := appendedLabels regular nextBound top topLayer previous topLabels
  let reductions := appendedReductions regular nextBound top topLayer previous parameters.tau
    lowerTrajectory terminalTrajectory lowerReductions topReduction
  have named : ∀ piece, (reductions piece).lineParticleEquiv = pieceLabels piece := by
    intro piece
    by_cases bounded : piece.1 ≤ i.1
    · have dataEq : (S.pieces piece).1.data = (regular.pieces (priorIndex nextBound piece bounded)).1.data :=
        congrArg LabeledMolecule.data (appendPiece_lower regular nextBound top topLayer piece bounded)
      have gammaEq : HEq (trajectories piece) (lowerTrajectory (priorIndex nextBound piece bounded)) := by
        dsimp only [trajectories, appendedTrajectories]
        rw [dite_eq_left bounded]
        exact cast_heq _ _
      have reductionEq : HEq (reductions piece) (lowerReductions (priorIndex nextBound piece bounded)) := by
        dsimp only [reductions, appendedReductions]
        rw [dite_eq_left bounded]
        exact (cast_heq _ _).trans (cast_heq _ _)
      have labelsEq : HEq (pieceLabels piece)
          (Identity.equivFin : NormalizedLineLabeling (regular.pieces (priorIndex nextBound piece bounded)).1.data.incidence) := by
        dsimp only [pieceLabels, appendedLabels]
        rw [dite_eq_left bounded]
        exact cast_heq _ _
      exact reduction_named_of_heq dataEq gammaEq reductionEq labelsEq (lowerNamed _)
    · have dataEq : (S.pieces piece).1.data = top.data :=
        congrArg LabeledMolecule.data (appendPiece_terminal regular nextBound top topLayer piece bounded)
      have gammaEq : HEq (trajectories piece) terminalTrajectory := by
        dsimp only [trajectories, appendedTrajectories]
        rw [dite_eq_right bounded]
        exact cast_heq _ _
      have reductionEq : HEq (reductions piece) topReduction := by
        dsimp only [reductions, appendedReductions]
        rw [dite_eq_right bounded]
        exact (cast_heq _ _).trans (cast_heq _ _)
      have labelsEq : HEq (pieceLabels piece) topLabels := by
        dsimp only [pieceLabels, appendedLabels]
        rw [dite_eq_right bounded]
        exact cast_heq _ _
      exact reduction_named_of_heq dataEq gammaEq reductionEq labelsEq topNamed
  have eachGeneric : ∀ piece,
      (∀ atom, ((reductions piece).absoluteClockEdgePhase, (reductions piece).absoluteClockAtomTimes) ∈
        ((S.pieces piece).1.wellFormed.definition73AtomBranchPresentationFamily atom).definition73RegularContactStateSet
          parameters.epsilon) ∧
      (reductions piece).absoluteClockAtomTimes ∈
        definition73RealAssociatedTimeDomain (S.pieces piece).1.data.layers parameters.tau ∧
      Function.Injective (reductions piece).absoluteClockAtomTimes := by
    intro piece
    by_cases bounded : piece.1 ≤ i.1
    · have dataEq : (S.pieces piece).1.data = (regular.pieces (priorIndex nextBound piece bounded)).1.data :=
        congrArg LabeledMolecule.data (appendPiece_lower regular nextBound top topLayer piece bounded)
      have gammaEq : HEq (trajectories piece) (lowerTrajectory (priorIndex nextBound piece bounded)) := by
        dsimp only [trajectories, appendedTrajectories]
        rw [dite_eq_left bounded]
        exact cast_heq _ _
      have reductionEq : HEq (reductions piece) (lowerReductions (priorIndex nextBound piece bounded)) := by
        dsimp only [reductions, appendedReductions]
        rw [dite_eq_left bounded]
        exact (cast_heq _ _).trans (cast_heq _ _)
      exact reduction_generic_of_heq (S.pieces piece).1.wellFormed
        (regular.pieces (priorIndex nextBound piece bounded)).1.wellFormed dataEq gammaEq reductionEq
        (lowerGeneric _ (lowerReductions _))
    · have dataEq : (S.pieces piece).1.data = top.data :=
        congrArg LabeledMolecule.data (appendPiece_terminal regular nextBound top topLayer piece bounded)
      have gammaEq : HEq (trajectories piece) terminalTrajectory := by
        dsimp only [trajectories, appendedTrajectories]
        rw [dite_eq_right bounded]
        exact cast_heq _ _
      have reductionEq : HEq (reductions piece) topReduction := by
        dsimp only [reductions, appendedReductions]
        rw [dite_eq_right bounded]
        exact (cast_heq _ _).trans (cast_heq _ _)
      exact reduction_generic_of_heq (S.pieces piece).1.wellFormed top.wellFormed
        dataEq gammaEq reductionEq (genericTop terminalTrajectory topReduction topInitial)
  have matching : ∀ (current next : PositiveCumulantLayerIndex (nextIndex i nextBound).1)
      (adjacent : current.1 + 1 = next.1) (line : RootLine (S.pieces current).1.data.layers),
      trajectories next 0 ((reductions next).lineParticleEquiv
        (S.interfaceLineEquiv current next adjacent line).1) =
      trajectories current parameters.tau.1 ((reductions current).lineParticleEquiv line.1) := by
    intro current next adjacent line
    rw [named current, named next]
    have currentBound : current.1 ≤ i.1 := by
      have upper := (Finset.mem_Icc.mp next.2).2
      change next.1 ≤ i.1 + 1 at upper
      omega
    by_cases nextLower : next.1 ≤ i.1
    · let oldCurrent := priorIndex nextBound current currentBound
      let oldNext := priorIndex nextBound next nextLower
      have oldAdjacent : oldCurrent.1 + 1 = oldNext.1 := adjacent
      have currentPieceEq : (S.pieces current).1 = (regular.pieces oldCurrent).1 :=
        appendPiece_lower regular nextBound top topLayer current currentBound
      let oldLine : RootLine (regular.pieces oldCurrent).1.data.layers :=
        pieceRootLineTransport currentPieceEq line
      have currentLineEq : HEq line.1 oldLine.1 :=
        (pieceRootLineTransport_heq currentPieceEq line).symm
      have nextPieceEq : (S.pieces next).1 = (regular.pieces oldNext).1 :=
        appendPiece_lower regular nextBound top topLayer next nextLower
      let oldNextLine := pieceLineTransport nextPieceEq
        (S.interfaceLineEquiv current next adjacent line).1
      have nextLineEq : HEq (S.interfaceLineEquiv current next adjacent line).1 oldNextLine :=
        (pieceLineTransport_heq nextPieceEq _).symm
      have labelRead := piece_label_read_of_heq nextPieceEq nextLineEq
      have currentLabelRead := piece_label_read_of_heq currentPieceEq currentLineEq
      have oldNextLabel : (regular.pieces oldNext).1.labels oldNextLine =
          (regular.pieces oldCurrent).1.labels oldLine.1 :=
        labelRead.symm.trans ((S.interfaceLineEquiv_label current next adjacent line).trans currentLabelRead)
      have sameNextLine : oldNextLine = (lowerS.interfaceLineEquiv oldCurrent oldNext oldAdjacent oldLine).1 :=
        (regular.pieces oldNext).1.labels.injective
          (oldNextLabel.trans (lowerS.interfaceLineEquiv_label oldCurrent oldNext oldAdjacent oldLine).symm)
      have nextGammaEq : HEq (trajectories next) (lowerTrajectory oldNext) := by
        dsimp only [trajectories, appendedTrajectories]
        rw [dite_eq_left nextLower]
        exact cast_heq _ _
      have nextLabelsEq : HEq (pieceLabels next)
          (Identity.equivFin : NormalizedLineLabeling (regular.pieces oldNext).1.data.incidence) := by
        dsimp only [pieceLabels, appendedLabels]
        rw [dite_eq_left nextLower]
        exact cast_heq _ _
      have nextPhaseRead : trajectories next 0
          ((pieceLabels next) (S.interfaceLineEquiv current next adjacent line).1) =
          lowerTrajectory oldNext 0
            (Identity.equivFin (lowerS.interfaceLineEquiv oldCurrent oldNext oldAdjacent oldLine).1) :=
        phase_read_of_heq (congrArg LabeledMolecule.data nextPieceEq) nextGammaEq nextLabelsEq
          (nextLineEq.trans (heq_of_eq sameNextLine)) 0
      have currentGammaEq : HEq (trajectories current) (lowerTrajectory oldCurrent) := by
        dsimp only [trajectories, appendedTrajectories]
        rw [dite_eq_left currentBound]
        exact cast_heq _ _
      have currentLabelsEq : HEq (pieceLabels current)
          (Identity.equivFin : NormalizedLineLabeling (regular.pieces oldCurrent).1.data.incidence) := by
        dsimp only [pieceLabels, appendedLabels]
        rw [dite_eq_left currentBound]
        exact cast_heq _ _
      have currentPhaseRead : trajectories current parameters.tau.1 ((pieceLabels current) line.1) =
          lowerTrajectory oldCurrent parameters.tau.1 (Identity.equivFin oldLine.1) :=
        phase_read_of_heq (congrArg LabeledMolecule.data currentPieceEq) currentGammaEq currentLabelsEq
          currentLineEq parameters.tau.1
      have result := adjacent_matching lowerS deleted Identity.equivFin (fun _ => Identity.equivFin)
        hd parameters.epsilon_positive parameters.tau lowerInitial oldCurrent oldNext oldAdjacent oldLine
      change lowerTrajectory oldNext 0
          (Identity.equivFin (lowerS.interfaceLineEquiv oldCurrent oldNext oldAdjacent oldLine).1) =
        lowerTrajectory oldCurrent parameters.tau.1 (Identity.equivFin oldLine.1) at result
      exact nextPhaseRead.trans (result.trans currentPhaseRead.symm)
    · have nextEq : next = equation587TerminalPositiveLayer (nextIndex i nextBound) := by
        apply Subtype.ext
        have upper := (Finset.mem_Icc.mp next.2).2
        change next.1 ≤ i.1 + 1 at upper
        change next.1 = i.1 + 1
        omega
      have currentEq : priorIndex nextBound current currentBound = equation587TerminalPositiveLayer i := by
        apply Subtype.ext
        change current.1 = i.1
        have nextValue : next.1 = i.1 + 1 := congrArg Subtype.val nextEq
        omega
      have terminalH : (regular.pieces (equation587TerminalPositiveLayer i)).1.labels.rootLabelSet
          (regular.pieces (equation587TerminalPositiveLayer i)).1.data.layers = H.1 :=
        (regular.piece_rootLabelSet_eq _).trans regular.terminalRoot_eq
      have currentPieceEq : (S.pieces current).1 = (regular.pieces (equation587TerminalPositiveLayer i)).1 :=
        (appendPiece_lower regular nextBound top topLayer current currentBound).trans
          (congrArg (fun piece => (regular.pieces piece).1) currentEq)
      let oldLine : RootLine (regular.pieces (equation587TerminalPositiveLayer i)).1.data.layers :=
        pieceRootLineTransport currentPieceEq line
      have currentLineEq : HEq line.1 oldLine.1 :=
        (pieceRootLineTransport_heq currentPieceEq line).symm
      let literalLabel := (regular.pieces (equation587TerminalPositiveLayer i)).1.labels oldLine.1
      have member : literalLabel ∈ H.1 := by
        rw [← terminalH]
        exact (LineLabeling.mem_rootLabelSet _ _ _).mpr ⟨oldLine.1, oldLine.2, rfl⟩
      let candidateRoot := lowerTerminalToCandidateRoot source oldLine
      have rootRead : lowerGamma
          (associatedTransportTime (equation588CandidateMoleculeData lowerS) parameters.tau.1)
          (Identity.equivFin candidateRoot.1) =
          input.1 (definition46ParticleLabelEquivFin _ ⟨literalLabel, H.2 member⟩) :=
        originalEndpoint_terminalRoot_readback source input.1
          (fun root => lowerGamma
            (associatedTransportTime (equation588CandidateMoleculeData lowerS) parameters.tau.1)
            (Identity.equivFin root.1)) rootEndpoint oldLine
      have historyRead := histories (equation587TerminalPositiveLayer i) parameters.tau.1 le_rfl oldLine.1
      have horizon : parameters.tau.1 + ((i.1 - 1 : ℕ) : ℝ≥0) * parameters.tau.1 =
          associatedTransportTime (equation588CandidateMoleculeData lowerS) parameters.tau.1 := by
        change _ = ((i.1 - 1 + 1 : ℕ) : ℝ≥0) * parameters.tau.1
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
      change lowerTrajectory (equation587TerminalPositiveLayer i) parameters.tau.1 (Identity.equivFin oldLine.1) =
        lowerGamma (parameters.tau.1 + ((i.1 - 1 : ℕ) : ℝ≥0) * parameters.tau.1)
          (Identity.equivFin (equation588PieceLineToCandidateRaw lowerS (equation587TerminalPositiveLayer i) oldLine.1))
        at historyRead
      rw [horizon] at historyRead
      have lowerEnd := historyRead.trans rootRead
      have nextPieceEq : (S.pieces next).1 = top :=
        appendPiece_terminal regular nextBound top topLayer next nextLower
      let topLine : top.data.incidence.Line := pieceLineTransport nextPieceEq
        (S.interfaceLineEquiv current next adjacent line).1
      have topLineEq : HEq (S.interfaceLineEquiv current next adjacent line).1 topLine :=
        (pieceLineTransport_heq nextPieceEq _).symm
      have sameLabel : top.labels topLine = literalLabel := by
        have topLabelRead := piece_label_read_of_heq nextPieceEq topLineEq
        have currentLabelRead := piece_label_read_of_heq currentPieceEq currentLineEq
        exact topLabelRead.symm.trans
          ((S.interfaceLineEquiv_label current next adjacent line).trans currentLabelRead)
      have normalized : top.labels.labelSet = Finset.Icc 1 top.data.incidence.particleLineNumber :=
        remark513CanonicalOneLayerNormalizedLabelSet M s roots
      have topMemberLabel : top.labels topLine ∈ Finset.Icc 1 top.data.incidence.lineCount := by
        rw [← top.data.incidence.particleLineNumber_eq_lineCount, ← normalized]
        exact (top.labels.mem_labelSet _).mpr ⟨topLine, rfl⟩
      have coordinateRead := canonical_top_named_particle M roots topLine topMemberLabel
      have currentRead : terminalTrajectory 0 (topLabels topLine) =
          input.1 (definition46ParticleLabelEquivFin _ ⟨literalLabel, H.2 member⟩) := by
        rw [topInitial, coordinateRead]
        exact congrArg input.1
          (congrArg (definition46ParticleLabelEquivFin _) (Subtype.ext sameLabel))
      have nextGammaEq : HEq (trajectories next) terminalTrajectory := by
        dsimp only [trajectories, appendedTrajectories]
        rw [dite_eq_right nextLower]
        exact cast_heq _ _
      have nextLabelsEq : HEq (pieceLabels next) topLabels := by
        dsimp only [pieceLabels, appendedLabels]
        rw [dite_eq_right nextLower]
        exact cast_heq _ _
      have nextPhaseRead : trajectories next 0
          ((pieceLabels next) (S.interfaceLineEquiv current next adjacent line).1) =
          terminalTrajectory 0 (topLabels topLine) :=
        phase_read_of_heq (congrArg LabeledMolecule.data nextPieceEq) nextGammaEq nextLabelsEq topLineEq 0
      have currentGammaEq : HEq (trajectories current)
          (lowerTrajectory (equation587TerminalPositiveLayer i)) := by
        rw [← currentEq]
        dsimp only [trajectories, appendedTrajectories]
        rw [dite_eq_left currentBound]
        exact cast_heq _ _
      have currentLabelsEq : HEq (pieceLabels current)
          (Identity.equivFin : NormalizedLineLabeling
            (regular.pieces (equation587TerminalPositiveLayer i)).1.data.incidence) := by
        rw [← currentEq]
        dsimp only [pieceLabels, appendedLabels]
        rw [dite_eq_left currentBound]
        exact cast_heq _ _
      have currentPhaseRead : trajectories current parameters.tau.1 ((pieceLabels current) line.1) =
          lowerTrajectory (equation587TerminalPositiveLayer i) parameters.tau.1
            (Identity.equivFin oldLine.1) :=
        phase_read_of_heq (congrArg LabeledMolecule.data currentPieceEq) currentGammaEq currentLabelsEq
          currentLineEq parameters.tau.1
      exact nextPhaseRead.trans ((currentRead.trans lowerEnd.symm).trans currentPhaseRead.symm)
  refine ⟨?_, ⟨remark513NormalizedRepresentativeIso M.molecule s roots⟩, lowerInitial, ?_⟩
  · exact S.terminalAnchoredCandidate_rootLabelSet.trans
      (remark513CanonicalOneLayerRootLabelSet M s roots)
  · exact actual_birthSplice_mem_physicalSource S Identity.equivFin hd parameters.epsilon_positive
      parameters.tau trajectories reductions pieceLabels named (fun piece => (eachGeneric piece).1)
      (fun piece => (eachGeneric piece).2.1) (fun piece => (eachGeneric piece).2.2) matching

end
end Boltzmann.Estimates.Section6ActualPositiveLayerTruncationSplice
