module

public import Boltzmann.HardSphere.Section5ExceptionalTerminalWholeGeometricSupport
public import Boltzmann.HardSphere.Section5GeometricOperatorProductBound
public import Boltzmann.HardSphere.Section5SourcePieceForestIntegral
public import Boltzmann.HardSphere.Section5FullSourceDeletion

/-!
# The original positive-integral majorant for an exceptional terminal

The structural forward support theorem feeds the existing raw-fiber
transfer, finite geometric fibers and ordered operator expansion. Actual
root/nonroot disintegration and the existing splice volume theorem give
the literal initial-forest positive integral with its original epsilon
powers. Its whole absolute-Q majorant retains every original initial link.
No terminal regular qualification, reverse support or finite-integral
premise is introduced. The original outer source sum remains separate.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5ExceptionalTerminalPositiveIntegral
open Classical Boltzmann.Molecule MeasureTheory Set
open Section5GeometricSourceStages Section5GeometricSourceNullImages Section5GeometricPieceOperators
open Section5GeometricOperatorProduct Section5SourcePieceUnsignedQIntegral Section5SourcePieceForestIntegral
open Section5SpliceMeasure Section5SpliceWeight Definition322323GeometricDynamicsIntegral
open scoped NNReal ENNReal BigOperators
noncomputable section

/-- One original output conull set precedes every nonnegative density.
The original product is bounded by the SAME whole geometric operator with
exactly the original T1 and T2 shears; no reverse-support premise is used. -/
private theorem operator_bound
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence : Section15StructuralSequence parameters ell H)
    (full : ∀ piece, (sequence.pieces piece).1.data.IsFull)
    (globalDeleted : AllODeletedCMolecule (equation588CandidateMoleculeData sequence))
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ output : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount ∂volume,
      ∀ density : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount → ℝ,
        (∀ initial, 0 ≤ density initial) →
        operatorProduct sequence
          deleted labels pieceLabels hd positive tau density output ≤
        geometricUnsignedOperator globalDeleted labels hd positive tau
          (fun initial => density (equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ) initial))
          (equation593FinalShear labels (tau.1 : ℝ) output) := by
  let source := equation588CandidateMoleculeData sequence
  let stages := stage sequence deleted labels pieceLabels hd positive tau
  let pieces : Set (Configuration d source.incidence.lineCount) :=
    {initial | ∀ piece, stages (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial ∈
      pieceSupport sequence piece (deleted piece) labels (pieceLabels piece) hd positive tau}
  let supported := geometricReductionSupport globalDeleted labels hd positive tau ∩ pieces
  let endpoint := fun initial => geometricAllOTrajectory globalDeleted labels hd positive tau initial
    (associatedTransportTime source tau.1)
  let composite := composition sequence deleted labels pieceLabels hd positive tau
  have good : ∀ᵐ initial : Configuration d source.incidence.lineCount ∂volume,
      (initial ∈ supported ↔ initial ∈ pieces) ∧
        (initial ∈ supported → endpoint initial = composite initial) := by
    filter_upwards [Section5ExceptionalTerminalWholeGeometricSupport.ae_geometricPieceSupport_whole_geometric_support
      sequence full globalDeleted deleted labels pieceLabels hd positive tau] with initial forward
    have assembled (active : initial ∈ pieces) :
        initial ∈ geometricReductionSupport globalDeleted labels hd positive tau ∧ composite initial = endpoint initial :=
      forward active
    exact ⟨⟨fun active => active.2, fun active => ⟨(assembled active).1, active⟩⟩,
      fun active => (assembled active.2).2.symm⟩
  have wholeNull (bad : Set (Configuration d source.incidence.lineCount)) (badNull : volume bad = 0) :
      volume (endpoint '' (bad ∩ supported)) = 0 := by
    have images := volume_associatedReduction_physicalQuery_image_eq_zero
      (data := source) (lt_of_lt_of_le (by decide : 0 < 2) hd) positive tau.1
      (associatedTransportTime source tau.1) ⟨zero_le, le_rfl⟩ bad badNull
    apply measure_mono_null _ images
    rintro output ⟨initial, ⟨inBad, ⟨actual, _named⟩, _pieces⟩, rfl⟩
    refine ⟨geometricAllOTrajectory globalDeleted labels hd positive tau initial, actual, ?_, rfl⟩
    rw [geometricAllOTrajectory_zero]
    exact inBad
  have compositeNull (bad : Set (Configuration d source.incidence.lineCount)) (badNull : volume bad = 0) :
      volume (composite '' (bad ∩ pieces)) = 0 :=
    measure_mono_null (image_mono inter_subset_left)
      (volume_composition_image_of_null sequence deleted labels pieceLabels hd positive tau bad badNull)
  have finiteSupported (output : Configuration d source.incidence.lineCount) :
      {initial | endpoint initial = output ∧ initial ∈ supported}.Finite := by
    apply (finite_geometricSupportedFiber globalDeleted labels hd positive tau output).subset
    exact fun _ member => ⟨member.1, member.2.1⟩
  have transported := Section5OriginalUnsignedOperatorNaturality.ae_raw_fibers_of_supported_null_images
    endpoint composite supported pieces good wholeNull compositeNull finiteSupported
  let finalChart : Configuration d source.incidence.lineCount ≃ᵐ Configuration d source.incidence.lineCount :=
    MeasurableEquiv.piCongrRight fun particle => Kinetic.freeTransportMeasurableEquiv
      (equation593FinalShearDuration source (tau.1 : ℝ) (labels.symm particle))
  have finalPreserving : MeasurePreserving finalChart volume volume :=
    volume_preserving_pi fun particle => Kinetic.measurePreserving_freeTransport
      (equation593FinalShearDuration source (tau.1 : ℝ) (labels.symm particle))
  filter_upwards [finalPreserving.quasiMeasurePreserving.ae transported] with output equal
  intro density nonnegative
  have raw := (equal.1 (fun initial => density
    (equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ) initial))).2.2
  have raw' : geometricUnsignedOperator globalDeleted labels hd positive tau
      (pieces.indicator (fun initial => density
        (equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ) initial))) (finalChart output) =
      ∑' initial : {initial // finalChart (stages ell.1 le_rfl initial) = finalChart output},
        pieces.indicator (fun initial => density
          (equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ) initial)) initial.1 := by
    unfold geometricUnsignedOperator
    simp only [indicator_indicator]
    exact raw
  have identity : operatorProduct sequence deleted labels pieceLabels hd positive tau density output =
      geometricUnsignedOperator globalDeleted labels hd positive tau
        (pieces.indicator (fun initial => density
          (equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ) initial))) (finalChart output) := by
    rw [operatorProduct_eq_rawFiber]
    have fiberEq : (fun initial => finalChart (stages ell.1 le_rfl initial) = finalChart output) =
        (fun initial => stages ell.1 le_rfl initial = output) := by
      funext initial
      exact propext finalChart.injective.eq_iff
    rw [fiberEq] at raw'
    exact raw'.symm
  rw [identity]
  apply Section5GeometricOperatorProductBound.geometricUnsignedOperator_mono
  intro initial
  exact Set.indicator_le_self' (fun current _ => nonnegative _) initial

section RootBound

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (sequence : Section15StructuralSequence parameters ell H)
  (full : ∀ piece, (sequence.pieces piece).1.data.IsFull)
  (globalDeleted : AllODeletedCMolecule (equation588CandidateMoleculeData sequence))
  (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
  (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
  (pieceLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

include full in
/-- On one original root conull set, all nonnegative inputs satisfy the
actual epsilon-weighted nonroot bound. Infinite nonnegative integrals are
allowed; the final shear is removed at the SAME root. -/
private theorem root_operator_bound :
    let source := equation588CandidateMoleculeData sequence
    ∀ᵐ root : MoleculeRootConfiguration d source ∂volume,
      ∀ density : Configuration d source.incidence.lineCount → ℝ,
        (∀ initial, 0 ≤ density initial) →
        ENNReal.ofReal (associatedIntegralEpsilonFactor d source epsilon) *
          (∫⁻ nonroot : MoleculeNonrootConfiguration d source, ENNReal.ofReal
            (operatorProduct sequence
              deleted labels pieceLabels hd positive tau density
              (assembleMoleculeConfiguration labels (root, nonroot)))) ≤
        ENNReal.ofReal (associatedIntegralEpsilonFactor d source epsilon) *
          (∫⁻ nonroot : MoleculeNonrootConfiguration d source, ENNReal.ofReal
            (geometricUnsignedOperator globalDeleted labels hd positive tau
              (fun initial => density (equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ) initial))
              (assembleMoleculeConfiguration labels (root, nonroot)))) := by
  let source := equation588CandidateMoleculeData sequence
  haveI : SigmaFinite (volume : Measure (MoleculeRootConfiguration d source)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d source)) := Measure.pi.sigmaFinite _
  let chart := moleculeConfigurationSplitMeasurableEquiv d source labels
  have inversePreserving : MeasurePreserving chart.symm
      ((volume : Measure (MoleculeRootConfiguration d source)).prod
        (volume : Measure (MoleculeNonrootConfiguration d source)))
      (volume : Measure (Configuration d source.incidence.lineCount)) :=
    (measurePreserving_moleculeConfigurationSplitMeasurableEquiv d source labels).symm
  have operators := operator_bound sequence full globalDeleted deleted
    labels pieceLabels hd positive tau
  filter_upwards [Measure.ae_ae_of_ae_prod (inversePreserving.quasiMeasurePreserving.ae operators)]
    with root good
  intro density nonnegative
  apply mul_le_mul_right
  let whole := geometricUnsignedOperator globalDeleted labels hd positive tau
    (fun initial => density (equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ) initial))
  have bound : (∫⁻ nonroot : MoleculeNonrootConfiguration d source, ENNReal.ofReal
      (operatorProduct sequence
        deleted labels pieceLabels hd positive tau density
        (assembleMoleculeConfiguration labels (root, nonroot)))) ≤
      ∫⁻ nonroot : MoleculeNonrootConfiguration d source, ENNReal.ofReal
        (whole (equation593FinalShear labels (tau.1 : ℝ)
          (assembleMoleculeConfiguration labels (root, nonroot)))) := by
    apply lintegral_mono_ae
    filter_upwards [good] with nonroot ordered
    apply ENNReal.ofReal_le_ofReal
    have result := ordered density nonnegative
    simpa only [chart, moleculeConfigurationSplitMeasurableEquiv_symm_apply] using result
  apply bound.trans_eq
  simp_rw [equation593FinalShear_assemble]
  exact (measurePreserving_equation593NonrootShear d source (tau.1 : ℝ)).lintegral_comp_emb
    (equation593NonrootShearMeasurableEquiv d source (tau.1 : ℝ)).measurableEmbedding
    (fun nonroot => ENNReal.ofReal (whole (assembleMoleculeConfiguration labels (root, nonroot))))

end RootBound

/-- The actual literal L input, original product volumes, all epsilon
factors and genuine geometric piece operators are bounded by the SAME
whole geometric absolute-Q integral. All deletion witnesses and coordinate
maps are supplied internally. ONE root conull set precedes every original
forest, density and boundary choice; infinity is retained. -/
theorem geometricSourcePiece_literalForest_positive_majorant
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence : Section15StructuralSequence parameters ell H)
    (full : ∀ piece, (sequence.pieces piece).1.data.IsFull)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    let structural := sequence
    let source := equation588CandidateMoleculeData sequence
    let deleted := section5FullSourcePieceDeletion structural full
    let globalDeleted := section5FullSourceWholeDeletion structural full
    ∃ coordinates : (∀ piece : PositiveCumulantLayerIndex ell.1,
        NonrootLine (sequence.pieces piece).1.data.layers → PhasePoint d) ≃ᵐ
        MoleculeNonrootConfiguration d source,
      (∀ z piece (line : NonrootLine (sequence.pieces piece).1.data.layers),
        ∃ target : NonrootLine source.layers,
          target.1 = equation588PieceLineToCandidateRaw sequence piece line.1 ∧
          coordinates z target = z piece line) ∧
      MeasurePreserving coordinates ∧
      associatedIntegralEpsilonFactor d source epsilon =
        (∏ piece : PositiveCumulantLayerIndex ell.1,
          associatedIntegralEpsilonFactor d (sequence.pieces piece).1.data epsilon) ∧
      ∀ᵐ root : MoleculeRootConfiguration d source ∂volume,
        ∀ (forest : Equation571InitialForestSummand (sequence.roots (equation588ZeroRootIndex ell)))
          (realizes : forest.Realizes (sequence.pieces (equation588FirstPositiveLayer ell)).1)
          (fA : ApproximateOneParticleDensity d)
          (boundary : (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Link →
            InitialLinkBoundaryConvention),
        let input := sourcePieceLiteralForestBirthInput structural forest realizes labels tau epsilon fA boundary
        (∏ piece : PositiveCumulantLayerIndex ell.1,
          ENNReal.ofReal (associatedIntegralEpsilonFactor d (sequence.pieces piece).1.data epsilon)) *
          (∫⁻ z, ENNReal.ofReal
            (operatorProduct structural deleted labels pieceLabels hd positive tau input
              (assembleMoleculeConfiguration labels (root, coordinates z)))) ≤
          geometricUnsignedIntegral globalDeleted labels (by exact Nat.le_refl 1) hd positive tau fA
            (fun link => boundary (equation588CandidateRawLinkEquivFirstPieceLink sequence link)) root := by
  let structural := sequence
  let source := equation588CandidateMoleculeData sequence
  let deleted := section5FullSourcePieceDeletion structural full
  let globalDeleted := section5FullSourceWholeDeletion structural full
  obtain ⟨coordinates, owners, preserving, factor, _shear⟩ :=
    structuralSplice_nonrootVolume_epsilon_and_finalShear structural d epsilon positive
  refine ⟨coordinates, owners, preserving, factor, ?_⟩
  filter_upwards [root_operator_bound sequence full globalDeleted deleted labels pieceLabels hd positive tau]
    with root bound
  intro forest realizes fA boundary
  let globalBoundary := fun link => boundary (equation588CandidateRawLinkEquivFirstPieceLink sequence link)
  have inputs : sourcePieceLiteralForestBirthInput structural forest realizes labels tau epsilon fA boundary =
      sourcePieceUnsignedBirthInput structural labels tau epsilon fA globalBoundary := by
    funext z
    dsimp only [sourcePieceLiteralForestBirthInput, sourcePieceUnsignedBirthInput]
    congr 1
    exact (structuralSplice_initialLinkFactor_eq_literalForestProduct structural forest realizes
      (pieceLabels (equation588FirstPositiveLayer ell)) labels boundary epsilon z).symm
  let unsigned := sourcePieceUnsignedBirthInput structural labels tau epsilon fA globalBoundary
  have nonnegative (initial) : 0 ≤ unsigned initial := by
    have shifted := sourcePieceUnsignedBirthInput_comp_initialShear structural labels tau positive fA globalBoundary
      ((equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ)).symm initial)
    rw [MeasurableEquiv.apply_symm_apply] at shifted
    rw [show unsigned initial = _ from shifted]
    exact abs_nonneg _
  have ordered := bound unsigned nonnegative
  have sheared := fun initial => sourcePieceUnsignedBirthInput_comp_initialShear
    structural labels tau positive fA globalBoundary initial
  have result : ENNReal.ofReal (associatedIntegralEpsilonFactor d source epsilon) *
      (∫⁻ nonroot : MoleculeNonrootConfiguration d source, ENNReal.ofReal
        (operatorProduct structural deleted labels pieceLabels hd positive tau
          (sourcePieceUnsignedBirthInput structural labels tau epsilon fA globalBoundary)
          (assembleMoleculeConfiguration labels (root, nonroot)))) ≤
      geometricUnsignedIntegral globalDeleted labels (by exact Nat.le_refl 1)
        hd positive tau fA globalBoundary root := by
    simpa only [structural, unsigned, sheared, geometricUnsignedIntegral] using ordered
  rw [← inputs] at result
  have prefactor :
      (∏ piece : PositiveCumulantLayerIndex ell.1,
        ENNReal.ofReal (associatedIntegralEpsilonFactor d (sequence.pieces piece).1.data epsilon)) =
      ENNReal.ofReal (associatedIntegralEpsilonFactor d source epsilon) := by
    rw [factor, ENNReal.ofReal_prod_of_nonneg (fun _ _ => (associatedIntegralEpsilonFactor_pos positive).le)]
  let integrand : MoleculeNonrootConfiguration d source → ℝ≥0∞ := fun nonroot => ENNReal.ofReal
    (operatorProduct structural deleted labels pieceLabels hd positive tau
      (sourcePieceLiteralForestBirthInput structural forest realizes labels tau epsilon fA boundary)
      (assembleMoleculeConfiguration labels (root, nonroot)))
  have integralEq := preserving.lintegral_comp_emb coordinates.measurableEmbedding integrand
  have productEq := (congrArg (fun value => value * (∫⁻ z, integrand (coordinates z))) prefactor).trans
    (congrArg (fun value => ENNReal.ofReal (associatedIntegralEpsilonFactor d source epsilon) * value) integralEq)
  exact productEq.le.trans result


end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5ExceptionalTerminalPositiveIntegral

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5ExceptionalTerminalPositiveIntegral
open Boltzmann.Molecule MeasureTheory
open Section5GeometricOperatorProduct Definition322323GeometricDynamicsIntegral
open scoped NNReal ENNReal
noncomputable section

/-- The existing structural root majorant, before specializing its input
to a forest. This is the identical proven bound for the actual exceptional
terminal and retains one root conull set before every nonnegative input. -/
theorem ae_root_structuralGeometricOperatorProduct_lintegral_le_whole
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence : Section15StructuralSequence parameters ell H)
    (full : ∀ piece, (sequence.pieces piece).1.data.IsFull)
    (globalDeleted : AllODeletedCMolecule (equation588CandidateMoleculeData sequence))
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    let source := equation588CandidateMoleculeData sequence
    ∀ᵐ root : MoleculeRootConfiguration d source ∂volume,
      ∀ density : Configuration d source.incidence.lineCount → ℝ,
        (∀ initial, 0 ≤ density initial) →
        ENNReal.ofReal (associatedIntegralEpsilonFactor d source epsilon) *
          (∫⁻ nonroot : MoleculeNonrootConfiguration d source, ENNReal.ofReal
            (operatorProduct sequence
              deleted labels pieceLabels hd positive tau density
              (assembleMoleculeConfiguration labels (root, nonroot)))) ≤
        ENNReal.ofReal (associatedIntegralEpsilonFactor d source epsilon) *
          (∫⁻ nonroot : MoleculeNonrootConfiguration d source, ENNReal.ofReal
            (geometricUnsignedOperator globalDeleted labels hd positive tau
              (fun initial => density (equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ) initial))
              (assembleMoleculeConfiguration labels (root, nonroot)))) :=
  root_operator_bound sequence full globalDeleted deleted labels pieceLabels hd positive tau

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5ExceptionalTerminalPositiveIntegral
