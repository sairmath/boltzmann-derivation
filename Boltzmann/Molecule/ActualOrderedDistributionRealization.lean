module

public import Boltzmann.Molecule.ActualNormalizedParameterizedProfileLimit
public import Boltzmann.Molecule.NonfullJointRadonCharacterization

/-!
# Positive joint realization of the actual ordered hybrid profile limit

Proposition 8.14 / Remark 8.15, printed pp.72--74. This is the local actual
first-cut / free-child-cut pattern with outputs FF, FX, X, not arbitrary
operation sequences or full Proposition 8.18. The literal positive-scale
pairing below uses the independent full chain/copy measures, actual anchored
parameterized states, signed clocks, ALL original fixed phases, and each
output's own epsilon factor. Consumed ov-copy deltas are exact; the remaining
vector/radial factors share one regularization scale.

The positive linear functional is DEFINED by that ordered common limit.
Its Riesz measure is then proved equal to the existing normalized nonfull
regular joint measure. Thus arbitrary nonnegative tests and measurable event
restrictions have a genuine positive-measure consumer, without claiming
indicator-weighted profile convergence or a classical law at every fixed
tuple. No source/L1/alignment/limit premise is supplied by the caller.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOrderedDistributionRealization

open Classical MeasureTheory Filter Set TopologicalSpace
open ActualFullKernelJointPairing ActualMaskedBranchRemainder MaskedVectorRemainder
open ActualNestedConsumedMask ActualUnionSourceNestedFactors
open OriginalUnionMaskedProfileSourceLimit OriginalUnionStarSource
open NonfullFixedCoordinateTransfer NonfullJointRadonCharacterization
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputCarriers
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutOutputVolume
open MoleculeData.GeneralCutAnchoredIntegral MoleculeData.GeneralCutOrderedCoordinates
open GeneralCutFreeFixedParameters
open scoped Topology ENNReal CompactlySupported

noncomputable section

variable {d : ℕ}
variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "M" => data.incidence
local notation "FreeData" => generalCutOutputData data wellFormed selection true
local notation "FreeWF" => generalCutOutputData_wellFormed data wellFormed selection true
local notation "Free" => MoleculeData.incidence FreeData
local notation "Joint" => Definition73RealAssociatedVariables d M ×
  Definition73FixedPhaseConfiguration d M

private instance jointBorel : BorelSpace (Joint) := by
  change BorelSpace (((Definition73StarEdge M → PhasePoint d) × ((M).Atom → ℝ)) ×
    (Definition73FixedEdge M → PhasePoint d))
  infer_instance

private instance jointLocallyCompact : LocallyCompactSpace (Joint) := by
  change LocallyCompactSpace (((Definition73StarEdge M → PhasePoint d) × ((M).Atom → ℝ)) ×
    (Definition73FixedEdge M → PhasePoint d))
  infer_instance

private instance jointPseudoMetrizable : PseudoMetrizableSpace (Joint) := by
  change PseudoMetrizableSpace (((Definition73StarEdge M → PhasePoint d) × ((M).Atom → ℝ)) ×
    (Definition73FixedEdge M → PhasePoint d))
  infer_instance

private instance jointSigmaCompact : SigmaCompactSpace (Joint) := by
  change SigmaCompactSpace (((Definition73StarEdge M → PhasePoint d) × ((M).Atom → ℝ)) ×
    (Definition73FixedEdge M → PhasePoint d))
  infer_instance

/-- The literal C785 ordered normalized hybrid pairing, now tested on the
original star/time and ALL-fixed joint carrier. It is not a singular-source
integral at positive scale and is not defined using that source measure. -/
def orderedProfilePairing
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (childSelection : Finset (Free).Atom) (epsilon : ℝ)
    (vectorProfiles : (M).Atom → Bool → PhasePoint d → ℝ)
    (radialProfiles : (M).Atom → ℝ → ℝ) (Q : Joint → ℝ) (scale : ℝ) : ℝ :=
  let freeName := fun atom : (Free).Atom =>
    (generalCutOutputAtomEquiv data wellFormed selection true atom).val
  let originalChildSelection := childSelection.image freeName
  let H := (UnionPhaseBlocks wellFormed.linePathWellFormed
    selection originalChildSelection d × Definition73FixedPhaseConfiguration d M) ×
      Definition73RealAtomTimes M
  let state := fun input : H =>
    (allEdgeReader wellFormed.linePathWellFormed selection originalChildSelection
      d input.1.2 input.1.1, input.2)
  let whole := generalCutOriginalBranchPresentationFamily
    wellFormed.linePathWellFormed wellFormed.parentAcyclic selection presentations
  let free := generalCutOutputBranchPresentationFamily data wellFormed selection true whole
  let parentMask := actualConsumedMask wellFormed.linePathWellFormed presentations selection
  let childMask := actualConsumedMask (FreeWF).linePathWellFormed free childSelection
  let childWhole := generalCutOriginalBranchPresentationFamily
    (FreeWF).linePathWellFormed (FreeWF).parentAcyclic childSelection free
  let scaledVectors := fun atom branch point => ENNReal.ofReal
    (scale ^ Module.finrank ℝ (PhasePoint d) * vectorProfiles atom branch (scale • point))
  let scaledRadial := fun atom radius => ENNReal.ofReal
    (scale * radialProfiles atom (scale * radius))
  let inheritedVectors := fun atom branch point =>
    maskedVectorCoordinateProfile parentMask scaledVectors (freeName atom) branch point
  let childProfiles := maskedResidualProfiles childMask inheritedVectors
    (fun atom => scaledRadial (freeName atom))
  let sourceInput := fun input : H =>
    (starReader wellFormed.linePathWellFormed selection originalChildSelection d input.1.1,
      input.2)
  let parentInput := fun input : H =>
    generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d (sourceInput input)
  let childInput := fun input : H =>
    generalCutOutputRealAssociatedMeasurableEquiv
      FreeData FreeWF childSelection d (parentInput input).1
  let parentAnchors := fun input : H =>
    generalCutAnchoredParameters data wellFormed selection d input.1.2 (parentInput input).1
  let childAnchors := fun input : H =>
    generalCutAnchoredParameters FreeData FreeWF childSelection d
      (generalCutFreeFixedParameters data wellFormed selection d input.1.2) (childInput input).1
  let freeFactor := fun input : H =>
    definition73AllEdgeProfileFluxProduct
      (generalCutOutputBranchPresentationFamily FreeData FreeWF childSelection true childWhole)
      epsilon (fun atom => childProfiles
        (generalCutOutputAtomEquiv FreeData FreeWF childSelection true atom).val)
      (generalCutOutputParameterizedState FreeData FreeWF childSelection d true
        (childAnchors input) (childInput input).1)
  let middleFactor := fun input : H =>
    definition73AllEdgeProfileFluxProduct
      (generalCutOutputBranchPresentationFamily FreeData FreeWF childSelection false childWhole)
      epsilon (fun atom => childProfiles
        (generalCutOutputAtomEquiv FreeData FreeWF childSelection false atom).val)
      (generalCutOutputParameterizedState FreeData FreeWF childSelection d false
        (childAnchors input) (childInput input).2)
  let fixedFactor := fun input : H =>
    definition73AllEdgeProfileFluxProduct
      (generalCutOutputBranchPresentationFamily data wellFormed selection false whole)
      epsilon (fun atom => maskedResidualProfiles parentMask scaledVectors scaledRadial
        (generalCutOutputAtomEquiv data wellFormed selection false atom).val)
      (generalCutOutputParameterizedState data wellFormed selection d false
        (parentAnchors input) (parentInput input).2)
  let outputProduct := fun input : H =>
    ((ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (generalCutOutputData FreeData FreeWF childSelection true).incidence epsilon) *
          freeFactor input) *
      (ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (generalCutOutputData FreeData FreeWF childSelection false).incidence epsilon) *
          middleFactor input)) *
      (ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (generalCutOutputData data wellFormed selection false).incidence epsilon) *
          fixedFactor input)
  orderedIntegral data wellFormed selection childSelection d (fun input : H =>
    (outputProduct input).toReal * Q (nonfullFixedCoordinateMeasurableEquiv (state input)))

/-- The common-scale limit of the independently defined literal pairing. -/
def orderedProfileLimit
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (childSelection : Finset (Free).Atom) (epsilon : ℝ)
    (vectorProfiles : (M).Atom → Bool → PhasePoint d → ℝ)
    (radialProfiles : (M).Atom → ℝ → ℝ) (Q : Joint → ℝ) : ℝ :=
  limUnder atTop (orderedProfilePairing data wellFormed selection presentations
    childSelection epsilon vectorProfiles radialProfiles Q)

variable (schedule : data.incidence.Definition73AtomLinearization)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (childSelection : Finset
    (MoleculeData.incidence (generalCutOutputData data wellFormed selection true)).Atom)
  (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
  (vectorProfiles : data.incidence.Atom → Bool → PhasePoint d → ℝ)
  (radialProfiles : data.incidence.Atom → ℝ → ℝ)
  (vectorNonnegative : ∀ atom branch point, 0 ≤ vectorProfiles atom branch point)
  (radialNonnegative : ∀ atom radius, 0 ≤ radialProfiles atom radius)
  (vectorCompact : ∀ atom branch, HasCompactSupport (vectorProfiles atom branch))
  (radialCompact : ∀ atom, HasCompactSupport (radialProfiles atom))
  (vectorMass : ∀ atom branch, ∫ point : PhasePoint d, vectorProfiles atom branch point = 1)
  (radialMass : ∀ atom, ∫ radius : ℝ, radialProfiles atom radius = 1)

local notation "μ" => ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) •
  nonfullFixedRegularJointMeasure (d := d) schedule presentations epsilon

include wellFormed in
private theorem normalizedFinite : IsFiniteMeasureOnCompacts (μ) := by
  letI := isFiniteMeasureOnCompacts_nonfullFixedRegularJointMeasure
    (d := d) schedule wellFormed.linePathWellFormed presentations epsilon
  exact IsFiniteMeasureOnCompacts.smul _ ENNReal.ofReal_ne_top

include wellFormed in
private theorem normalizedRegular : (μ).Regular := by
  letI := regular_nonfullFixedRegularJointMeasure
    (d := d) schedule wellFormed.linePathWellFormed presentations epsilon
  exact Measure.Regular.smul ENNReal.ofReal_ne_top

include hd hepsilon vectorNonnegative radialNonnegative vectorCompact radialCompact
  vectorMass radialMass

/-- Actual existence of the common compact-test limit on the retained joint
carrier, using the C785 theorem rather than a supplied convergence premise. -/
theorem tendsto_orderedProfilePairing (Q : C_c(Joint, ℝ)) :
    Tendsto (orderedProfilePairing data wellFormed selection presentations childSelection
      epsilon vectorProfiles radialProfiles Q) atTop (𝓝 (∫ input, Q input ∂μ)) := by
  have result :=
    ActualNormalizedParameterizedProfileLimit.finite_and_tendsto_actualNormalizedParameterizedProfile_regularSource
      data wellFormed selection schedule presentations childSelection hd hepsilon
      (fun state => Q (nonfullFixedCoordinateMeasurableEquiv state))
      (Q.continuous.comp continuous_nonfullFixedCoordinateMeasurableEquiv)
      (hasCompactSupport_nonfullFixedCoordinatePullback Q.hasCompactSupport)
      vectorProfiles radialProfiles vectorNonnegative radialNonnegative
      vectorCompact radialCompact vectorMass radialMass
  have limit := result.2.2
  change Tendsto (orderedProfilePairing data wellFormed selection presentations childSelection
    epsilon vectorProfiles radialProfiles Q) atTop
      (𝓝 (∫ input : Joint,
        Q (nonfullFixedCoordinateMeasurableEquiv
          ((nonfullFixedCoordinateMeasurableEquiv (d := d) («M» := data.incidence)).symm input))
        ∂μ)) at limit
  simpa only [MeasurableEquiv.apply_symm_apply] using limit

/-- The literal ordered limit, not just its existence, equals the actual
normalized joint integral for every compact continuous joint test. -/
theorem orderedProfileLimit_eq_integral (Q : C_c(Joint, ℝ)) :
    orderedProfileLimit data wellFormed selection presentations childSelection
      epsilon vectorProfiles radialProfiles Q = ∫ input, Q input ∂μ := by
  exact (tendsto_orderedProfilePairing data wellFormed selection schedule presentations
    childSelection hd hepsilon vectorProfiles radialProfiles vectorNonnegative radialNonnegative
    vectorCompact radialCompact vectorMass radialMass Q).limUnder_eq

/-- Positive linearity is proved for the ACTUAL common-limit functional.
The source integral is used to prove its laws, not to define its values. -/
def orderedLimitPositiveLinearMap : C_c(Joint, ℝ) →ₚ[ℝ] ℝ := by
  letI := normalizedFinite (d := d) data wellFormed schedule presentations (epsilon := epsilon)
  let integralMap : C_c(Joint, ℝ) →ₚ[ℝ] ℝ :=
    CompactlySupportedContinuousMap.integralPositiveLinearMap (μ)
  have agreement (Q : C_c(Joint, ℝ)) :
      orderedProfileLimit data wellFormed selection presentations childSelection
        epsilon vectorProfiles radialProfiles Q = integralMap Q :=
    orderedProfileLimit_eq_integral data wellFormed selection schedule presentations
      childSelection hd hepsilon vectorProfiles radialProfiles vectorNonnegative radialNonnegative
      vectorCompact radialCompact vectorMass radialMass Q
  refine PositiveLinearMap.mk₀
    { toFun := fun Q => orderedProfileLimit data wellFormed selection presentations
        childSelection epsilon vectorProfiles radialProfiles Q
      map_add' := ?_
      map_smul' := ?_ } ?_
  · intro Q R
    rw [agreement, agreement, agreement]
    exact map_add integralMap Q R
  · intro scalar Q
    rw [agreement, agreement]
    exact map_smul integralMap scalar Q
  · intro Q hQ
    change 0 ≤ orderedProfileLimit data wellFormed selection presentations childSelection
      epsilon vectorProfiles radialProfiles Q
    rw [agreement]
    exact integralMap.map_nonneg hQ

/-- The positive functional's value is the literal common-scale limit. -/
theorem orderedLimitPositiveLinearMap_apply (Q : C_c(Joint, ℝ)) :
    orderedLimitPositiveLinearMap data wellFormed selection schedule presentations childSelection
      hd hepsilon vectorProfiles radialProfiles vectorNonnegative radialNonnegative
      vectorCompact radialCompact vectorMass radialMass Q =
    orderedProfileLimit data wellFormed selection presentations childSelection
      epsilon vectorProfiles radialProfiles Q := rfl

/-- Construct the positive joint measure by Riesz representation of the
literal ordered hybrid limit, not by naming the original source measure. -/
def orderedDistributionMeasure : Measure (Joint) :=
  RealRMK.rieszMeasure (orderedLimitPositiveLinearMap data wellFormed selection schedule
    presentations childSelection hd hepsilon vectorProfiles radialProfiles
    vectorNonnegative radialNonnegative vectorCompact radialCompact vectorMass radialMass)

/-- The independently defined limit functional realizes exactly the original
normalized nonfull joint measure, including ALL fixed coordinates. -/
theorem orderedDistributionMeasure_eq_original :
    orderedDistributionMeasure data wellFormed selection schedule presentations childSelection
      hd hepsilon vectorProfiles radialProfiles vectorNonnegative radialNonnegative
      vectorCompact radialCompact vectorMass radialMass = μ := by
  letI := normalizedFinite (d := d) data wellFormed schedule presentations (epsilon := epsilon)
  letI := normalizedRegular (d := d) data wellFormed schedule presentations (epsilon := epsilon)
  have functionals :
      orderedLimitPositiveLinearMap data wellFormed selection schedule presentations childSelection
        hd hepsilon vectorProfiles radialProfiles vectorNonnegative radialNonnegative
        vectorCompact radialCompact vectorMass radialMass =
      CompactlySupportedContinuousMap.integralPositiveLinearMap (μ) := by
    apply PositiveLinearMap.ext
    intro Q
    exact orderedProfileLimit_eq_integral data wellFormed selection schedule presentations
      childSelection hd hepsilon vectorProfiles radialProfiles vectorNonnegative radialNonnegative
      vectorCompact radialCompact vectorMass radialMass Q
  unfold orderedDistributionMeasure
  rw [functionals]
  exact RealRMK.rieszMeasure_integralPositiveLinearMap

/-- Local finiteness of the constructed actual realization is proved, not
imposed on an as-yet-unconstructed native child measure. -/
theorem locallyFinite_orderedDistributionMeasure :
    IsLocallyFiniteMeasure
      (orderedDistributionMeasure data wellFormed selection schedule presentations childSelection
        hd hepsilon vectorProfiles radialProfiles vectorNonnegative radialNonnegative
        vectorCompact radialCompact vectorMass radialMass) := by
  letI := normalizedFinite (d := d) data wellFormed schedule presentations (epsilon := epsilon)
  rw [orderedDistributionMeasure_eq_original]
  infer_instance

/-- Regularity in the unchanged finite-dimensional nonfull joint topology. -/
theorem regular_orderedDistributionMeasure :
    (orderedDistributionMeasure data wellFormed selection schedule presentations childSelection
      hd hepsilon vectorProfiles radialProfiles vectorNonnegative radialNonnegative
      vectorCompact radialCompact vectorMass radialMass).Regular := by
  rw [orderedDistributionMeasure_eq_original]
  exact normalizedRegular (d := d) data wellFormed schedule presentations (epsilon := epsilon)

/-- The constructed positive measure actually realizes every literal
ordered compact-test limit; it is not just a candidate characterization. -/
theorem tendsto_orderedProfilePairing_realization (Q : C_c(Joint, ℝ)) :
    Tendsto (orderedProfilePairing data wellFormed selection presentations childSelection
      epsilon vectorProfiles radialProfiles Q) atTop
      (𝓝 (∫ input, Q input ∂orderedDistributionMeasure data wellFormed selection schedule
        presentations childSelection hd hepsilon vectorProfiles radialProfiles
        vectorNonnegative radialNonnegative vectorCompact radialCompact vectorMass radialMass)) := by
  rw [orderedDistributionMeasure_eq_original]
  exact tendsto_orderedProfilePairing data wellFormed selection schedule presentations
    childSelection hd hepsilon vectorProfiles radialProfiles vectorNonnegative radialNonnegative
    vectorCompact radialCompact vectorMass radialMass Q

/-- Uniqueness is for the actual joint positive realization. The actual
existence and its original-source identification were proved above. -/
theorem orderedDistributionMeasure_unique
    (candidate : Measure (Joint)) [IsLocallyFiniteMeasure candidate]
    (limits : ∀ Q : C_c(Joint, ℝ),
      Tendsto (orderedProfilePairing data wellFormed selection presentations childSelection
        epsilon vectorProfiles radialProfiles Q) atTop (𝓝 (∫ input, Q input ∂candidate))) :
    candidate = orderedDistributionMeasure data wellFormed selection schedule presentations
      childSelection hd hepsilon vectorProfiles radialProfiles vectorNonnegative radialNonnegative
      vectorCompact radialCompact vectorMass radialMass := by
  letI : candidate.Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure candidate
  letI := normalizedRegular (d := d) data wellFormed schedule presentations (epsilon := epsilon)
  rw [orderedDistributionMeasure_eq_original]
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro Q
  exact tendsto_nhds_unique (limits Q)
    (tendsto_orderedProfilePairing data wellFormed selection schedule presentations
      childSelection hd hepsilon vectorProfiles radialProfiles vectorNonnegative radialNonnegative
      vectorCompact radialCompact vectorMass radialMass Q)

/-- SAME nonnegative joint test, without a compactness, L1, conditional-fiber
or rough-profile convergence assumption. This is a measure identity consumer. -/
theorem lintegral_orderedDistributionMeasure (Q : Joint → ℝ≥0∞) :
    (∫⁻ input, Q input ∂orderedDistributionMeasure data wellFormed selection schedule
      presentations childSelection hd hepsilon vectorProfiles radialProfiles
      vectorNonnegative radialNonnegative vectorCompact radialCompact vectorMass radialMass) =
      ∫⁻ input, Q input ∂μ := by
  rw [orderedDistributionMeasure_eq_original]

/-- The actual event-restricted positive-test consumer. It can be applied to
Q_M and its paper event without requiring their common-profile convergence. -/
theorem lintegral_orderedDistributionMeasure_indicator
    (Q : Joint → ℝ≥0∞) (event : Set (Joint)) (hevent : MeasurableSet event) :
    (∫⁻ input, event.indicator Q input
      ∂orderedDistributionMeasure data wellFormed selection schedule presentations childSelection
        hd hepsilon vectorProfiles radialProfiles vectorNonnegative radialNonnegative
        vectorCompact radialCompact vectorMass radialMass) =
      ∫⁻ input in event, Q input ∂μ := by
  rw [orderedDistributionMeasure_eq_original, lintegral_indicator hevent]

end

end Boltzmann.Molecule.ActualOrderedDistributionRealization
