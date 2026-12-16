module

public import Boltzmann.Molecule.ActualNestedParameterizedNormalization
public import Boltzmann.Molecule.ActualParameterizedKernelProfileLimit

/-!
# Independently normalized actual output profiles and original source limits

Proposition 8.14 / Remark 8.15, printed pp.72--74. FF, FX, and the first
fixed output each carry their own original epsilon prefactor. Their actual
parameterized profile product is integrated in the existing dependent
FF/FX/X order, with ALL original fixed phases, every signed clock, and the
SAME compact continuous original test. The actual common-profile theorem
supplies the original L1 and limits; no caller integrability or source
identity is added.

The exact two-cut prefactor law turns this concrete three-factor integrand
into the original prefactor times the already proved unnormalized one.
Finite constants leave the integration order unchanged. The two targets
are the original normalized scheduled regular and nonfull joint measures,
not separately postulated child weak limits or everywhere fixed-fiber laws.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNormalizedParameterizedProfileLimit

open Classical MeasureTheory Filter
open ActualNestedNativeRootTransport ActualFullKernelJointPairing
open ActualMaskedBranchRemainder MaskedVectorRemainder
open ActualNestedConsumedMask ActualUnionSourceNestedFactors
open OriginalUnionMaskedProfileSourceLimit OriginalUnionStarSource
open NonfullFixedCoordinateTransfer
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputCarriers
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutOutputVolume
open MoleculeData.GeneralCutAnchoredIntegral MoleculeData.GeneralCutOrderedCoordinates
open GeneralCutFreeFixedParameters
open scoped Topology ENNReal

noncomputable section

variable {d : ℕ}
variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "M" => data.incidence
local notation "FreeData" => generalCutOutputData data wellFormed selection true
local notation "FreeWF" => generalCutOutputData_wellFormed data wellFormed selection true
local notation "Free" => MoleculeData.incidence FreeData

private theorem ordered_const_mul (childSelection : Finset (Free).Atom) (d : ℕ)
    (coefficient : ℝ) (F : OriginalInput data wellFormed selection childSelection d → ℝ) :
    orderedIntegral data wellFormed selection childSelection d (fun input => coefficient * F input) =
      coefficient * orderedIntegral data wellFormed selection childSelection d F := by
  unfold orderedIntegral
  simp_rw [integral_const_mul]

private theorem absolute_const_mul (childSelection : Finset (Free).Atom) (d : ℕ)
    (coefficient : ℝ) (F : OriginalInput data wellFormed selection childSelection d → ℝ) :
    orderedAbsoluteIntegral data wellFormed selection childSelection d
        (fun input => coefficient * F input) =
      ‖coefficient‖ₑ * orderedAbsoluteIntegral data wellFormed selection childSelection d F := by
  unfold orderedAbsoluteIntegral
  simp_rw [enorm_mul, lintegral_const_mul' ‖coefficient‖ₑ _ enorm_ne_top]

/-- Each literal output has its own printed normalization. The resulting
actual ordered pairing is absolutely finite at positive scales and tends
to both ORIGINAL normalized source presentations with the SAME test. -/
theorem finite_and_tendsto_actualNormalizedParameterizedProfile_regularSource
    (schedule : (M).Definition73AtomLinearization)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (childSelection : Finset (Free).Atom)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (hQ : Continuous Q) (hcompact : HasCompactSupport Q)
    (vectorProfiles : (M).Atom → Bool → PhasePoint d → ℝ)
    (radialProfiles : (M).Atom → ℝ → ℝ)
    (vectorNonnegative : ∀ atom branch point, 0 ≤ vectorProfiles atom branch point)
    (radialNonnegative : ∀ atom radius, 0 ≤ radialProfiles atom radius)
    (vectorCompact : ∀ atom branch, HasCompactSupport (vectorProfiles atom branch))
    (radialCompact : ∀ atom, HasCompactSupport (radialProfiles atom))
    (vectorMass : ∀ atom branch, ∫ point : PhasePoint d, vectorProfiles atom branch point = 1)
    (radialMass : ∀ atom, ∫ radius : ℝ, radialProfiles atom radius = 1) :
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
    let scaledVectors := fun (scale : ℝ) atom branch point => ENNReal.ofReal
      (scale ^ Module.finrank ℝ (PhasePoint d) * vectorProfiles atom branch (scale • point))
    let scaledRadial := fun (scale : ℝ) atom radius => ENNReal.ofReal
      (scale * radialProfiles atom (scale * radius))
    let inheritedVectors := fun (scale : ℝ) atom branch point =>
      maskedVectorCoordinateProfile parentMask (scaledVectors scale) (freeName atom) branch point
    let childProfiles := fun scale => maskedResidualProfiles childMask (inheritedVectors scale)
      (fun atom => scaledRadial scale (freeName atom))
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
    let freeFactor := fun (scale : ℝ) (input : H) =>
      definition73AllEdgeProfileFluxProduct
        (generalCutOutputBranchPresentationFamily FreeData FreeWF childSelection true childWhole)
        epsilon (fun atom => childProfiles scale
          (generalCutOutputAtomEquiv FreeData FreeWF childSelection true atom).val)
        (generalCutOutputParameterizedState FreeData FreeWF childSelection d true
          (childAnchors input) (childInput input).1)
    let middleFactor := fun (scale : ℝ) (input : H) =>
      definition73AllEdgeProfileFluxProduct
        (generalCutOutputBranchPresentationFamily FreeData FreeWF childSelection false childWhole)
        epsilon (fun atom => childProfiles scale
          (generalCutOutputAtomEquiv FreeData FreeWF childSelection false atom).val)
        (generalCutOutputParameterizedState FreeData FreeWF childSelection d false
          (childAnchors input) (childInput input).2)
    let fixedFactor := fun (scale : ℝ) (input : H) =>
      definition73AllEdgeProfileFluxProduct
        (generalCutOutputBranchPresentationFamily data wellFormed selection false whole)
        epsilon (fun atom => maskedResidualProfiles parentMask
          (scaledVectors scale) (scaledRadial scale)
          (generalCutOutputAtomEquiv data wellFormed selection false atom).val)
        (generalCutOutputParameterizedState data wellFormed selection d false
          (parentAnchors input) (parentInput input).2)
    let outputProduct := fun (scale : ℝ) (input : H) =>
      ((ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData FreeData FreeWF childSelection true).incidence epsilon) *
            freeFactor scale input) *
        (ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData FreeData FreeWF childSelection false).incidence epsilon) *
            middleFactor scale input)) *
        (ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData data wellFormed selection false).incidence epsilon) *
            fixedFactor scale input)
    let integrand := fun (scale : ℝ) (input : H) =>
      (outputProduct scale input).toReal * Q (state input)
    (∀ scale : ℝ, 0 < scale →
      orderedAbsoluteIntegral data wellFormed selection childSelection d (integrand scale) < ∞) ∧
    Tendsto (fun scale : ℝ =>
      orderedIntegral data wellFormed selection childSelection d (integrand scale))
      atTop (𝓝 (∫ originalState, Q originalState
        ∂ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) •
          schedule.definition73ScheduledRegularJointMeasure presentations epsilon)) ∧
    Tendsto (fun scale : ℝ =>
      orderedIntegral data wellFormed selection childSelection d (integrand scale))
      atTop (𝓝 (∫ input : Definition73RealAssociatedVariables d M ×
          Definition73FixedPhaseConfiguration d M,
        Q ((nonfullFixedCoordinateMeasurableEquiv (d := d) («M» := data.incidence)).symm input)
          ∂ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) •
            nonfullFixedRegularJointMeasure schedule presentations epsilon)) := by
  intro freeName originalChildSelection H state whole free parentMask childMask childWhole
    scaledVectors scaledRadial inheritedVectors childProfiles sourceInput parentInput
    childInput parentAnchors childAnchors freeFactor middleFactor fixedFactor outputProduct integrand
  let coefficient := definition73AssociatedEpsilonFactor d M epsilon
  have nonnegative : 0 ≤ coefficient := (zpow_pos hepsilon _).le
  let baseProduct := fun (scale : ℝ) (input : H) =>
    (freeFactor scale input * middleFactor scale input) * fixedFactor scale input
  let baseIntegrand := fun (scale : ℝ) (input : H) =>
    (baseProduct scale input).toReal * Q (state input)
  have base :
      (∀ scale : ℝ, 0 < scale →
        orderedAbsoluteIntegral data wellFormed selection childSelection d (baseIntegrand scale) < ∞) ∧
      (∀ scale : ℝ, 0 < scale →
        orderedIntegral data wellFormed selection childSelection d (baseIntegrand scale) =
          ∫ input : NativeInput data wellFormed selection childSelection d,
            baseIntegrand scale (sourceReader data wellFormed selection childSelection d input)) ∧
      Tendsto (fun scale : ℝ =>
        orderedIntegral data wellFormed selection childSelection d (baseIntegrand scale))
        atTop (𝓝 (∫ originalState, Q originalState
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon)) ∧
      Tendsto (fun scale : ℝ =>
        orderedIntegral data wellFormed selection childSelection d (baseIntegrand scale))
        atTop (𝓝 (∫ input : Definition73RealAssociatedVariables d M ×
            Definition73FixedPhaseConfiguration d M,
          Q ((nonfullFixedCoordinateMeasurableEquiv (d := d) («M» := data.incidence)).symm input)
            ∂nonfullFixedRegularJointMeasure schedule presentations epsilon)) := by
    exact ActualParameterizedKernelProfileLimit.finite_and_tendsto_actualParameterizedKernelProfile_regularSource
      data wellFormed selection schedule presentations childSelection hd hepsilon Q hQ hcompact
      vectorProfiles radialProfiles vectorNonnegative radialNonnegative
      vectorCompact radialCompact vectorMass radialMass
  have integrand_eq (scale : ℝ) :
      integrand scale = fun input => coefficient * baseIntegrand scale input := by
    funext input
    have factors : outputProduct scale input =
        ENNReal.ofReal coefficient * baseProduct scale input :=
      ActualNestedParameterizedNormalization.normalized_three_product
        data wellFormed selection childSelection d hepsilon
        (freeFactor scale input) (middleFactor scale input) (fixedFactor scale input)
    change (outputProduct scale input).toReal * Q (state input) =
      coefficient * ((baseProduct scale input).toReal * Q (state input))
    rw [factors, ENNReal.toReal_mul, ENNReal.toReal_ofReal nonnegative]
    exact mul_assoc _ _ _
  have agreement :
      (fun scale : ℝ => orderedIntegral data wellFormed selection childSelection d (integrand scale)) =
      (fun scale : ℝ => coefficient *
        orderedIntegral data wellFormed selection childSelection d (baseIntegrand scale)) := by
    funext scale
    rw [integrand_eq]
    exact ordered_const_mul data wellFormed selection childSelection d coefficient (baseIntegrand scale)
  refine ⟨?_, ?_, ?_⟩
  · intro scale positive
    rw [integrand_eq]
    exact (absolute_const_mul data wellFormed selection childSelection d
      coefficient (baseIntegrand scale)).trans_lt
        (ENNReal.mul_lt_top enorm_ne_top.lt_top (base.1 scale positive))
  · rw [agreement]
    simpa only [integral_smul_measure, smul_eq_mul, coefficient,
      ENNReal.toReal_ofReal (show 0 ≤ definition73AssociatedEpsilonFactor d M epsilon
        from nonnegative)] using
      (base.2.2.1.const_mul coefficient)
  · rw [agreement]
    simpa only [integral_smul_measure, smul_eq_mul, coefficient,
      ENNReal.toReal_ofReal (show 0 ≤ definition73AssociatedEpsilonFactor d M epsilon
        from nonnegative)] using
      (base.2.2.2.const_mul coefficient)

end

end Boltzmann.Molecule.ActualNormalizedParameterizedProfileLimit
