module

public import Boltzmann.Molecule.ActualFullKernelJointPairing
public import Boltzmann.Molecule.OriginalNestedProfileSourceLimit

/-!
# Original local profiles paired with the independent full nested kernels

Proposition 8.14 / Remark 8.15, printed pp.72--74. The SAME literal
three-output inherited profile-flux product is paired in the ordered
FF outer / dependent FX middle / original first-fixed inner laws, with ALL
original fixed phases and signed clocks retained. Its positive-scale
absolute pairing is finite, and its signed pairing converges to BOTH
original regular and exact nonfull joint source presentations.

The required original joint L1 is proved by the existing actual local-profile
producer; it is not a caller hypothesis. Independent child limits are not
exchanged. This is a common-profile distributional pairing, not arbitrary
physical Q_M domination or the full legal-operation sequence.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFullKernelProfileLimit

open Classical MeasureTheory Filter
open ActualNestedNativeRootTransport ActualFullKernelJointPairing
open ActualMaskedBranchRemainder MaskedVectorRemainder
open ActualNestedConsumedMask ActualUnionSourceNestedFactors
open OriginalUnionMaskedProfileSourceLimit OriginalUnionStarSource
open NonfullFixedCoordinateTransfer
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputCarriers
open MoleculeData.GeneralCutOutputFactors
open scoped Topology ENNReal

noncomputable section

variable {d : ℕ}
variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "M" => data.incidence
local notation "FreeData" => generalCutOutputData data wellFormed selection true
local notation "FreeWF" => generalCutOutputData_wellFormed data wellFormed selection true
local notation "Free" => MoleculeData.incidence FreeData

/-- The literal three actual output profiles have finite ordered absolute
pairing in the independent full kernels. Their SAME signed pairing equals
the native joint integral and has both original regular/nonfull limits. -/
theorem finite_and_tendsto_actualFullKernelProfile_regularSource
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
    let firstState := fun input : H => generalCutOriginalState
      wellFormed.linePathWellFormed wellFormed.parentAcyclic selection (state input)
    let freeState := fun input : H =>
      generalCutOutputState data wellFormed selection true (firstState input)
    let childState := fun input : H => generalCutOriginalState
      (FreeWF).linePathWellFormed (FreeWF).parentAcyclic childSelection (freeState input)
    let outputProduct := fun (scale : ℝ) (input : H) =>
      (definition73AllEdgeProfileFluxProduct
          (generalCutOutputBranchPresentationFamily FreeData FreeWF childSelection true childWhole)
          epsilon (fun atom => childProfiles scale
            (generalCutOutputAtomEquiv FreeData FreeWF childSelection true atom).val)
          (generalCutOutputState FreeData FreeWF childSelection true (childState input)) *
        definition73AllEdgeProfileFluxProduct
          (generalCutOutputBranchPresentationFamily FreeData FreeWF childSelection false childWhole)
          epsilon (fun atom => childProfiles scale
            (generalCutOutputAtomEquiv FreeData FreeWF childSelection false atom).val)
          (generalCutOutputState FreeData FreeWF childSelection false (childState input))) *
        definition73AllEdgeProfileFluxProduct
          (generalCutOutputBranchPresentationFamily data wellFormed selection false whole)
          epsilon (fun atom => maskedResidualProfiles parentMask
            (scaledVectors scale) (scaledRadial scale)
            (generalCutOutputAtomEquiv data wellFormed selection false atom).val)
          (generalCutOutputState data wellFormed selection false (firstState input))
    let integrand := fun (scale : ℝ) (input : H) =>
      (outputProduct scale input).toReal * Q (state input)
    (∀ scale : ℝ, 0 < scale →
      orderedAbsoluteIntegral data wellFormed selection childSelection d (integrand scale) < ∞) ∧
    (∀ scale : ℝ, 0 < scale →
      orderedIntegral data wellFormed selection childSelection d (integrand scale) =
        ∫ input : NativeInput data wellFormed selection childSelection d,
          integrand scale (sourceReader data wellFormed selection childSelection d input)) ∧
    Tendsto (fun scale : ℝ =>
      orderedIntegral data wellFormed selection childSelection d (integrand scale))
      atTop (𝓝 (∫ originalState, Q originalState
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon)) ∧
    Tendsto (fun scale : ℝ =>
      orderedIntegral data wellFormed selection childSelection d (integrand scale))
      atTop (𝓝 (∫ input : Definition73RealAssociatedVariables d M ×
          Definition73FixedPhaseConfiguration d M,
        Q ((nonfullFixedCoordinateMeasurableEquiv (d := d) («M» := data.incidence)).symm input)
          ∂nonfullFixedRegularJointMeasure schedule presentations epsilon)) := by
  intro freeName originalChildSelection H state whole free parentMask childMask childWhole
    scaledVectors scaledRadial inheritedVectors childProfiles firstState freeState childState
    outputProduct integrand
  let mu : Measure H := ((blockMeasure wellFormed.linePathWellFormed
    selection originalChildSelection wellFormed.parentAcyclic d).prod
      (volume : Measure (Definition73FixedPhaseConfiguration d M))).prod
        (volume : Measure (Definition73RealAtomTimes M))
  have original :
      (∀ scale : ℝ, 0 < scale → Integrable (integrand scale) mu) ∧
      Tendsto (fun scale : ℝ => ∫ input : H, integrand scale input ∂mu)
        atTop (𝓝 (∫ originalState, Q originalState
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon)) ∧
      Tendsto (fun scale : ℝ => ∫ input : H, integrand scale input ∂mu)
        atTop (𝓝 (∫ input : Definition73RealAssociatedVariables d M ×
            Definition73FixedPhaseConfiguration d M,
          Q ((nonfullFixedCoordinateMeasurableEquiv (d := d) («M» := data.incidence)).symm input)
            ∂nonfullFixedRegularJointMeasure schedule presentations epsilon)) := by
    exact OriginalNestedProfileSourceLimit.integrable_and_tendsto_originalNestedProfile_regularSource
      data wellFormed selection schedule presentations childSelection hd hepsilon Q hQ hcompact
      vectorProfiles radialProfiles vectorNonnegative radialNonnegative
      vectorCompact radialCompact vectorMass radialMass
  have pairing (scale : ℝ) (positive : 0 < scale) :
      orderedIntegral data wellFormed selection childSelection d (integrand scale) =
        ∫ input : NativeInput data wellFormed selection childSelection d,
          integrand scale (sourceReader data wellFormed selection childSelection d input) :=
    orderedIntegral_eq_native data wellFormed selection childSelection d
      (Q := integrand scale) (original.1 scale positive)
  have finite (scale : ℝ) (positive : 0 < scale) :
      orderedAbsoluteIntegral data wellFormed selection childSelection d (integrand scale) < ∞ :=
    orderedAbsoluteIntegral_lt_top data wellFormed selection childSelection d
      (Q := integrand scale) (original.1 scale positive)
  have agreement :
      (fun scale : ℝ =>
        orderedIntegral data wellFormed selection childSelection d (integrand scale)) =ᶠ[atTop]
      (fun scale : ℝ => ∫ input : H, integrand scale input ∂mu) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with scale positive
    exact (pairing scale positive).trans
      (integral_sourceReader data wellFormed selection childSelection d
        (Q := integrand scale) (original.1 scale positive))
  exact ⟨finite, pairing, (tendsto_congr' agreement).mpr original.2.1,
    (tendsto_congr' agreement).mpr original.2.2⟩

end

end Boltzmann.Molecule.ActualFullKernelProfileLimit
