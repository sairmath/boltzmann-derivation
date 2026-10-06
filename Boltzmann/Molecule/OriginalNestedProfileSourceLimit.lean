module

public import Boltzmann.Molecule.OriginalUnionMaskedProfileSourceLimit
public import Boltzmann.Molecule.ActualUnionSourceNestedFactors

/-!
# Actual three-output profiles on their original union source


Proposition 8.14 and Remark 8.15, printed pp.72--74. The actual first free
output is cut again. Its second free, second fixed and the unchanged first
fixed output contribute their literal inherited profile-flux products.
The source is the genuine original union-chain block measure, with ALL
original fixed phases and signed clocks, and the SAME real compact Q.

The existing own-block AE factor theorem is used with the constant
ENNReal test one. Thus its exact factor equality can be converted toReal
and multiplied by the arbitrary signed original Q without imposing a sign
on Q. Its single own-source AE set is lifted to all-fixed/clock volume;
no ambient AE statement is restricted to this source. The actual nested
mask union theorem identifies the combined mask with the two ORIGINAL
selection masks. Neither alignment nor factorization is a caller premise.

The already proved literal union-masked profile source theorem supplies
positive-scale joint L1 and both actual regular/nonfull joint limits.
Only local nonnegative compact unit-mass profiles and the existing compact
continuous original Q are used. Every radial factor, original fixed label,
empty component and signed clock remains. This is a three-output pairing
on the SAME original union source, not a disintegration into a whole nested
cut-source measure or a conditional fixed-bottom law. Physical indicator
tests, general mixed-fixed composition and unrestricted Delta are separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalNestedProfileSourceLimit

open Classical MeasureTheory Filter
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

/-- The literal three actual output factors have positive-scale joint L1
and converge against the SAME original compact signed Q to the original
regular joint pairing and its exact nonfull coordinate presentation. -/
theorem integrable_and_tendsto_originalNestedProfile_regularSource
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
    let mu : Measure H := ((blockMeasure wellFormed.linePathWellFormed
      selection originalChildSelection wellFormed.parentAcyclic d).prod
        (volume : Measure (Definition73FixedPhaseConfiguration d M))).prod
          (volume : Measure (Definition73RealAtomTimes M))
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
    (∀ scale : ℝ, 0 < scale → Integrable (integrand scale) mu) ∧
    Tendsto (fun scale : ℝ => ∫ input : H, integrand scale input ∂mu)
      atTop (𝓝 (∫ originalState, Q originalState
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon)) ∧
    Tendsto (fun scale : ℝ => ∫ input : H, integrand scale input ∂mu)
      atTop (𝓝 (∫ input : Definition73RealAssociatedVariables d M ×
          Definition73FixedPhaseConfiguration d M,
        Q ((nonfullFixedCoordinateMeasurableEquiv (d := d) («M» := data.incidence)).symm input)
          ∂nonfullFixedRegularJointMeasure schedule presentations epsilon)) := by
  intro freeName originalChildSelection H mu state whole free parentMask childMask childWhole
    scaledVectors scaledRadial inheritedVectors childProfiles firstState freeState childState
    outputProduct integrand
  let unionIntegrand := fun (scale : ℝ) (input : H) =>
    (definition73AllEdgeProfileFluxProduct presentations epsilon
      (maskedResidualProfiles (parentMask ∪ actualConsumedMask
        wellFormed.linePathWellFormed presentations originalChildSelection)
        (scaledVectors scale) (scaledRadial scale)) (state input)).toReal * Q (state input)
  have maskEquality : parentMask ∪ childMask.image
      (fun coordinate => (freeName coordinate.1, coordinate.2)) =
      parentMask ∪ actualConsumedMask
        wellFormed.linePathWellFormed presentations originalChildSelection :=
    actual_nested_consumedMask_union data wellFormed selection presentations childSelection
  have blockFactors := ae_originalUnionSource_nested_output_factors
    data wellFormed selection d presentations childSelection
  dsimp only at blockFactors
  have jointFactors :=
    (Measure.quasiMeasurePreserving_fst
      (μ := (blockMeasure wellFormed.linePathWellFormed selection originalChildSelection
        wellFormed.parentAcyclic d).prod
          (volume : Measure (Definition73FixedPhaseConfiguration d M)))
      (ν := (volume : Measure (Definition73RealAtomTimes M)))).ae
        ((Measure.quasiMeasurePreserving_fst
          (μ := blockMeasure wellFormed.linePathWellFormed selection originalChildSelection
            wellFormed.parentAcyclic d)
          (ν := (volume : Measure (Definition73FixedPhaseConfiguration d M)))).ae blockFactors)
  have agreement (scale : ℝ) : integrand scale =ᵐ[mu] unionIntegrand scale := by
    filter_upwards [jointFactors] with input factor
    have factorEquality := factor input.1.2 epsilon input.2
      (scaledVectors scale) (scaledRadial scale)
      (fun _ : Definition73AllEdgeRealAssociatedVariables d M => (1 : ℝ≥0∞))
    simp only [maskedRemainderDensity, one_mul] at factorEquality
    change outputProduct scale input =
      definition73AllEdgeProfileFluxProduct presentations epsilon
        (maskedResidualProfiles
          (parentMask ∪ childMask.image (fun coordinate => (freeName coordinate.1, coordinate.2)))
          (scaledVectors scale) (scaledRadial scale)) (state input) at factorEquality
    rw [maskEquality] at factorEquality
    exact congrArg (fun value : ℝ => value * Q (state input))
      (congrArg ENNReal.toReal factorEquality)
  obtain ⟨unionIntegrable, regularLimit, nonfullLimit⟩ :=
    integrable_and_tendsto_originalUnionMaskedProfile_regularSource
      schedule wellFormed.linePathWellFormed wellFormed.parentAcyclic presentations
      selection originalChildSelection hd hepsilon Q hQ hcompact
      vectorProfiles radialProfiles vectorNonnegative radialNonnegative
      vectorCompact radialCompact vectorMass radialMass
  have eventuallyEqual :
      (fun scale : ℝ => ∫ input : H, integrand scale input ∂mu) =ᶠ[atTop]
      (fun scale : ℝ => ∫ input : H, unionIntegrand scale input ∂mu) :=
    Filter.Eventually.of_forall fun scale => integral_congr_ae (agreement scale)
  refine ⟨?_, (tendsto_congr' eventuallyEqual).mpr regularLimit,
    (tendsto_congr' eventuallyEqual).mpr nonfullLimit⟩
  intro scale positive
  exact (unionIntegrable scale positive).congr (agreement scale).symm

end

end Boltzmann.Molecule.OriginalNestedProfileSourceLimit
