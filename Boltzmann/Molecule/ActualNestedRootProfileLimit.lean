module

public import Boltzmann.Molecule.ActualNestedNativeRootTransport
public import Boltzmann.Molecule.OriginalNestedProfileSourceLimit

/-!
# Actual nested root-coordinate local profiles converge to the original source


Proposition 8.14 / Remark 8.15, printed pp.72--74. The literal inherited
three-output profile integrand is the same one in the existing original
source theorem. Its proved positive-scale joint L1 is transported through
the genuine ordered native-root source reader, retaining ALL original
fixed phases and signed clocks. Equality of the positive-scale integrals
then transports BOTH original regular/nonfull joint limits. Neither L1
nor source identification is a caller premise; local profiles and compact
continuous original Q have precisely the already proved scope.

This gives an actual signed/L1 consumer of the whole-root vector law,
not the remaining independent full FX bond-space kernel or the physical
operator endpoint. No independent weak child limits are exchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNestedRootProfileLimit

open Classical MeasureTheory Filter
open ActualNestedNativeRootTransport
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

/-- The literal three actual output profiles have joint L1 in the proved
ordered native-root source, and their SAME signed original test converges
to the original regular joint pairing and its exact nonfull presentation. -/
theorem integrable_and_tendsto_actualNestedRootProfile_regularSource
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
    let K := NativeInput data wellFormed selection childSelection d
    let reader := sourceReader data wellFormed selection childSelection d
    (∀ scale : ℝ, 0 < scale →
      Integrable (fun input : K => integrand scale (reader input)) volume) ∧
    Tendsto (fun scale : ℝ => ∫ input : K, integrand scale (reader input))
      atTop (𝓝 (∫ originalState, Q originalState
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon)) ∧
    Tendsto (fun scale : ℝ => ∫ input : K, integrand scale (reader input))
      atTop (𝓝 (∫ input : Definition73RealAssociatedVariables d M ×
          Definition73FixedPhaseConfiguration d M,
        Q ((nonfullFixedCoordinateMeasurableEquiv (d := d) («M» := data.incidence)).symm input)
          ∂nonfullFixedRegularJointMeasure schedule presentations epsilon)) := by
  intro freeName originalChildSelection H state whole free parentMask childMask childWhole
    scaledVectors scaledRadial inheritedVectors childProfiles firstState freeState childState
    outputProduct integrand K reader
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
  have nativeL1 (scale : ℝ) (positive : 0 < scale) :
      Integrable (fun input : K => integrand scale (reader input)) volume := by
    exact integrable_sourceReader_comp data wellFormed selection childSelection d
      (Q := integrand scale) (original.1 scale positive)
  have agreement :
      (fun scale : ℝ => ∫ input : K, integrand scale (reader input)) =ᶠ[atTop]
      (fun scale : ℝ => ∫ input : H, integrand scale input ∂mu) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with scale positive
    exact integral_sourceReader data wellFormed selection childSelection d
      (Q := integrand scale) (original.1 scale positive)
  exact ⟨nativeL1, (tendsto_congr' agreement).mpr original.2.1,
    (tendsto_congr' agreement).mpr original.2.2⟩

end

end Boltzmann.Molecule.ActualNestedRootProfileLimit
