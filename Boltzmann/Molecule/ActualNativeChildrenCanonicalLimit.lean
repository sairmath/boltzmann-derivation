module

public import Boltzmann.Molecule.ActualFreeConsumedClockPairing
public import Boltzmann.Molecule.ActualNativeFixedCanonicalLimit

/-!
# Actual free and fixed child partial laws in the SAME canonical joint limit

This consumes the free child's independently recursive residual chain and
the fixed child's independently specified own-row residual Diracs, both
on their actual STAR carriers. All other vector, radial and incoming flux
factors stay in the actual child profiles. The order is free outer, fixed
inner; copied parameters depend on that SAME free input. All original
fixed parameters, signed clock domains, normalization powers and the complete
joint test remain unchanged. Only proved pointwise real integral equalities
are used to transfer the existing single common-scale limit.
This is not a classical kernel at every fixed tuple or an arbitrary legal
operation-sequence theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNativeChildrenCanonicalLimit

open Classical MeasureTheory Filter
open NonfullFixedCoordinateTransfer ActualNativeFixedCanonicalLimit
open ActualMaskedBranchRemainder MaskedVectorRemainder
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open ActualFreeConsumedClockPairing ActualFixedConsumedClockPairing
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputCarriers
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutOutputVolume
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchoredIntegral
open scoped Topology

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "M" => data.incidence
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Free" => MoleculeData.incidence
  (generalCutOutputData data wf selection true)
local notation "Fixed" => MoleculeData.incidence
  (generalCutOutputData data wf selection false)

/-- Both genuine child partial laws now enter the original normalized
joint limit, with no new source, alignment, integrability or limit premise. -/
theorem tendsto_nativeChildren_canonical_normalized_nonfull_joint_compact
    {d : ℕ} (schedule : (M).Definition73AtomLinearization)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (Q : Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q) :
    let vectorProfile := (⟨1, 2, zero_lt_one, one_lt_two⟩ :
      ContDiffBump (0 : PhasePoint d)).normed volume
    let radialProfile := (⟨1, 2, zero_lt_one, one_lt_two⟩ :
      ContDiffBump (0 : ℝ)).normed volume
    let profiles := fun scale : ℝ => maskedResidualProfiles
      (actualConsumedMask hp presentations selection)
      (fun _ _ point => ENNReal.ofReal
        (scale ^ Module.finrank ℝ (PhasePoint d) * vectorProfile (scale • point)))
      (fun _ radius => ENNReal.ofReal (scale * radialProfile (scale * radius)))
    let original := generalCutOriginalBranchPresentationFamily hp ha selection presentations
    let free := generalCutOutputBranchPresentationFamily data wf selection true original
    let fixed := generalCutOutputBranchPresentationFamily data wf selection false original
    let freeProfiles := fun scale atom =>
      profiles scale (generalCutOutputAtomEquiv data wf selection true atom).val
    let fixedProfiles := fun scale atom =>
      profiles scale (generalCutOutputAtomEquiv data wf selection false atom).val
    let parameters := generalCutAnchoredParameters data wf selection d
    let chart := generalCutOutputRealAssociatedMeasurableEquiv data wf selection d
    Tendsto (fun scale : ℝ =>
      definition73AssociatedEpsilonFactor d Free epsilon *
        definition73AssociatedEpsilonFactor d Fixed epsilon *
        ∫ originalFixed : Definition73FixedPhaseConfiguration d M,
          ∫ outer : Definition73RealAssociatedVariables d Free,
            (definition73AllEdgeProfileFluxProduct free epsilon (freeProfiles scale)
              (generalCutOutputParameterizedState data wf selection d true
                (parameters originalFixed outer) outer)).toReal *
            ∫ input : Definition73RealAssociatedVariables d Fixed,
              Q (chart.symm (outer, input), originalFixed) *
                (definition73AllEdgeProfileFluxProduct fixed epsilon (fixedProfiles scale)
                  (generalCutOutputParameterizedState data wf selection d false
                    (parameters originalFixed outer) input)).toReal
              ∂(fixedNativeStarMeasure data wf selection presentations d
                (generalCutOutputFixedParameters data wf selection d false
                  (parameters originalFixed outer))).prod
                (volume : Measure (Definition73RealAtomTimes Fixed))
            ∂(freeNativeStarMeasure data wf selection d).prod
              (volume : Measure (Definition73RealAtomTimes Free)))
      atTop (𝓝 (definition73AssociatedEpsilonFactor d M epsilon *
        ∫ input, Q input ∂nonfullFixedRegularJointMeasure schedule presentations epsilon)) := by
  intro vectorProfile radialProfile profiles original free fixed freeProfiles fixedProfiles
    parameters chart
  have originalLimit := tendsto_nativeFixed_canonical_normalized_nonfull_joint_compact
    data wf selection schedule presentations hd hepsilon Q continuousQ compactQ
  refine originalLimit.congr' (Filter.Eventually.of_forall ?_)
  intro scale
  apply congrArg (fun value : ℝ =>
    definition73AssociatedEpsilonFactor d Free epsilon *
      definition73AssociatedEpsilonFactor d Fixed epsilon * value)
  apply integral_congr_ae (μ :=
    (volume : Measure (Definition73FixedPhaseConfiguration d M)))
  refine Filter.Eventually.of_forall fun originalFixed => ?_
  exact integral_freeVectorClock_eq_native data wf selection d
    (fun outer : Definition73RealAssociatedVariables d Free =>
      (definition73AllEdgeProfileFluxProduct free epsilon (freeProfiles scale)
        (generalCutOutputParameterizedState data wf selection d true
          (parameters originalFixed outer) outer)).toReal *
      ∫ input : Definition73RealAssociatedVariables d Fixed,
        Q (chart.symm (outer, input), originalFixed) *
          (definition73AllEdgeProfileFluxProduct fixed epsilon (fixedProfiles scale)
            (generalCutOutputParameterizedState data wf selection d false
              (parameters originalFixed outer) input)).toReal
        ∂(fixedNativeStarMeasure data wf selection presentations d
          (generalCutOutputFixedParameters data wf selection d false
            (parameters originalFixed outer))).prod
          (volume : Measure (Definition73RealAtomTimes Fixed)))

end
end Boltzmann.Molecule.ActualNativeChildrenCanonicalLimit
