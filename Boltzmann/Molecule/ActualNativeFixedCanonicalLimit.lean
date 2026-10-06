module

public import Boltzmann.Molecule.ActualFixedConsumedClockPairing
public import Boltzmann.Molecule.ActualMaskedCanonicalOrderedLimit

/-!
# The same canonical joint limit with the actual fixed-child partial law

Only the fixed inner integral is changed: its independently defined native
STAR law is the product of untouched volume and the literal consumed-row
residual Diracs, in the child's actual coordinates. The original fixed
parameters are still outer-integrated, the free vector/clock source is
unchanged, and both actual epsilon factors multiply the same real pairing.

The common scale and concrete normalized bumps are exactly those of the
existing original joint limit. Pointwise real integral transport suffices;
no new L1, source identity, separate child limit, or inner limit exchange is
assumed. The free child's remaining native partial-law identification and
the complete P8.14/P8.18 applications are not claimed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNativeFixedCanonicalLimit

open Classical MeasureTheory Filter
open NonfullFixedCoordinateTransfer ActualMaskedCanonicalOrderedLimit
open ActualMaskedBranchRemainder MaskedVectorRemainder
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open ActualCutStarVectorSplit ActualStarVectorMeasureGluing
open ActualFixedConsumedClockPairing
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

/-- The actual fixed STAR/full-signed-clock partial law consumes the SAME
real compact joint test and canonical common scale as the existing original
normalized limit. Its dependent fixed tuple is the genuine outer free input. -/
theorem tendsto_nativeFixed_canonical_normalized_nonfull_joint_compact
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
    let freeInput := fun outer : VectorPhaseBlocksOnSide data wf selection d true ×
        Definition73RealAtomTimes Free =>
      (vectorStarReader data wf selection d true outer.1, outer.2)
    Tendsto (fun scale : ℝ =>
      definition73AssociatedEpsilonFactor d Free epsilon *
        definition73AssociatedEpsilonFactor d Fixed epsilon *
        ∫ originalFixed : Definition73FixedPhaseConfiguration d M,
          ∫ outer : VectorPhaseBlocksOnSide data wf selection d true ×
              Definition73RealAtomTimes Free,
            (definition73AllEdgeProfileFluxProduct free epsilon (freeProfiles scale)
              (generalCutOutputParameterizedState data wf selection d true
                (parameters originalFixed (freeInput outer)) (freeInput outer))).toReal *
            ∫ input : Definition73RealAssociatedVariables d Fixed,
              Q (chart.symm (freeInput outer, input), originalFixed) *
                (definition73AllEdgeProfileFluxProduct fixed epsilon (fixedProfiles scale)
                  (generalCutOutputParameterizedState data wf selection d false
                    (parameters originalFixed (freeInput outer)) input)).toReal
              ∂(fixedNativeStarMeasure data wf selection presentations d
                (generalCutOutputFixedParameters data wf selection d false
                  (parameters originalFixed (freeInput outer)))).prod
                (volume : Measure (Definition73RealAtomTimes Fixed))
            ∂(freeVectorBlockMeasure data wf selection d).prod
              (volume : Measure (Definition73RealAtomTimes Free)))
      atTop (𝓝 (definition73AssociatedEpsilonFactor d M epsilon *
        ∫ input, Q input ∂nonfullFixedRegularJointMeasure schedule presentations epsilon)) := by
  intro vectorProfile radialProfile profiles original free fixed freeProfiles fixedProfiles
    parameters chart freeInput
  have originalLimit :=
    tendsto_actualMasked_generalCut_canonical_normalized_nonfull_joint_compact
      data wf selection schedule presentations hd hepsilon Q continuousQ compactQ
  refine originalLimit.congr' (Filter.Eventually.of_forall ?_)
  intro scale
  apply congrArg (fun value : ℝ =>
    definition73AssociatedEpsilonFactor d Free epsilon *
      definition73AssociatedEpsilonFactor d Fixed epsilon * value)
  apply integral_congr_ae (μ :=
    (volume : Measure (Definition73FixedPhaseConfiguration d M)))
  refine Filter.Eventually.of_forall fun originalFixed => ?_
  apply integral_congr_ae (μ := (freeVectorBlockMeasure data wf selection d).prod
    (volume : Measure (Definition73RealAtomTimes Free)))
  refine Filter.Eventually.of_forall fun outer => ?_
  apply congrArg (fun value : ℝ =>
    (definition73AllEdgeProfileFluxProduct free epsilon (freeProfiles scale)
      (generalCutOutputParameterizedState data wf selection d true
        (parameters originalFixed (freeInput outer)) (freeInput outer))).toReal * value)
  exact integral_fixedVectorClock_eq_native data wf selection presentations d
    originalFixed outer.1 outer.2
    (fun input : Definition73RealAssociatedVariables d Fixed =>
      Q (chart.symm (freeInput outer, input), originalFixed) *
        (definition73AllEdgeProfileFluxProduct fixed epsilon (fixedProfiles scale)
          (generalCutOutputParameterizedState data wf selection d false
            (parameters originalFixed (freeInput outer)) input)).toReal)

end
end Boltzmann.Molecule.ActualNativeFixedCanonicalLimit
