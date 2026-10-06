module

public import Boltzmann.Molecule.Definition73NonfullJointProfileLimit
public import Boltzmann.Molecule.Definition814AllCGeneralCutProfileIntegral
public import Boltzmann.Molecule.Definition73CanonicalResidualProfile
public import Boltzmann.Molecule.Definition812GeneralCutOutputNormalization

/-!
# All-C general-cut limits paired with every original fixed parameter

Formalization of Definition 7.3(4), Proposition 8.14 and Remark
8.15, locked arXiv:2408.07818v3. The selected set is arbitrary and no
fullness or fixed-end orientation condition is imposed. The approximation
is paired with one continuous compact test of the ORIGINAL associated
variables AND all supplied original fixed coordinates.

Joint ordinary-volume L1 yields slice L1 only almost everywhere in the
ordinary fixed-parameter testing volume. Signed Fubini and the existing
actual free-outer/fixed-inner formula then identify the whole expression
at each positive scale. The two outputs share the SAME reconstructed
free input in their copied boundary; the joint Q is never factorized.

The limit is the existing nonfull regular JOINT source measure. This does
not assert that its fixed marginal has a volume density, transfer an AE
statement to that singular marginal, or construct pointwise mixed-fixed
native kernels. No separate slice L1 or exchange of inner limits is assumed.
General C/O composition, physical Q, unrestricted Delta and full
Proposition 8.14/8.18 remain outside this result.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AllCGeneralCutNonfullJointLimit

open Classical MeasureTheory Filter
open NonfullFixedCoordinateTransfer NonfullJointProfileLimit
open AllCGeneralCutProfileIntegral
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOutputVolume MoleculeData.GeneralCutOutputNormalization
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchoredIntegral
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open scoped Topology

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "M" => data.incidence
local notation "Free" => MoleculeData.incidence (generalCutOutputData data wellFormed selection true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wellFormed selection false)
local notation "W" presentations => generalCutOriginalBranchPresentationFamily
  wellFormed.linePathWellFormed wellFormed.parentAcyclic selection presentations

/-- The whole actual all-C ordered cut expression, tested jointly against
ALL original fixed parameters, converges to the independently defined
nonfull regular joint measure. Slice L1 is derived only volume-AE. -/
theorem tendsto_allC_generalCut_scaledProfiles_nonfull_joint_compact {d : ℕ}
    (allC : ∀ atom : (M).Atom, (M).atomKind atom = .C)
    (schedule : (M).Definition73AtomLinearization)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Q : Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q)
    (profiles : (M).Atom → Definition73LocalPhaseTimeOutput d → ℝ)
    (nonnegative : ∀ atom point, 0 ≤ profiles atom point)
    (compactProfiles : ∀ atom, HasCompactSupport (profiles atom))
    (unitMass : ∀ atom, ∫ point, profiles atom point = 1) :
    let free := generalCutOutputBranchPresentationFamily data wellFormed selection true (W presentations)
    let fixed := generalCutOutputBranchPresentationFamily data wellFormed selection false (W presentations)
    let freeProfiles := fun scale atom => definition73ScaledLocalResidualProfiles profiles scale
      (generalCutOutputAtomEquiv data wellFormed selection true atom).val
    let fixedProfiles := fun scale atom => definition73ScaledLocalResidualProfiles profiles scale
      (generalCutOutputAtomEquiv data wellFormed selection false atom).val
    let parameters := generalCutAnchoredParameters data wellFormed selection d
    let chart := generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d
    Tendsto (fun scale : ℝ =>
      ∫ originalFixed : Definition73FixedPhaseConfiguration d M,
        ∫ outer,
          (definition73AllEdgeProfileFluxProduct free epsilon (freeProfiles scale)
            (generalCutOutputParameterizedState data wellFormed selection d true
              (parameters originalFixed outer) outer)).toReal *
            ∫ inner, Q (chart.symm (outer, inner), originalFixed) *
              (definition73AllEdgeProfileFluxProduct fixed epsilon (fixedProfiles scale)
                (generalCutOutputParameterizedState data wellFormed selection d false
                  (parameters originalFixed outer) inner)).toReal
              ∂definition73RealAssociatedLebesgueVolume d Fixed
          ∂definition73RealAssociatedLebesgueVolume d Free)
      atTop (𝓝 (∫ input, Q input
        ∂nonfullFixedRegularJointMeasure schedule presentations epsilon)) := by
  letI : SigmaFinite (volume : Measure (Definition73FixedPhaseConfiguration d M)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  dsimp only
  have original := tendsto_integral_scaledProfileFluxProduct_nonfull_joint_compact
    schedule wellFormed.linePathWellFormed presentations hd positive Q continuousQ compactQ
    profiles nonnegative compactProfiles unitMass
  apply original.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with scale positiveScale
  have jointL1 := integrable_scaledProfileFluxProduct_nonfull_joint
    schedule wellFormed.linePathWellFormed presentations positive Q continuousQ compactQ
    profiles nonnegative unitMass positiveScale
  calc
    _ = ∫ originalFixed : Definition73FixedPhaseConfiguration d M,
        ∫ input, Q (input, originalFixed) *
          (definition73AllEdgeProfileFluxProduct presentations epsilon
            (definition73ScaledLocalResidualProfiles profiles scale)
            (definition73GlueFixedPhase d M originalFixed input.1, input.2)).toReal
          ∂definition73RealAssociatedLebesgueVolume d M :=
      integral_prod_symm _ jointL1
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [jointL1.prod_left_ae] with originalFixed sliceL1
      exact (integrable_and_integral_allC_generalCut_profileFlux_ordered
        data wellFormed selection allC d originalFixed presentations epsilon
        (definition73ScaledLocalResidualProfiles profiles scale)
        (fun input => Q (input, originalFixed)) sliceL1).2

/-- Canonical unit-mass profiles and the exact TWO output epsilon factors
give the normalized joint distributional limit. Adding fixed-coordinate
testing does not change either exponent or the original normalization. -/
theorem tendsto_allC_generalCut_canonical_nonfull_joint_compact {d : ℕ}
    (allC : ∀ atom : (M).Atom, (M).atomKind atom = .C)
    (schedule : (M).Definition73AtomLinearization)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Q : Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q) :
    let free := generalCutOutputBranchPresentationFamily data wellFormed selection true (W presentations)
    let fixed := generalCutOutputBranchPresentationFamily data wellFormed selection false (W presentations)
    let profiles := fun _ : (M).Atom => definition73CanonicalLocalResidualProfile d
    let freeProfiles := fun scale atom => definition73ScaledLocalResidualProfiles profiles scale
      (generalCutOutputAtomEquiv data wellFormed selection true atom).val
    let fixedProfiles := fun scale atom => definition73ScaledLocalResidualProfiles profiles scale
      (generalCutOutputAtomEquiv data wellFormed selection false atom).val
    let parameters := generalCutAnchoredParameters data wellFormed selection d
    let chart := generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d
    Tendsto (fun scale : ℝ =>
      definition73AssociatedEpsilonFactor d Free epsilon *
        definition73AssociatedEpsilonFactor d Fixed epsilon *
        ∫ originalFixed : Definition73FixedPhaseConfiguration d M,
          ∫ outer,
            (definition73AllEdgeProfileFluxProduct free epsilon (freeProfiles scale)
              (generalCutOutputParameterizedState data wellFormed selection d true
                (parameters originalFixed outer) outer)).toReal *
              ∫ inner, Q (chart.symm (outer, inner), originalFixed) *
                (definition73AllEdgeProfileFluxProduct fixed epsilon (fixedProfiles scale)
                  (generalCutOutputParameterizedState data wellFormed selection d false
                    (parameters originalFixed outer) inner)).toReal
                ∂definition73RealAssociatedLebesgueVolume d Fixed
            ∂definition73RealAssociatedLebesgueVolume d Free)
      atTop (𝓝 (definition73AssociatedEpsilonFactor d M epsilon *
        ∫ input, Q input ∂nonfullFixedRegularJointMeasure schedule presentations epsilon)) := by
  dsimp only
  have original := tendsto_allC_generalCut_scaledProfiles_nonfull_joint_compact
    data wellFormed selection allC schedule presentations hd positive Q continuousQ compactQ
    (fun _ : (M).Atom => definition73CanonicalLocalResidualProfile d)
    (fun _ => definition73CanonicalLocalResidualProfile_nonneg d)
    (fun _ => hasCompactSupport_definition73CanonicalLocalResidualProfile d)
    (fun _ => integral_definition73CanonicalLocalResidualProfile d)
  have normalized := original.const_mul (definition73AssociatedEpsilonFactor d M epsilon)
  simpa only [generalCutOutput_associatedEpsilonFactor_mul
    data wellFormed selection d positive.ne'] using normalized

end
end Boltzmann.Molecule.AllCGeneralCutNonfullJointLimit
