module

public import Boltzmann.Molecule.Definition814AllCGeneralCutProfileIntegral
public import Boltzmann.Molecule.Definition73CanonicalResidualProfile
public import Boltzmann.Molecule.Definition73ScaledProfileIntegrable
public import Boltzmann.Molecule.Definition812GeneralCutOutputNormalization

/-!
# Original regular source as the actual general-cut compact limit

Locked arXiv:2408.07818v3, Proposition 8.14, equations (8.3)--(8.4)
and Remark 8.15. For an arbitrary selected atom subset of an all-C source,
the two outputs are the ACTUAL generalCutOutputData molecules, not a toy
carrier silently identified with them. Existing canonical local residual
profiles and their original-source convergence are reused unchanged.

The exact source-to-actual-cut ordinary integral formula is applied at each
positive scale, after deriving ORIGINAL signed test L1. Both output epsilon
factors remain in free-outer/fixed-inner order. The original Q, all clocks
and the actual outer-dependent fixed input survive. No new profile, target
L1, native-fiber identity or limit-exchange premise is introduced.

This is convergence of the WHOLE ordered regularized expression for a full
original source and compact continuous real Q. It is not an exchange of
limits with the inner integral, a native mixed-fixed-end singular operator
composition, unrestricted Delta, or all of Proposition 8.14.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AllCGeneralCutCompactLimit

open Classical MeasureTheory Set Filter
open AllCGeneralCutProfileIntegral
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOutputVolume MoleculeData.GeneralCutOutputNormalization
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchoredIntegral
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open scoped ENNReal Topology

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "M" => data.incidence
local notation "Free" => MoleculeData.incidence (generalCutOutputData data wellFormed selection true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wellFormed selection false)
local notation "W" presentations => generalCutOriginalBranchPresentationFamily
  wellFormed.linePathWellFormed wellFormed.parentAcyclic selection presentations

private theorem fullGlue {N : RawIncidence} {d : ℕ} (full : N.IsFull)
    (fixed : Definition73FixedPhaseConfiguration d N)
    (input : Definition73RealAssociatedVariables d N) :
    (definition73GlueFixedPhase d N fixed input.1, input.2) =
      definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full input := by
  have phases := congrArg
    (fun chart : Definition73StarPhaseConfiguration d N ≃ᵐ Definition73AllEdgePhaseConfiguration d N =>
      chart input.1)
    (definition73StarPhaseFixedFiber_full_coherence full d fixed)
  exact Prod.ext phases rfl

/-- The actual arbitrary-selection regularized composition converges to
the existing ORIGINAL full regular source. Original L1 is derived, and no
limit is moved through a singular output fiber. -/
theorem tendsto_allC_generalCut_scaledProfiles_of_full_compact {d : ℕ}
    (allC : ∀ atom : (M).Atom, (M).atomKind atom = .C)
    (schedule : (M).Definition73AtomLinearization) (full : (M).IsFull)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (originalFixed : Definition73FixedPhaseConfiguration d M)
    (Q : Definition73RealAssociatedVariables d M → ℝ)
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
    let parameters := generalCutAnchoredParameters data wellFormed selection d originalFixed
    let chart := generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d
    Tendsto (fun scale : ℝ =>
      ∫ outer,
        (definition73AllEdgeProfileFluxProduct free epsilon (freeProfiles scale)
          (generalCutOutputParameterizedState data wellFormed selection d true
            (parameters outer) outer)).toReal *
          ∫ inner, Q (chart.symm (outer, inner)) *
            (definition73AllEdgeProfileFluxProduct fixed epsilon (fixedProfiles scale)
              (generalCutOutputParameterizedState data wellFormed selection d false
                (parameters outer) inner)).toReal
            ∂definition73RealAssociatedLebesgueVolume d Fixed
        ∂definition73RealAssociatedLebesgueVolume d Free)
      atTop (𝓝 (∫ input, Q input ∂schedule.definition73FullRegularAssociatedMeasure
        full wellFormed.linePathWellFormed presentations epsilon)) := by
  dsimp only
  have original := tendsto_integral_definition73ScaledProfileFluxProduct_compact
    schedule full wellFormed.linePathWellFormed presentations hd positive Q continuousQ compactQ
    profiles nonnegative compactProfiles unitMass
  apply original.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with scale positiveScale
  have originalL1 := integrable_definition73ScaledProfileFluxProduct_fullReal
    schedule full wellFormed.linePathWellFormed presentations positive Q continuousQ compactQ
    profiles nonnegative unitMass positiveScale
  have gluedL1 : Integrable (fun input => Q input *
      (definition73AllEdgeProfileFluxProduct presentations epsilon
        (definition73ScaledLocalResidualProfiles profiles scale)
        (definition73GlueFixedPhase d M originalFixed input.1, input.2)).toReal)
      (definition73RealAssociatedLebesgueVolume d M) := by
    simpa only [fullGlue full originalFixed] using originalL1
  have ordered := (integrable_and_integral_allC_generalCut_profileFlux_ordered
    data wellFormed selection allC d originalFixed presentations epsilon
    (definition73ScaledLocalResidualProfiles profiles scale) Q gluedL1).2
  simpa only [fullGlue full originalFixed] using ordered

/-- Constructed unit-mass canonical profiles and BOTH unchanged output
epsilon factors give the actual general-cut normalized compact limit. -/
theorem tendsto_allC_generalCut_canonical_normalized_of_full_compact {d : ℕ}
    (allC : ∀ atom : (M).Atom, (M).atomKind atom = .C)
    (schedule : (M).Definition73AtomLinearization) (full : (M).IsFull)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (originalFixed : Definition73FixedPhaseConfiguration d M)
    (Q : Definition73RealAssociatedVariables d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q) :
    let free := generalCutOutputBranchPresentationFamily data wellFormed selection true (W presentations)
    let fixed := generalCutOutputBranchPresentationFamily data wellFormed selection false (W presentations)
    let profiles := fun _ : (M).Atom => definition73CanonicalLocalResidualProfile d
    let freeProfiles := fun scale atom => definition73ScaledLocalResidualProfiles profiles scale
      (generalCutOutputAtomEquiv data wellFormed selection true atom).val
    let fixedProfiles := fun scale atom => definition73ScaledLocalResidualProfiles profiles scale
      (generalCutOutputAtomEquiv data wellFormed selection false atom).val
    let parameters := generalCutAnchoredParameters data wellFormed selection d originalFixed
    let chart := generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d
    Tendsto (fun scale : ℝ =>
      definition73AssociatedEpsilonFactor d Free epsilon *
        ∫ outer,
          (definition73AllEdgeProfileFluxProduct free epsilon (freeProfiles scale)
            (generalCutOutputParameterizedState data wellFormed selection d true
              (parameters outer) outer)).toReal *
            (definition73AssociatedEpsilonFactor d Fixed epsilon *
              ∫ inner, Q (chart.symm (outer, inner)) *
                (definition73AllEdgeProfileFluxProduct fixed epsilon (fixedProfiles scale)
                  (generalCutOutputParameterizedState data wellFormed selection d false
                    (parameters outer) inner)).toReal
                ∂definition73RealAssociatedLebesgueVolume d Fixed)
          ∂definition73RealAssociatedLebesgueVolume d Free)
      atTop (𝓝 (schedule.definition73FullRegularAssociatedIntegral
        full wellFormed.linePathWellFormed presentations epsilon Q)) := by
  dsimp only
  have original := tendsto_allC_generalCut_scaledProfiles_of_full_compact
    data wellFormed selection allC schedule full presentations hd positive originalFixed
    Q continuousQ compactQ (fun _ : (M).Atom => definition73CanonicalLocalResidualProfile d)
    (fun _ => definition73CanonicalLocalResidualProfile_nonneg d)
    (fun _ => hasCompactSupport_definition73CanonicalLocalResidualProfile d)
    (fun _ => integral_definition73CanonicalLocalResidualProfile d)
  have normalized := original.const_mul (definition73AssociatedEpsilonFactor d M epsilon)
  unfold RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedIntegral
  apply normalized.congr
  intro scale
  dsimp only
  rw [← generalCutOutput_associatedEpsilonFactor_mul data wellFormed selection d positive.ne',
    mul_assoc, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun outer => by ring

end

end Boltzmann.Molecule.AllCGeneralCutCompactLimit
