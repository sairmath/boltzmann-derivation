module

public import Boltzmann.Molecule.Definition73ScaledProfileIntegrable
public import Boltzmann.Molecule.Definition812CutLocalFactors
public import Boltzmann.Molecule.Definition812CutOrderedRealIntegral

/-!
# Constructed local residual profiles and compact ordered cut limits

Locked source: arXiv:2408.07818v3, Definition 7.3, Remarks 7.4--7.7,
Definition 8.3(1), Definition 8.12(2), Proposition 8.14 and Remark 8.15,
printed pages 64--73. The product profile is constructed on the ORIGINAL
atom-indexed full residual carrier. Its compactness, unit mass and precise
finite-dimensional scaling are proved from the local profiles.

The actual local-profile/printed-flux product is bridged pointwise to the
existing full-real approximation, with the incoming flux once per atom.
Original source L1 is derived before ordered Fubini. The ordered cut limit
retains the SAME original signed Q and the actual outer-dependent fixed
parameters; no limit is passed through an inner integral.

The limit has the inherited FULL-source, positive-dimension/epsilon,
continuous compact-test scope of the existing regular-measure theorem.
It does not add fullness to a general paper statement or identify a
regular measure with unrestricted Delta. Arbitrary fixed-end singular
composition, general O-segment surgery and discontinuous physical/whole-D
tests remain outside this result. See docs/CUT_COMPACT_LIMIT_C544.md.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

open Classical MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

private theorem fullGlue {M : RawIncidence} {d : ℕ} (full : M.IsFull)
    (fixed : Definition73FixedPhaseConfiguration d M)
    (input : Definition73RealAssociatedVariables d M) :
    (definition73GlueFixedPhase d M fixed input.1, input.2) =
      definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full input := by
  have phases := congrArg
    (fun chart : Definition73StarPhaseConfiguration d M ≃ᵐ Definition73AllEdgePhaseConfiguration d M =>
      chart input.1)
    (definition73StarPhaseFixedFiber_full_coherence full d fixed)
  exact Prod.ext phases rfl

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "Free" => MoleculeData.incidence (data.toyCutOutput wellFormed selection true)
local notation "Fixed" => MoleculeData.incidence (data.toyCutOutput wellFormed selection false)

set_option maxHeartbeats 1000000 in
/-- For a FULL source and compact continuous signed Q, the ACTUAL ordered
ordinary cut approximants converge to the EXISTING regular source measure.
Global profile compactness/mass/scaling,original L1,paired L1 and ordered
Fubini are proved dependencies. No limit is moved through the inner
integral, and arbitrary-fixed-end singular operators are NOT asserted. -/
theorem tendsto_integral_toyCut_scaledProfiles_of_full_compact {d : ℕ}
    (schedule : data.incidence.Definition73AtomLinearization) (full : data.incidence.IsFull)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (Q : Definition73RealAssociatedVariables d data.incidence → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ)
    (nonnegative : ∀ atom point, 0 ≤ profiles atom point)
    (compactProfiles : ∀ atom, HasCompactSupport (profiles atom))
    (unitMass : ∀ atom, ∫ point, profiles atom point = 1) :
    let free := data.toyCutOutputBranchPresentationFamily wellFormed selection true presentations
    let fixed := data.toyCutOutputBranchPresentationFamily wellFormed selection false presentations
    let freeProfiles := fun scale atom => definition73ScaledLocalResidualProfiles profiles scale
      (data.toyCutOutputAtoms wellFormed selection true atom).val
    let fixedProfiles := fun scale atom => definition73ScaledLocalResidualProfiles profiles scale
      (data.toyCutOutputAtoms wellFormed selection false atom).val
    let chart := data.toyCutOutputRealAssociatedMeasurableEquiv wellFormed selection d
    Tendsto (fun scale : ℝ =>
      ∫ outer,
        (definition73AllEdgeProfileFluxProduct free epsilon (freeProfiles scale)
          (definition73GlueFixedPhase d Free
            (data.toyCutFreeFixedParameters wellFormed selection d originalFixed) outer.1, outer.2)).toReal *
          ∫ inner, Q (chart.symm (outer, inner)) *
            (definition73AllEdgeProfileFluxProduct fixed epsilon (fixedProfiles scale)
              (definition73GlueFixedPhase d Fixed
                (data.toyCutRemainderFixedParameters wellFormed selection d originalFixed outer.1)
                inner.1, inner.2)).toReal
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
  let freeFactor := definition73AllEdgeProfileFluxProduct
    (data.toyCutOutputBranchPresentationFamily wellFormed selection true presentations) epsilon
    (fun atom => definition73ScaledLocalResidualProfiles profiles scale
      (data.toyCutOutputAtoms wellFormed selection true atom).val)
  let fixedFactor := definition73AllEdgeProfileFluxProduct
    (data.toyCutOutputBranchPresentationFamily wellFormed selection false presentations) epsilon
    (fun atom => definition73ScaledLocalResidualProfiles profiles scale
      (data.toyCutOutputAtoms wellFormed selection false atom).val)
  have pointwise (input : Definition73RealAssociatedVariables d data.incidence) :
      Q input *
        (definition73AllEdgeProfileFluxProduct presentations epsilon
          (definition73ScaledLocalResidualProfiles profiles scale)
          (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full input)).toReal =
        Q input * (freeFactor (data.toyCutOutputReader wellFormed selection true d
          (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2))).toReal *
          (fixedFactor (data.toyCutOutputReader wellFormed selection false d
            (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2))).toReal := by
    rw [mul_assoc, ← ENNReal.toReal_mul]
    change _ = Q input * (definition73AllEdgeProfileFluxProduct _ _ _ _ *
      definition73AllEdgeProfileFluxProduct _ _ _ _).toReal
    rw [data.toyCutOutputs_profileFluxProduct_mul wellFormed selection,
      fullGlue full originalFixed input]
  have originalL1 := integrable_definition73ScaledProfileFluxProduct_fullReal
    schedule full wellFormed.linePathWellFormed presentations positive Q continuousQ compactQ
    profiles nonnegative unitMass positiveScale
  have sourceL1 := originalL1.congr (Filter.Eventually.of_forall pointwise)
  have ordered := (data.integrable_and_integral_toyCutOutput_ordered wellFormed selection d
    originalFixed Q (fun state => (freeFactor state).toReal)
    (fun state => (fixedFactor state).toReal) sourceL1).2
  exact (integral_congr_ae (Filter.Eventually.of_forall pointwise)).trans ordered

end
end Boltzmann.Molecule.MoleculeData
