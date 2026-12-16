module

public import Boltzmann.Molecule.Definition73SharpDomainNoncompact
public import Boltzmann.Molecule.Definition812CutProfileOrderedIntegral

/-!
# Noncompact nonnegative tests in the original sharp-domain cut estimate

Locked source: arXiv:2408.07818v3, Definition 7.3, Proposition 7.5,
Definition 8.3(1), Definition 8.12(2), Proposition 8.14 and Remark 8.15,
printed pages 64--73, reread completely; page 73 was also visually checked.
This supplies a noncompact approximation dependency, not a numbered closure.

Radial compact cutoffs live on the ORIGINAL star-phase/real-time carrier.
Their proved monotonicity and pointwise limit recover the whole sharp-domain
lower integral, allowing infinity. Each compact test has actual regular-source
L1 before conversion from a real integral. C546 and monotonicity of actual
ordinary profile integrals remove compact support from the nonnegative
continuous base test, with NO integrability premise on that test.

The actual cut consumer preserves SAME Q, WHOLE original D, free-outer/
fixed-inner order and genuine outer-dependent fixed phases. The result is
an UNNORMALIZED one-sided inequality for a FULL source, positive dimension
and epsilon. It does not assert sharp-domain convergence, limit interchange,
arbitrary fixed-end singular composition, general O-segment surgery,
discontinuous physical-test equivalence or unrestricted Delta. The source
and output epsilon factors are unchanged. See docs/NONCOMPACT_SHARP_DOMAIN_C547.md.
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
/-- The sharp-domain regular source integral is bounded by the liminf of
the ACTUAL free-outer/fixed-inner ordinary cut approximants. The SAME Q
and whole original D are evaluated through the actual inverse chart;
fixed-copy parameters depend on the outer free phases. This is an
unnormalized one-sided bound for NONCOMPACT continuous nonnegative Q.
No integrability premise is retained; infinite values are preserved.
This is not convergence or singular composition. -/
theorem lintegral_wholeDomain_le_liminf_toyCut_canonical_of_full {d : ℕ}
    (schedule : data.incidence.Definition73AtomLinearization) (full : data.incidence.IsFull)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (layers : LayerData data.incidence) (tau : PositiveLayerWidth)
    (Q : Definition73RealAssociatedVariables d data.incidence → ℝ)
    (continuousQ : Continuous Q)
    (nonnegativeQ : ∀ input, 0 ≤ Q input) :
    let free := data.toyCutOutputBranchPresentationFamily wellFormed selection true presentations
    let fixed := data.toyCutOutputBranchPresentationFamily wellFormed selection false presentations
    let profiles := fun _ : data.incidence.Atom => definition73CanonicalLocalResidualProfile d
    let freeProfiles := fun scale atom => definition73ScaledLocalResidualProfiles profiles scale
      (data.toyCutOutputAtoms wellFormed selection true atom).val
    let fixedProfiles := fun scale atom => definition73ScaledLocalResidualProfiles profiles scale
      (data.toyCutOutputAtoms wellFormed selection false atom).val
    let chart := data.toyCutOutputRealAssociatedMeasurableEquiv wellFormed selection d
    let sharpQ := (Prod.snd ⁻¹' definition73RealAssociatedTimeDomain layers tau).indicator Q
    (∫⁻ input, ENNReal.ofReal (sharpQ input) ∂schedule.definition73FullRegularAssociatedMeasure
      full wellFormed.linePathWellFormed presentations epsilon) ≤
      Filter.liminf (fun scale : ℝ =>
        ∫⁻ outer,
          definition73AllEdgeProfileFluxProduct free epsilon (freeProfiles scale)
            (definition73GlueFixedPhase d Free
              (data.toyCutFreeFixedParameters wellFormed selection d originalFixed) outer.1, outer.2) *
            ∫⁻ inner, ENNReal.ofReal (sharpQ (chart.symm (outer, inner))) *
              definition73AllEdgeProfileFluxProduct fixed epsilon (fixedProfiles scale)
                (definition73GlueFixedPhase d Fixed
                  (data.toyCutRemainderFixedParameters wellFormed selection d originalFixed outer.1)
                  inner.1, inner.2)
              ∂definition73RealAssociatedLebesgueVolume d Fixed
          ∂definition73RealAssociatedLebesgueVolume d Free) atTop := by
  dsimp only
  have lower := lintegral_definition73WholeRealDomain_le_liminf_canonical
    schedule full wellFormed.linePathWellFormed presentations hd positive
    layers tau Q continuousQ nonnegativeQ
  refine lower.trans_eq (congrArg (fun f : ℝ → ℝ≥0∞ => Filter.liminf f atTop) ?_)
  funext scale
  have measurableDomain : MeasurableSet
      (Prod.snd ⁻¹' definition73RealAssociatedTimeDomain layers tau :
        Set (Definition73RealAssociatedVariables d data.incidence)) :=
    (measurableSet_definition73RealAssociatedTimeDomain layers tau).preimage measurable_snd
  have measurableTest := ENNReal.continuous_ofReal.measurable.comp
    (continuousQ.measurable.indicator measurableDomain)
  have ordered := data.lintegral_toyCutOutput_profileFlux_ordered wellFormed selection d
    originalFixed presentations epsilon
    (definition73ScaledLocalResidualProfiles
      (fun _ : data.incidence.Atom => definition73CanonicalLocalResidualProfile d) scale)
    (measurable_definition73CanonicalScaledLocalResidualProfiles scale)
    (fun input => ENNReal.ofReal
      ((Prod.snd ⁻¹' definition73RealAssociatedTimeDomain layers tau).indicator Q input))
    measurableTest
  simpa only [fullGlue full] using ordered

end
end Boltzmann.Molecule.MoleculeData
