module

public import Boltzmann.Molecule.Definition73SharpDomainMonotoneIntegral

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

namespace Boltzmann.Molecule

open Classical MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The one-sided canonical sharp-domain estimate for every continuous
nonnegative original test, WITHOUT compact support or an L1 premise.
Both sides are lower integrals and infinite values are preserved. -/
theorem lintegral_definition73WholeRealDomain_le_liminf_canonical
    (schedule : M.Definition73AtomLinearization) (full : M.IsFull)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (Q : Definition73RealAssociatedVariables d M → ℝ)
    (continuousQ : Continuous Q) (nonnegativeQ : ∀ input, 0 ≤ Q input) :
    (∫⁻ input, ENNReal.ofReal
      ((Prod.snd ⁻¹' definition73RealAssociatedTimeDomain layers tau).indicator Q input)
      ∂schedule.definition73FullRegularAssociatedMeasure full hpath presentations epsilon) ≤
      Filter.liminf (fun scale : ℝ =>
        ∫⁻ input, ENNReal.ofReal
          ((Prod.snd ⁻¹' definition73RealAssociatedTimeDomain layers tau).indicator Q input) *
          definition73AllEdgeProfileFluxProduct presentations epsilon
            (definition73ScaledLocalResidualProfiles
              (fun _ : M.Atom => definition73CanonicalLocalResidualProfile d) scale)
            (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full input)
          ∂definition73RealAssociatedLebesgueVolume d M) atTop := by
  have exhaustion := tendsto_lintegral_definition73CompactCutoff_wholeDomain
    (schedule.definition73FullRegularAssociatedMeasure full hpath presentations epsilon)
    layers tau Q continuousQ.measurable nonnegativeQ
  apply le_of_tendsto' exhaustion
  intro n
  have properties := continuous_hasCompactSupport_definition73RealAssociatedCompactCutoff_test
    Q continuousQ n
  have lower := integral_definition73WholeRealDomain_le_liminf_canonical
    schedule full hpath presentations hd positive layers tau
    (fun input => definition73RealAssociatedCompactCutoff n input * Q input)
    properties.1 properties.2
    (fun input => mul_nonneg (definition73RealAssociatedCompactCutoff_mem_Icc n input).1
      (nonnegativeQ input))
  rw [ofReal_integral_definition73CompactCutoff_wholeDomain
    schedule full hpath presentations epsilon layers tau Q continuousQ nonnegativeQ n] at lower
  refine lower.trans (Filter.liminf_le_liminf ?_)
  exact Filter.Eventually.of_forall fun scale => lintegral_mono fun input => by
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    by_cases member : input.2 ∈ definition73RealAssociatedTimeDomain layers tau
    · simp only [Set.indicator, Set.mem_preimage, member, ite_true]
      exact mul_le_of_le_one_left (nonnegativeQ input)
        (definition73RealAssociatedCompactCutoff_mem_Icc n input).2
    · simp only [Set.indicator, Set.mem_preimage, member, ite_false, le_refl]

end
end Boltzmann.Molecule
