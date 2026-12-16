module

public import Boltzmann.Molecule.Definition73CanonicalLowerApproximation
public import Boltzmann.Molecule.Definition73WholeDomainInnerCutoff

/-!
# Sharp-domain lower bounds for actual canonical cut approximants

Locked source: arXiv:2408.07818v3, Definition 7.3, equations (7.3)--(7.6),
Definition 8.3(1), Definition 8.12(2), Proposition 8.14 and Remark 8.15,
printed pages 64--73. Complete source contexts were read. This is an
additive one-sided regular-approximation result, not a numbered closure.

The compact canonical profile is evaluated on the ORIGINAL full local
residual and printed negative-part flux. Actual source L1 and finiteness
of the ordinary kernel justify the real/lower-integral bridge. Inner
cutoffs lie below the SAME sharp-D test at every point, including boundary;
liminf monotonicity and regular-measure dominated convergence give the
one-sided sharp-domain lower bound WITHOUT exchanging limits or assuming
boundary nullity. The actual ordered cut formula preserves SAME Q, whole
original D, free-outer/fixed-inner order and outer-dependent fixed phases.

Scope: FULL source, positive spatial dimension and epsilon, nonnegative
continuous compact base test; unnormalized regular integral and ordinary
local profiles. No sharp-D convergence, arbitrary fixed-end singular
composition, general O-segment surgery, unrestricted Delta, Proposition
8.14, Sections 1--8 or Theorem 1 closure is asserted. Existing epsilon
normalizations are unchanged. See docs/SHARP_DOMAIN_LIMINF_C546.md.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The inner cutoffs are bounded by the ORIGINAL sharp domain indicator
on every nonnegative test, including the domain boundary. -/
theorem definition73WholeRealDomainCutoff_mul_le_indicator
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (Q : Definition73RealAssociatedVariables d M → ℝ)
    (nonnegativeQ : ∀ input, 0 ≤ Q input) (n : ℕ)
    (input : Definition73RealAssociatedVariables d M) :
    definition73WholeRealDomainCutoff layers tau n input.2 * Q input ≤
      (Prod.snd ⁻¹' definition73RealAssociatedTimeDomain layers tau).indicator Q input := by
  by_cases member : input.2 ∈ definition73RealAssociatedTimeDomain layers tau
  · simp only [Set.indicator, Set.mem_preimage, member, ite_true]
    exact mul_le_of_le_one_left (nonnegativeQ input)
      (definition73WholeRealDomainCutoff_mem_Icc layers tau n input.2).2
  · simp only [Set.indicator, Set.mem_preimage, member, ite_false]
    rw [definition73WholeRealDomainCutoff_eq_zero layers tau n input.2 member, zero_mul]

/-- The unchanged sharp-domain regular integral is a LOWER bound for
the liminf of the actual canonical ordinary profile approximants on that
SAME domain. This uses only domination by inner cutoffs, not boundary
nullity, interchange of limits or sharp-domain convergence. -/
theorem integral_definition73WholeRealDomain_le_liminf_canonical
    (schedule : M.Definition73AtomLinearization) (full : M.IsFull)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (Q : Definition73RealAssociatedVariables d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q)
    (nonnegativeQ : ∀ input, 0 ≤ Q input) :
    ENNReal.ofReal (∫ input,
      (Prod.snd ⁻¹' definition73RealAssociatedTimeDomain layers tau).indicator Q input
      ∂schedule.definition73FullRegularAssociatedMeasure full hpath presentations epsilon) ≤
      Filter.liminf (fun scale : ℝ =>
        ∫⁻ input, ENNReal.ofReal
          ((Prod.snd ⁻¹' definition73RealAssociatedTimeDomain layers tau).indicator Q input) *
          definition73AllEdgeProfileFluxProduct presentations epsilon
            (definition73ScaledLocalResidualProfiles
              (fun _ : M.Atom => definition73CanonicalLocalResidualProfile d) scale)
            (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full input)
          ∂definition73RealAssociatedLebesgueVolume d M) atTop := by
  have cutoffLimit := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_integral_definition73WholeRealDomainCutoff_fullRegular
      schedule full hpath presentations epsilon layers tau Q continuousQ compactQ)
  apply le_of_tendsto' cutoffLimit
  intro n
  have properties := continuous_hasCompactSupport_definition73WholeRealDomainCutoff_test
    layers tau Q continuousQ compactQ n
  have profileLimit := tendsto_lintegral_definition73CanonicalProfileFluxProduct_compact
    schedule full hpath presentations hd positive
    (fun input => definition73WholeRealDomainCutoff layers tau n input.2 * Q input)
    properties.1 properties.2
    (fun input => mul_nonneg
      (definition73WholeRealDomainCutoff_mem_Icc layers tau n input.2).1 (nonnegativeQ input))
  dsimp only [Function.comp_def]
  rw [← profileLimit.liminf_eq]
  refine Filter.liminf_le_liminf ?_
  exact Filter.Eventually.of_forall fun scale => lintegral_mono fun input =>
    mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (definition73WholeRealDomainCutoff_mul_le_indicator
        layers tau Q nonnegativeQ n input)) _

end
end Boltzmann.Molecule
