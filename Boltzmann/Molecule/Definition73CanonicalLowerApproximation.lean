module

public import Boltzmann.Molecule.Definition73CanonicalResidualProfile
public import Boltzmann.Molecule.Definition73ScaledProfileIntegrable
public import Mathlib.Topology.Order.LiminfLimsup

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

/-- Actual canonical local dilations are measurable at every real scale. -/
theorem measurable_definition73CanonicalScaledLocalResidualProfiles
    (scale : ℝ) (atom : M.Atom) :
    Measurable (definition73ScaledLocalResidualProfiles
      (fun _ : M.Atom => definition73CanonicalLocalResidualProfile d) scale atom) := by
  unfold definition73ScaledLocalResidualProfiles
  have dilation : Continuous (fun residual : Definition73LocalPhaseTimeOutput d =>
      scale • residual) := continuous_id.const_smul scale
  have profile := (continuous_definition73CanonicalLocalResidualProfile d).comp dilation
  exact (ENNReal.continuous_ofReal.comp (continuous_const.mul profile)).measurable

/-- Finite real profiles and printed flux give a finite product, without
assuming positive scale or epsilon, even on empty carriers. -/
theorem definition73ScaledProfileFluxProduct_ne_top
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (profiles : M.Atom → Definition73LocalPhaseTimeOutput d → ℝ) (scale : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    definition73AllEdgeProfileFluxProduct presentations epsilon
      (definition73ScaledLocalResidualProfiles profiles scale) state ≠ ∞ := by
  unfold definition73AllEdgeProfileFluxProduct
  apply ENNReal.prod_ne_top
  intro atom _
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

/-- The canonical ordinary lower integrals converge to the independently
defined regular measure on compact continuous nonnegative tests. Original
source L1 is derived, not inferred from a scalar integral equality. -/
theorem tendsto_lintegral_definition73CanonicalProfileFluxProduct_compact
    (schedule : M.Definition73AtomLinearization) (full : M.IsFull)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Q : Definition73RealAssociatedVariables d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q)
    (nonnegativeQ : ∀ input, 0 ≤ Q input) :
    Tendsto (fun scale : ℝ =>
      ∫⁻ input, ENNReal.ofReal (Q input) *
        definition73AllEdgeProfileFluxProduct presentations epsilon
          (definition73ScaledLocalResidualProfiles
            (fun _ : M.Atom => definition73CanonicalLocalResidualProfile d) scale)
          (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full input)
        ∂definition73RealAssociatedLebesgueVolume d M)
      atTop (𝓝 (ENNReal.ofReal (∫ input, Q input
        ∂schedule.definition73FullRegularAssociatedMeasure full hpath presentations epsilon))) := by
  have realLimit := tendsto_integral_definition73ScaledProfileFluxProduct_compact
    schedule full hpath presentations hd positive Q continuousQ compactQ
    (fun _ : M.Atom => definition73CanonicalLocalResidualProfile d)
    (fun _ => definition73CanonicalLocalResidualProfile_nonneg d)
    (fun _ => hasCompactSupport_definition73CanonicalLocalResidualProfile d)
    (fun _ => integral_definition73CanonicalLocalResidualProfile d)
  have result := ENNReal.continuous_ofReal.continuousAt.tendsto.comp realLimit
  apply result.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with scale positiveScale
  have sourceL1 := integrable_definition73ScaledProfileFluxProduct_fullReal
    schedule full hpath presentations positive Q continuousQ compactQ
    (fun _ : M.Atom => definition73CanonicalLocalResidualProfile d)
    (fun _ => definition73CanonicalLocalResidualProfile_nonneg d)
    (fun _ => integral_definition73CanonicalLocalResidualProfile d) positiveScale
  dsimp only [Function.comp_def]
  rw [ofReal_integral_eq_lintegral_ofReal sourceL1
    (Filter.Eventually.of_forall fun input =>
      mul_nonneg (nonnegativeQ input) ENNReal.toReal_nonneg)]
  apply lintegral_congr
  intro input
  rw [ENNReal.ofReal_mul (nonnegativeQ input), ENNReal.ofReal_toReal
    (definition73ScaledProfileFluxProduct_ne_top presentations epsilon _ scale _)]

end
end Boltzmann.Molecule
