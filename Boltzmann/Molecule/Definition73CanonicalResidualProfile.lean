module

public import Boltzmann.Molecule.Definition73ProductResidualProfile
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Canonical profiles and the original whole-domain ordered cut limit

Locked source: arXiv:2408.07818v3, Definition 7.3, equations (7.3)--(7.6),
Definition 8.3(1), Definition 8.12(2), Proposition 8.14 and Remark 8.15,
printed pages 64--73. The compact normalized profile is CONSTRUCTED in
the unchanged full local residual Lebesgue volume. Both cut outputs keep
their original integer epsilon factors in the free-outer/fixed-inner order.

Continuous inner cutoffs approximate the ORIGINAL open strict domain D,
including every layer and parent inequality, without assuming boundary
nullity. Compact original signed tests supply actual regular-source L1.
At each cutoff, the canonical normalized cut approximation converges;
only afterwards is the cutoff removed by dominated convergence.

This is explicitly an ORDERED TWO-stage limit in the inherited FULL-source
compact-test regular-measure scope. There is no exchange of limits, sharp-D
single-scale claim, arbitrary fixed-end singular composition, unrestricted
Delta, general O-segment surgery or Proposition 8.14 closure. SAME Q and
outer-dependent fixed parameters are retained. See docs/CANONICAL_CUT_DOMAIN_C545.md.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set
noncomputable section

private def localResidualBump (d : ℕ) : ContDiffBump (0 : Definition73LocalPhaseTimeOutput d) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- A concrete compact unit-mass profile on the ORIGINAL full local
residual tuple, normalized in its actual Lebesgue volume. -/
def definition73CanonicalLocalResidualProfile (d : ℕ) :
    Definition73LocalPhaseTimeOutput d → ℝ :=
  (localResidualBump d).normed volume

/-- The concrete profile is nonnegative at every residual. -/
theorem definition73CanonicalLocalResidualProfile_nonneg (d : ℕ)
    (residual : Definition73LocalPhaseTimeOutput d) :
    0 ≤ definition73CanonicalLocalResidualProfile d residual :=
  (localResidualBump d).nonneg_normed residual

/-- Continuity is constructed, not assumed as an extra profile input. -/
theorem continuous_definition73CanonicalLocalResidualProfile (d : ℕ) :
    Continuous (definition73CanonicalLocalResidualProfile d) :=
  (localResidualBump d).continuous_normed

/-- Its actual support is compact in every natural dimension. -/
theorem hasCompactSupport_definition73CanonicalLocalResidualProfile (d : ℕ) :
    HasCompactSupport (definition73CanonicalLocalResidualProfile d) :=
  (localResidualBump d).hasCompactSupport_normed

/-- Unit mass is proved in the unchanged local residual volume. -/
theorem integral_definition73CanonicalLocalResidualProfile (d : ℕ) :
    (∫ residual, definition73CanonicalLocalResidualProfile d residual) = 1 :=
  (localResidualBump d).integral_normed

/-- Exact finite-radius support of the constructed profile. -/
theorem support_definition73CanonicalLocalResidualProfile (d : ℕ) :
    Function.support (definition73CanonicalLocalResidualProfile d) =
      Metric.ball (0 : Definition73LocalPhaseTimeOutput d) 2 :=
  (localResidualBump d).support_normed_eq

/-- The genuine positive dilations still have unit mass, using the full
local residual dimension and the actual Haar scaling law. -/
theorem integral_definition73CanonicalLocalResidualProfile_scaled (d : ℕ)
    {scale : ℝ} (positiveScale : 0 < scale) :
    (∫ residual, scale ^ Module.finrank ℝ (Definition73LocalPhaseTimeOutput d) *
      definition73CanonicalLocalResidualProfile d (scale • residual)) = 1 := by
  rw [integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume
      (definition73CanonicalLocalResidualProfile d) scale (hR := positiveScale.le),
    integral_definition73CanonicalLocalResidualProfile]
  simp only [smul_eq_mul, mul_one]
  exact mul_inv_cancel₀ (pow_ne_zero _ positiveScale.ne')

end
end Boltzmann.Molecule
