module

public import Boltzmann.Molecule.Definition73RadialContactMeasure

/-!
# Definition 7.3: exact dilation of the radial contact measure

Locked source: arXiv:2408.07818v3, Definition 7.3(2), equations (7.3)--(7.4),
printed page 64; Proposition 7.5, printed pages 65--67. This is a local
normalization dependency for the radial constraint, not a construction of
the associated Delta product or its global integral.

The existing radial contact measure is epsilon^(d-1) times the pushforward
of ordinary, unnormalized unit-sphere area. Dilating its radius by a positive
factor a therefore multiplies the pushforward measure by exactly a^(d-1).
There is no extra sphere-area factor and no inverse radial-time Jacobian.

The covariance is valid for every dimension and every real epsilon under
the existing totalized definition. No positivity of epsilon is needed for
this algebraic identity; the physical hard-sphere interpretation still
requires positive epsilon. In particular, this does not replace epsilon
by its absolute value or by a newly introduced truncated radius.

No ambient-volume disintegration, fixed-radius coarea identity, incoming
branch restriction, endpoint removal or complete Proposition 7.5 is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- Positive dilation of the actual radial contact measure has precisely
the codimension-one coefficient, including the definition's totalized
nonpositive-radius and zero-dimensional cases. -/
theorem definition73RadialContactMeasure_dilate (d : ℕ) (epsilon : ℝ)
    {a : ℝ} (ha : 0 < a) :
    definition73RadialContactMeasure d (a * epsilon) =
      ENNReal.ofReal (a ^ (d - 1)) •
        (definition73RadialContactMeasure d epsilon).map
          (fun r : Velocity d => a • r) := by
  have hscale : Measurable (fun r : Velocity d => a • r) := by fun_prop
  have hparam : Measurable
      (fun omega : HardSphere.CollisionNormal d => epsilon • (omega : Velocity d)) := by
    fun_prop
  unfold definition73RadialContactMeasure
  rw [Measure.map_smul _ hscale.aemeasurable, Measure.map_map hscale hparam, smul_smul,
    mul_pow, ENNReal.ofReal_mul (pow_nonneg ha.le (d - 1))]
  simp only [Function.comp_def, mul_smul]

/-- Measurable nonnegative test functions obey the same exact dilation law;
neither finite integral nor probability normalization is assumed. -/
theorem lintegral_definition73RadialContactMeasure_dilate {d : ℕ}
    (epsilon : ℝ) {a : ℝ} (ha : 0 < a)
    {Q : Velocity d → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ r, Q r ∂definition73RadialContactMeasure d (a * epsilon) =
      ENNReal.ofReal (a ^ (d - 1)) *
        ∫⁻ r, Q (a • r) ∂definition73RadialContactMeasure d epsilon := by
  rw [definition73RadialContactMeasure_dilate d epsilon ha,
    lintegral_smul_measure, lintegral_map hQ (by fun_prop)]
  rfl

end

end Boltzmann.Molecule
