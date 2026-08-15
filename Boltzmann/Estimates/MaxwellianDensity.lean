import Boltzmann.Estimates.TwoParticle
import Boltzmann.Kinetic.BolNorm

/-!
# The spatial density bound from the Maxwellian bound

The excluded-overlap estimate rests on one hypothesis: that the spatial density
of `f`, obtained by integrating out the velocity, is bounded.  This file derives
that from the Maxwellian bound of equation (1.16).

The derivation is the obvious one.  The Maxwellian bound says `e^{2 beta |v|^2}
f` is bounded by `A`, so `f` is at most `A` times a Gaussian in the velocity,
and integrating a Gaussian in `d` variables gives `(pi / (2 beta))^{d/2}`.  The
spatial density bound is therefore `A` times that, and the constant is explicit.

Two things are worth stating exactly.

The hypothesis used here is the *pointwise* Maxwellian bound, not the
`L^infinity` one that equation (1.16) prints.  The pointwise form is strictly
stronger, so a conditional statement built on it is weaker than one built on
(1.16).  Assuming more is the safe direction for a lemma whose conclusion is
used as a hypothesis downstream, but it is a real difference and it is not
hidden: `maxwellianSupBound` and `maxwellianEssSupBound` are separate
definitions in the concrete model, with only the implication from the first to
the second proved.  Deriving a genuine spatial density bound from the essential
supremum would give an almost-everywhere conclusion, which the excluded-overlap
argument would then have to carry; that is not done here.

The Gaussian mass is separated from the bound that uses it, so that the value
computation and the estimate can be read independently.
-/

namespace Boltzmann.Estimates

open MeasureTheory Boltzmann.Kinetic
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The total mass of the Gaussian `e^{-b |v|^2}` on velocity space. -/
def gaussianMass (b : ℝ) (d : ℕ) : ℝ≥0∞ :=
  ∫⁻ v : Boltzmann.Velocity d,
    ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2)) ∂volume

/-- The Gaussian is integrable on velocity space.

Mathlib states integrability for the complex Gaussian; the real one is its
norm. -/
theorem integrable_gaussian {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : Boltzmann.Velocity d ↦ Real.exp (-b * ‖v‖ ^ 2))
      volume := by
  have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := Boltzmann.Velocity d) (b := (b : ℂ)) (by simpa using hb) 0 0
  refine hc.norm.congr (Filter.Eventually.of_forall fun v ↦ ?_)
  simp [Complex.norm_exp, ← Complex.ofReal_pow]

/-- **The Gaussian mass.**

The mass of `e^{-b |v|^2}` over `d`-dimensional velocity space is
`(pi / b)^{d/2}`. -/
theorem gaussianMass_eq {b : ℝ} (hb : 0 < b) (d : ℕ) :
    gaussianMass b d =
      ENNReal.ofReal ((Real.pi / b) ^ ((d : ℝ) / 2)) := by
  rw [gaussianMass, ← ofReal_integral_eq_lintegral_ofReal (integrable_gaussian hb)
    (Filter.Eventually.of_forall fun v ↦ (Real.exp_pos _).le)]
  congr 1
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb,
    finrank_euclideanSpace_fin]

/-- The Gaussian mass is finite. -/
theorem gaussianMass_ne_top {b : ℝ} (hb : 0 < b) (d : ℕ) :
    gaussianMass b d ≠ ⊤ := by
  rw [gaussianMass_eq hb]
  exact ENNReal.ofReal_ne_top

/-- The pointwise Maxwellian bound turns into a pointwise Gaussian bound on `f`
itself. -/
theorem le_gaussian_of_maxwellian {f : Boltzmann.PhasePoint d → ℝ≥0∞}
    {A beta : ℝ}
    (h : ∀ z : Boltzmann.PhasePoint d,
      maxwellianWeight beta z * f z ≤ ENNReal.ofReal A)
    (z : Boltzmann.PhasePoint d) :
    f z ≤ ENNReal.ofReal A *
      ENNReal.ofReal (Real.exp (-beta * ‖z.2‖ ^ 2)) := by
  have hpos : (0 : ℝ) < Real.exp (beta * ‖z.2‖ ^ 2) := Real.exp_pos _
  have hw : maxwellianWeight beta z =
      (ENNReal.ofReal (Real.exp (-beta * ‖z.2‖ ^ 2)))⁻¹ := by
    rw [maxwellianWeight, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
      ← Real.exp_neg]
    ring_nf
  have hz := h z
  rw [hw] at hz
  have hne : ENNReal.ofReal (Real.exp (-beta * ‖z.2‖ ^ 2)) ≠ 0 := by
    simp [ENNReal.ofReal_eq_zero, not_le, Real.exp_pos]
  calc f z
      = ENNReal.ofReal (Real.exp (-beta * ‖z.2‖ ^ 2)) *
          ((ENNReal.ofReal (Real.exp (-beta * ‖z.2‖ ^ 2)))⁻¹ * f z) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hne ENNReal.ofReal_ne_top,
          one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-beta * ‖z.2‖ ^ 2)) * ENNReal.ofReal A :=
        mul_le_mul' le_rfl hz
    _ = ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-beta * ‖z.2‖ ^ 2)) :=
        mul_comm _ _

/-- **The spatial density bound from the Maxwellian bound.**

A pointwise Maxwellian bound with weight `beta` and constant `A` gives a spatial
density bound with constant `A` times the Gaussian mass, which is
`A (pi / beta)^{d/2}`.

The hypothesis is the pointwise bound, which is strictly stronger than the
`L^infinity` bound printed in (1.16).  That difference is real and is discussed
in the module header. -/
theorem spatialDensityBound_of_maxwellian {f : Boltzmann.PhasePoint d → ℝ≥0∞}
    {A beta : ℝ}
    (h : ∀ z : Boltzmann.PhasePoint d,
      maxwellianWeight beta z * f z ≤ ENNReal.ofReal A) :
    SpatialDensityBound f (ENNReal.ofReal A * gaussianMass beta d) := by
  intro x
  calc (∫⁻ v : Boltzmann.Velocity d, f (x, v) ∂volume)
      ≤ ∫⁻ v : Boltzmann.Velocity d, ENNReal.ofReal A *
          ENNReal.ofReal (Real.exp (-beta * ‖v‖ ^ 2)) ∂volume :=
        lintegral_mono fun v ↦ le_gaussian_of_maxwellian h (x, v)
    _ = ENNReal.ofReal A * gaussianMass beta d := by
        rw [gaussianMass]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- **The excluded-overlap estimate from the Maxwellian bound.**

Putting the chain together: a pointwise Maxwellian bound and unit mass give the
page-62 excluded-overlap estimate with a completely explicit constant. -/
theorem lintegral_productDensity_compl_nonoverlapSet_le_of_maxwellian
    {s : ℕ} {f : Boltzmann.PhasePoint d → ℝ≥0∞} (hf : Measurable f)
    {A beta : ℝ} (hbeta : 0 < beta)
    (h : ∀ z : Boltzmann.PhasePoint d,
      maxwellianWeight beta z * f z ≤ ENNReal.ofReal A)
    (hmass : (∫⁻ z : Boltzmann.PhasePoint d, f z ∂volume) = 1)
    (hd : 0 < d) (ε : ℝ) :
    (∫⁻ z in (Boltzmann.nonoverlapSet d s ε)ᶜ,
        Statistical.productDensity f z ∂volume) ≤
      (s : ℝ≥0∞) ^ 2 *
        ((ENNReal.ofReal A *
            ENNReal.ofReal ((Real.pi / beta) ^ ((d : ℝ) / 2))) *
          ((ENNReal.ofReal ε) ^ d * euclideanBallVolumeConstant d)) := by
  have hbound := spatialDensityBound_of_maxwellian h
  rw [gaussianMass_eq hbeta] at hbound
  exact lintegral_productDensity_compl_nonoverlapSet_le_of_spatialDensity hf
    hbound hmass hd ε

end

end Boltzmann.Estimates
