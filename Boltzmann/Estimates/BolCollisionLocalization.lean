module

public import Boltzmann.Estimates.BolLocalizationShift
public import Boltzmann.Estimates.CollisionDisplacementTail
public import Boltzmann.Estimates.DyadicDisplacementShell

/-!
# Actual one-density collision-kernel localization

Source: complete printed pages 188--189 of locked arXiv:2408.07818v3,
the kernel and spatial localization steps (A.7)--(A.10). This is a derived
pointwise one-density estimate, not the full collision-product estimate
or (A.5). The incoming velocities, actual positive collision kernel, and
arbitrary outgoing velocity in the original pointwise local supremum
are retained.

The Euclidean radius-sqrt(d) covering premise is explicit and is proved
in every dimension by the author-corrected lattice coverage theorem.
No essential estimate is promoted to pointwise, and no finite Bol-norm,
phase continuity, or desired density-product bound is assumed.

The base displacement shell contributes the explicit factor exp(theta),
where theta = c/(8*T), cancelling its dyadic n=0 Gaussian. Positive shells
use the actual fixed-shell Gaussian tail with that same theta.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic
open scoped ENNReal

noncomputable section

variable {d : ℕ}

private theorem collisionKernel_mul_timeGaussian_le_dyadicFactor
    {c r T : ℝ} (hc : 0 < c) (hr : 0 < r) (hrT : r ≤ T)
    (v v₁ : Boltzmann.Velocity d)
    (ω : Boltzmann.HardSphere.CollisionNormal d) (n : ℕ)
    (hshell : n = 0 ∨ (2 : ℝ) ^ n ≤ 2 * r * max ‖v‖ ‖v₁‖) :
    collisionKernel v v₁ ω *
        Real.exp (-(c * r) * (‖v‖ ^ 2 + ‖v₁‖ ^ 2)) ≤
      ((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T))) *
        Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2) := by
  have hT : 0 < T := hr.trans_le hrT
  have htheta : 0 < c / (8 * T) := by positivity
  rcases hshell with rfl | hshell
  · have hzero := collisionKernel_mul_timeGaussian_le_displacementTail
      hc hr hrT (le_refl (0 : ℝ)) v v₁ ω (by positivity)
    have hexp : Real.exp (c / (8 * T)) * Real.exp (-(c / (8 * T))) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    simpa only [pow_zero, one_pow, mul_one, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      mul_zero, zero_div, Real.exp_zero, mul_assoc, hexp] using hzero
  · have htail := collisionKernel_mul_timeGaussian_le_displacementTail
      hc hr hrT (by positivity : 0 ≤ (2 : ℝ) ^ n) v v₁ ω hshell
    have hexp : 1 ≤ Real.exp (c / (8 * T)) := Real.one_le_exp htheta.le
    have hfactor : 2 / Real.sqrt (c * r) ≤
        (2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T)) := by
      nlinarith [mul_le_mul_of_nonneg_left hexp
        (show 0 ≤ 2 / Real.sqrt (c * r) by positivity)]
    have htail' : collisionKernel v v₁ ω *
        Real.exp (-(c * r) * (‖v‖ ^ 2 + ‖v₁‖ ^ 2)) ≤
          (2 / Real.sqrt (c * r)) *
            Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2) := by
      convert htail using 1
      congr 2
      ring
    exact htail'.trans (mul_le_mul_of_nonneg_right hfactor (Real.exp_nonneg _))

/-- The actual collision kernel times one weighted density at its actual
characteristic shift is controlled by the Gaussian-weighted nearby local
suprema. The outgoing velocity is arbitrary and is not replaced by either
incoming velocity. The covering premise and positive time gap are explicit. -/
theorem collisionKernel_mul_bolIntegrand_characteristic_shift_le_dyadic
    (hcover : LatticeBallsCover d) {beta c r T : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hrT : r ≤ T)
    (f : Boltzmann.PhasePoint d → ℝ≥0∞) (k : Fin d → ℤ)
    (x : Boltzmann.Position d) (v v₁ u : Boltzmann.Velocity d)
    (ω : Boltzmann.HardSphere.CollisionNormal d)
    (hx : ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)) :
    ENNReal.ofReal (collisionKernel v v₁ ω *
        Real.exp (-(c * r) * (‖v‖ ^ 2 + ‖v₁‖ ^ 2))) *
      bolIntegrand beta f (x - r • v, u) ≤
        ENNReal.ofReal ((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T))) *
          ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) *
            ∑' j : {j : Fin d → ℤ //
              ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
              bolLocalSup beta f j.1 := by
  obtain ⟨n, _, hshell, hshift, _⟩ := exists_incoming_dyadic_displacement_shell hr v v₁
  let W : ℕ → ℝ≥0∞ := fun m =>
    ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ m) ^ 2))
  let N : ℕ → ℝ≥0∞ := fun m =>
    ∑' j : {j : Fin d → ℤ //
      ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ m + 2 * ((d : ℝ) + 1)}, bolLocalSup beta f j.1
  have hlocal : bolIntegrand beta f (x - r • v, u) ≤ N n :=
    bolIntegrand_characteristic_shift_le_tsum_bolLocalSup hcover f k x v u hx hshift
  have hkernel : ENNReal.ofReal (collisionKernel v v₁ ω *
        Real.exp (-(c * r) * (‖v‖ ^ 2 + ‖v₁‖ ^ 2))) ≤
      ENNReal.ofReal ((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T))) * W n := by
    calc
      _ ≤ ENNReal.ofReal (((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T))) *
          Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) :=
        ENNReal.ofReal_le_ofReal
          (collisionKernel_mul_timeGaussian_le_dyadicFactor hc hr hrT v v₁ ω n hshell)
      _ = _ := ENNReal.ofReal_mul (by positivity)
  calc
    _ ≤ (ENNReal.ofReal ((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T))) * W n) * N n :=
      mul_le_mul' hkernel hlocal
    _ = ENNReal.ofReal ((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T))) *
        (W n * N n) := mul_assoc _ _ _
    _ ≤ ENNReal.ofReal ((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T))) *
        ∑' m : ℕ, W m * N m :=
      mul_le_mul' le_rfl (ENNReal.le_tsum (f := fun m : ℕ => W m * N m) n)
    _ = _ := rfl

end

end Boltzmann.Estimates
