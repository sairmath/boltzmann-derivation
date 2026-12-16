module

public import Boltzmann.Estimates.GaussianCollisionTimeIntegral

/-!
# One common positive time for the physical Gaussian coefficients

The exact coefficients are those proved for the physical positive step,
its genuine derivative, and same-initial stability. Continuity at zero
and three strict margins choose ONE positive time before any density,
derivative field, or iteration index is introduced. The same linear
weight reserve is then imposed by taking a minimum. No monotonicity of
the coefficient functions or desired iteration invariant is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open Boltzmann.Estimates Set Filter
open scoped Topology

noncomputable section

/-- A single numerical interval preserves both amplitude margins and
has strictly sub-rho stability coefficient, on the entire closed time
interval. It is chosen independently of all input data and indices. -/
theorem exists_pos_physicalGaussian_invariant_time
    {d : ℕ} {b c beta0 A0 A B0 B rho : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hbeta : b < beta0)
    (hA0 : 0 ≤ A0) (hAmargin : A0 < A)
    (hB0 : 0 ≤ B0) (hBmargin : B0 < B) (hrho : 0 < rho) :
    let H := (collisionLocalizationMass (b / 2) d).toReal
    let m := 1 + 2 / b
    let I : ℝ → ℝ := fun t => H * (Real.sqrt t / Real.sqrt c + m * t)
    let F : ℝ → ℝ := fun t => H * (2 * Real.sqrt t / Real.sqrt c + m * t)
    let P : ℝ → ℝ := fun t => H ^ 2 * (2 * t / c + m ^ 2 * t ^ 2)
    let Theta : ℝ → ℝ := fun t => A0 * I t + 2 * A * F t + A ^ 2 * P t
    ∃ T : ℝ, 0 < T ∧ b ≤ beta0 - c * T ∧
      ∀ t ∈ Icc 0 T,
        A0 + A ^ 2 * F t ≤ A ∧ B0 + B * Theta t ≤ B ∧ Theta t < rho := by
  intro H m I F P Theta
  have hmass := collisionLocalizationMass_ne_top (d := d) (half_pos hb)
  have hApos : 0 < A := hA0.trans_lt hAmargin
  have hBpos : 0 < B := hB0.trans_lt hBmargin
  have hI : Continuous I := by dsimp only [I]; fun_prop
  have hF : Continuous F := by dsimp only [F]; fun_prop
  have hP : Continuous P := by dsimp only [P]; fun_prop
  have hTheta : Continuous Theta :=
    ((hI.const_mul A0).add (hF.const_mul (2 * A))).add (hP.const_mul (A ^ 2))
  have hvalue : Continuous (fun t => A0 + A ^ 2 * F t) :=
    continuous_const.add (hF.const_mul (A ^ 2))
  have hderivative : Continuous (fun t => B0 + B * Theta t) :=
    continuous_const.add (hTheta.const_mul B)
  have hvalueZero : A0 + A ^ 2 * F 0 < A := by simpa [F] using hAmargin
  have hderivativeZero : B0 + B * Theta 0 < B := by simpa [Theta, I, F, P] using hBmargin
  have hstabilityZero : Theta 0 < rho := by simpa [Theta, I, F, P] using hrho
  have hvalueEvent : ∀ᶠ t in 𝓝 (0 : ℝ), A0 + A ^ 2 * F t < A :=
    hvalue.continuousAt.eventually (gt_mem_nhds hvalueZero)
  have hderivativeEvent : ∀ᶠ t in 𝓝 (0 : ℝ), B0 + B * Theta t < B :=
    hderivative.continuousAt.eventually (gt_mem_nhds hderivativeZero)
  have hstabilityEvent : ∀ᶠ t in 𝓝 (0 : ℝ), Theta t < rho :=
    hTheta.continuousAt.eventually (gt_mem_nhds hstabilityZero)
  have hall : ∀ᶠ t in 𝓝 (0 : ℝ),
      (A0 + A ^ 2 * F t < A ∧ B0 + B * Theta t < B) ∧ Theta t < rho :=
    (hvalueEvent.and hderivativeEvent).and hstabilityEvent
  obtain ⟨l, u, hzero, hsub⟩ := hall.exists_Ioo_subset
  let T := min (u / 2) ((beta0-b) / c)
  refine ⟨T, lt_min (half_pos hzero.2) (div_pos (sub_pos.mpr hbeta) hc), ?_, ?_⟩
  · have hsmall : T * c ≤ beta0 - b :=
      (le_div_iff₀ hc).mp (min_le_right (u / 2) ((beta0-b) / c))
    nlinarith
  · intro t ht
    have htu : t < u := lt_of_le_of_lt (ht.2.trans (min_le_left _ _)) (by linarith [hzero.2])
    have hevent := hsub ⟨hzero.1.trans_le ht.1, htu⟩
    exact ⟨hevent.1.1.le, hevent.1.2.le, hevent.2⟩

end

end Boltzmann.Kinetic
