module

public import Boltzmann.Estimates.PhysicalGaussianInvariantTime

/-!
# One numerical horizon for the actual derivative-difference coefficients

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the spatial differentiation after (A.10). The exact forcing
coefficient is the one proved for the actual physical same-initial step
in C390: no quadratic or cubic derivative-tail contribution is removed.

The existing simultaneous value/derivative/stability horizon is restricted
using genuine continuity at zero of that exact forcing coefficient. One
positive time is selected before initial densities, families or indices.
The SAME linear Gaussian schedule and original amplitude margins remain.
There is no extra weight reserve and no monotonicity assumption on the
coefficients. This is only a numerical selector: it does not construct
the coupled derivative recurrence, prove derivative Cauchy convergence,
or identify any derivative of the current density or limit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open Boltzmann.Estimates Set Filter
open scoped Topology

noncomputable section

/-- The unchanged physical invariants, strict sub-rho contraction
coefficient, and exact density-forcing coefficient at most one hold on
one positive numerical interval, selected before any data or indices. -/
theorem exists_pos_physicalGaussian_derivative_contraction_time
    {d : ℕ} {b c beta0 A0 A B0 B rho : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hbeta : b < beta0)
    (hA0 : 0 ≤ A0) (hAmargin : A0 < A)
    (hB0 : 0 ≤ B0) (hBmargin : B0 < B) (hrho : 0 < rho) :
    let H := (collisionLocalizationMass (b / 2) d).toReal
    let m := 1 + 2 / b
    let I : ℝ → ℝ := fun t => H * (Real.sqrt t / Real.sqrt c + m * t)
    let F : ℝ → ℝ := fun t => H * (2 * Real.sqrt t / Real.sqrt c + m * t)
    let P : ℝ → ℝ := fun t => H ^ 2 * (2 * t / c + m ^ 2 * t ^ 2)
    let Q0 : ℝ → ℝ := fun t => H ^ 2 * (2 * t / c + 2 * m ^ 2 * t ^ 2)
    let Q3 : ℝ → ℝ := fun t => t * (4 * H ^ 2 / c + 2 * H ^ 2 * m ^ 2 * t) *
      (H * (Real.sqrt t / Real.sqrt (c / 2) + m * t))
    let Theta : ℝ → ℝ := fun t => A0 * I t + 2 * A * F t + A ^ 2 * P t
    let Psi : ℝ → ℝ := fun t => B0 * I t + A0 * B * Q0 t +
      2 * B * F t + 4 * A * B * P t + A ^ 2 * B * Q3 t
    ∃ T : ℝ, 0 < T ∧ b ≤ beta0 - c * T ∧
      ∀ t ∈ Icc 0 T,
        A0 + A ^ 2 * F t ≤ A ∧ B0 + B * Theta t ≤ B ∧
          Theta t < rho ∧ Psi t ≤ 1 := by
  intro H m I F P Q0 Q3 Theta Psi
  obtain ⟨T0, hT0, hreserve, hcoeff⟩ := exists_pos_physicalGaussian_invariant_time
    (d := d) hb hc hbeta hA0 hAmargin hB0 hBmargin hrho
  have hPsi : Continuous Psi := by
    dsimp only [Psi, I, F, P, Q0, Q3]
    fun_prop
  have hPsiZero : Psi 0 < 1 := by
    simp [Psi, I, F, P, Q0, Q3]
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), Psi t < 1 :=
    hPsi.continuousAt.eventually (gt_mem_nhds hPsiZero)
  obtain ⟨l, u, hzero, hsub⟩ := hsmall.exists_Ioo_subset
  let T := min T0 (u / 2)
  refine ⟨T, lt_min hT0 (half_pos hzero.2), ?_, ?_⟩
  · have hct : c * T ≤ c * T0 :=
      mul_le_mul_of_nonneg_left (min_le_left T0 (u / 2)) hc.le
    linarith
  · intro t ht
    have hold := hcoeff t ⟨ht.1, ht.2.trans (min_le_left T0 (u / 2))⟩
    have htu : t < u :=
      lt_of_le_of_lt (ht.2.trans (min_le_right T0 (u / 2))) (by linarith [hzero.2])
    exact ⟨hold.1, hold.2.1, hold.2.2, (hsub ⟨hzero.1.trans_le ht.1, htu⟩).le⟩

end

end Boltzmann.Kinetic
