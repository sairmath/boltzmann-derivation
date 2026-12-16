module

public import Boltzmann.Estimates.PhysicalGaussianDerivativeIterates
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Spatial Lipschitz control of a specified actual Gaussian iterate limit

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the actual equation (1.13) and the spatial-gradient step after
(A.10). This is an implementation regularity bridge, not a paper
definition or an assertion that the limit is differentiable.

The positive horizon and genuine derivatives of every actual iterate
come from the proved derivative invariant, BEFORE initial data and the
specified limiting density. At a fixed admitted time and velocity,
the mean-value theorem gives the same Gaussian Lipschitz constant for
every iterate. Actual pointwise convergence then passes the distance
inequality to that SAME specified real density. Only the density values,
not their derivatives, are passed to a limit.

The convergence premise is explicit and can be supplied by the actual
C384/C385/C388 limit on a common subinterval. Separately selected
existential horizons are not identified. No limit is constructed anew
here, and no measurability, derivative convergence, everywhere derivative,
mild equation, ordinary Bol norm, mass or old-solution identification
is inferred. The uniform-in-time Lipschitz bound B is also retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

/-- The PROVED actual iterate derivatives give spatial Lipschitz control
of ANY specified actual pointwise real limit, at every admitted time and
velocity. Both the same-schedule Gaussian constant and its uniform bound
are proved; genuine differentiability of the limit is not asserted. -/
theorem exists_pos_physicalGaussianLimit_spatial_lipschitz_of_iterate_tendsto
    {d : ℕ} {A0 A B0 B b c beta0 : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hbeta : b < beta0)
    (hA0 : 0 ≤ A0) (hAmargin : A0 < A) (hB0 : 0 ≤ B0) (hBmargin : B0 < B) :
    ∃ T : ℝ, 0 < T ∧
      (∀ s ∈ Icc 0 T, b ≤ beta0-c*s) ∧
      ∀ initial : NonnegativePhaseDensity d, Measurable initial →
        (∀ z : PhasePoint d, initial z ≤ ENNReal.ofReal A0 *
          ENNReal.ofReal (Real.exp (-beta0 * ‖z.2‖ ^ 2))) →
        (∀ z : PhasePoint d,
          DifferentiableAt ℝ (fun x : Position d => (initial (x, z.2)).toReal) z.1) →
        (∀ z : PhasePoint d,
          ‖fderiv ℝ (fun x : Position d => (initial (x, z.2)).toReal) z.1‖ ≤
            B0 * Real.exp (-beta0 * ‖z.2‖ ^ 2)) →
        ∀ q : TimeDependentDensity d, ∀ t ∈ Icc 0 T, ∀ v : Velocity d,
          (∀ x : Position d,
            Tendsto (fun n : ℕ => (physicalFrozenGainLossIterate initial n t (x,v)).toReal)
              atTop (𝓝 ((q t (x,v)).toReal))) →
          LipschitzWith (Real.toNNReal (B * Real.exp (-(beta0-c*t) * ‖v‖ ^ 2)))
            (fun x : Position d => (q t (x,v)).toReal) ∧
          LipschitzWith (Real.toNNReal B) (fun x : Position d => (q t (x,v)).toReal) := by
  obtain ⟨T, hT, hbase, hderivatives⟩ :=
    exists_pos_physicalFrozenGainLossIterate_gaussian_derivative_invariant
      (d := d) hb hc hbeta hA0 hAmargin hB0 hBmargin
  refine ⟨T, hT, hbase, ?_⟩
  intro initial hi hcap hdiff hDcap q t ht v hconv
  have hiter := hderivatives initial hi hcap hdiff hDcap
  let C := B * Real.exp (-(beta0-c*t) * ‖v‖ ^ 2)
  have hbound (x y : Position d) :
      dist ((q t (x,v)).toReal) ((q t (y,v)).toReal) ≤ C * dist x y := by
    have hn (n : ℕ) :
        ‖(physicalFrozenGainLossIterate initial n t (x,v)).toReal -
          (physicalFrozenGainLossIterate initial n t (y,v)).toReal‖ ≤ C * ‖x-y‖ := by
      exact Convex.norm_image_sub_le_of_norm_fderiv_le
        (𝕜 := ℝ) (C := C)
        (f := fun a : Position d =>
          (physicalFrozenGainLossIterate initial n t (a,v)).toReal)
        (fun a _ => ((hiter n).2.2.2 t ht (a,v)).1)
        (fun a _ => ((hiter n).2.2.2 t ht (a,v)).2)
        (convex_univ : Convex ℝ (univ : Set (Position d))) (mem_univ y) (mem_univ x)
    have hlim := ((hconv x).sub (hconv y)).norm
    simpa only [dist_eq_norm] using le_of_tendsto' hlim hn
  have hB : 0 ≤ B := hB0.trans hBmargin.le
  have hC : C ≤ B := by
    have hpos : 0 ≤ beta0-c*t := hb.le.trans (hbase t ht)
    have hexp : Real.exp (-(beta0-c*t) * ‖v‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpos) (sq_nonneg _))
    exact (mul_le_mul_of_nonneg_left hexp hB).trans_eq (mul_one B)
  refine ⟨LipschitzWith.of_dist_le' hbound, LipschitzWith.of_dist_le' ?_⟩
  intro x y
  exact (hbound x y).trans (mul_le_mul_of_nonneg_right hC dist_nonneg)

end

end Boltzmann.Kinetic
