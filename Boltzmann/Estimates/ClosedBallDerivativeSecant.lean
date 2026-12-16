module

public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.ENNReal.Real

/-!
# Genuine derivative suprema on the original closed spatial cells

Source context: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, especially the literal closed unit balls in (1.15) and the
spatial derivative in (A.5). This is a generic geometric prerequisite,
not an evolution, time-measurability or gradient-norm estimate.

A Lipschitz bound on a convex set containing a neighborhood controls a
GENUINE derivative even at a boundary point. The proof rescales the
function toward that boundary point. Convexity keeps every sample inside
the same set; the actual derivative gives pointwise convergence of the
rescalings to its linear map, whose Lipschitz bound survives the limit.
The existing interior norm estimate is applied only to that linear map,
at a genuine interior point. No derivative continuity is used.

The mean value inequality gives the converse. Thus on a positive-radius
closed ball, the extended supremum of the actual derivative norms equals
the extended supremum of the SAME-ball secant ratios. Both infinities
are retained. A diagonal real quotient is exactly zero, not an omitted
exception. No nontrivial-domain or positive-dimension assumption is made;
the zero-dimensional singleton case is included. Positive radius is
essential and no radius-zero assertion is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Set Metric Filter
open scoped Topology NNReal ENNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A genuine derivative at ANY point of a convex set is controlled by
the set's Lipschitz constant when that set contains a neighborhood
somewhere. In particular the derivative point need not be interior. -/
theorem norm_le_of_hasFDerivAt_of_lipschitzOn_convex
    {f : E → F} {D : E →L[ℝ] F} {x y : E} {S : Set E} {C : ℝ≥0}
    (hD : HasFDerivAt f D x) (hx : x ∈ S) (hconv : Convex ℝ S)
    (hS : S ∈ 𝓝 y) (hLip : LipschitzOnWith C f S) : ‖D‖ ≤ C := by
  have hlinear : LipschitzOnWith C (fun z : E => D (z-x)) S := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro a ha b hb
    have hlim := ((hD.lim_real (a-x)).sub (hD.lim_real (b-x))).norm
    apply le_of_tendsto hlim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
    have hinv : u⁻¹ ∈ Icc (0 : ℝ) 1 :=
      ⟨inv_nonneg.mpr hu0.le, inv_le_one_of_one_le₀ hu⟩
    have hpa := hconv.add_smul_sub_mem hx ha hinv
    have hpb := hconv.add_smul_sub_mem hx hb hinv
    have hsub : (x + u⁻¹ • (a-x)) - (x + u⁻¹ • (b-x)) = u⁻¹ • (a-b) := by
      rw [add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right]
    calc
      ‖u • (f (x + u⁻¹ • (a-x)) - f x) -
          u • (f (x + u⁻¹ • (b-x)) - f x)‖ =
          u * ‖f (x + u⁻¹ • (a-x)) - f (x + u⁻¹ • (b-x))‖ := by
        rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos hu0]
      _ ≤ u * ((C : ℝ) * ‖(x + u⁻¹ • (a-x)) - (x + u⁻¹ • (b-x))‖) :=
        mul_le_mul_of_nonneg_left (hLip.norm_sub_le hpa hpb) hu0.le
      _ = u * ((C : ℝ) * (u⁻¹ * ‖a-b‖)) := by
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hu0.le)]
      _ = (C : ℝ) * ((u*u⁻¹) * ‖a-b‖) := by ring
      _ = (C : ℝ) * ‖a-b‖ := by rw [mul_inv_cancel₀ hu0.ne', one_mul]
  have hlinearD : HasFDerivAt (fun z : E => D (z-x)) D y := by
    simpa only [map_sub] using (D.hasFDerivAt (x := y)).sub_const (D x)
  exact hlinearD.le_of_lipschitzOn hS hlinear

/-- Exact extended derivative/secant equality on a positive-radius
closed ball. The derivative is specified and genuine at every point of
that SAME closed ball; no continuity or boundedness of D is assumed. -/
theorem iSup_ofReal_norm_derivative_closedBall_eq_iSup_secant
    {f : E → F} {D : E → E →L[ℝ] F} (center : E) {R : ℝ} (hR : 0 < R)
    (hD : ∀ x ∈ closedBall center R, HasFDerivAt f (D x) x) :
    (⨆ x : closedBall center R, ENNReal.ofReal ‖D x‖) =
      ⨆ x : closedBall center R, ⨆ y : closedBall center R,
        ENNReal.ofReal (‖f x-f y‖ / ‖(x : E)-(y : E)‖) := by
  let V : ℝ≥0∞ := ⨆ x : closedBall center R, ENNReal.ofReal ‖D x‖
  let Q : ℝ≥0∞ := ⨆ x : closedBall center R, ⨆ y : closedBall center R,
    ENNReal.ofReal (‖f x-f y‖ / ‖(x : E)-(y : E)‖)
  change V = Q
  apply le_antisymm
  · by_cases hQ : Q = ⊤
    · rw [hQ]
      exact le_top
    have hLip : LipschitzOnWith Q.toNNReal f (closedBall center R) := by
      rw [lipschitzOnWith_iff_norm_sub_le]
      intro x hx y hy
      have hquot : ENNReal.ofReal (‖f x-f y‖ / ‖x-y‖) ≤ Q :=
        le_iSup_of_le ⟨x, hx⟩ (le_iSup_of_le ⟨y, hy⟩ le_rfl)
      have hquotReal := (ENNReal.ofReal_le_iff_le_toReal hQ).mp hquot
      by_cases hxy : x = y
      · simp [hxy]
      · have hdist : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
        exact (div_le_iff₀ hdist).mp hquotReal
    refine iSup_le fun x => (ENNReal.ofReal_le_iff_le_toReal hQ).mpr ?_
    exact norm_le_of_hasFDerivAt_of_lipschitzOn_convex
      (hD x x.2) x.2 (convex_closedBall center R)
      (closedBall_mem_nhds center hR) hLip
  · by_cases hV : V = ⊤
    · rw [hV]
      exact le_top
    have hbound : ∀ x ∈ closedBall center R, ‖D x‖₊ ≤ V.toNNReal := by
      intro x hx
      change ‖D x‖ ≤ V.toReal
      apply (ENNReal.ofReal_le_iff_le_toReal hV).mp
      exact le_iSup (fun z : closedBall center R => ENNReal.ofReal ‖D z‖) ⟨x, hx⟩
    have hLip : LipschitzOnWith V.toNNReal f (closedBall center R) :=
      Convex.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
        (fun x hx => (hD x hx).hasFDerivWithinAt) hbound (convex_closedBall center R)
    refine iSup_le fun x => iSup_le fun y =>
      (ENNReal.ofReal_le_iff_le_toReal hV).mpr ?_
    by_cases hxy : (x : E) = (y : E)
    · simp [hxy]
    · have hdist : 0 < ‖(x : E)-(y : E)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      exact (div_le_iff₀ hdist).mpr (hLip.norm_sub_le x.2 y.2)

end

end Boltzmann.Estimates
