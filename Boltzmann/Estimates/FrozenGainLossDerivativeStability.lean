module

public import Boltzmann.Estimates.FrozenGainLossStability

/-!
# Exact retained-tail comparison of two physical derivative formulas

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the actual gain/loss characteristic formula and its spatial
differentiation after (A.10). The expressions below are the literal E/J
formulas of the genuine physical frozen derivative theorem. This module
proves their scalar/vector comparison, not the physical instantiation.

Both inputs have genuine coefficient time L1. Their attenuation and
derivative-tail primitives are continuous, so bounded continuous
multipliers give the two actual outer derivative integrabilities BEFORE
integral subtraction. No arbitrary product of L1 functions is assumed
integrable. The exact tail length t-s is retained in every difference.

The derivative-error coefficient remains Gamma times the original
A0*I+2*A*F+A^2*P. The density-error forcing has the additional genuine
terms Q0=t^2*psi(0)*K^2 and Q3=integral (t-s)^2*psi(s)*K^3. Their presence
comes from multiplying attenuation differences by derivative tails; no
tail or positive term is dropped. Numerical physical moment bounds and
the actual physical coefficient instantiation remain separate tasks.
No current-density differentiability, C1, velocity regularity, derivative
Cauchy convergence, ordinary Bol norm or limit equation is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory Set Filter
open scoped Interval
open intervalIntegral

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem continuousOn_vector_tail
    {F : ℝ → V} {t : ℝ} (hi : IntervalIntegrable F volume 0 t) :
    ContinuousOn (fun s => ∫ r in s..t, F r) (uIcc 0 t) := by
  have h := (continuousOn_primitive_interval' hi (right_mem_uIcc : t ∈ uIcc 0 t)).neg
  change ContinuousOn (fun s => -(∫ r in t..s, F r)) (uIcc 0 t) at h
  simpa only [integral_symm t] using h

private theorem norm_scalar_pair_sub_le (a b : ℝ) (u v : V) :
    ‖a • u - b • v‖ ≤ |a| * ‖u-v‖ + |a-b| * ‖v‖ := by
  calc
    _ = ‖a • (u-v) + (a-b) • v‖ := by
      congr 1
      rw [smul_sub a u v, sub_smul a b v]
      abel
    _ ≤ ‖a • (u-v)‖ + ‖(a-b) • v‖ := norm_add_le _ _
    _ = _ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

private theorem norm_attenuated_derivative_pair_sub_le
    {e f L : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (hef : |e-f| ≤ L)
    (g h : ℝ) (u v j k : V) :
    ‖(e • u - (e*g) • j) - (f • v - (f*h) • k)‖ ≤
      ‖u-v‖ + L * ‖v‖ + |g| * ‖j-k‖ + |g-h| * ‖k‖ + L * |h| * ‖k‖ := by
  have hpair (a b : V) : ‖e • a - f • b‖ ≤ ‖a-b‖ + L * ‖b‖ := by
    refine (norm_scalar_pair_sub_le e f a b).trans ?_
    rw [abs_of_nonneg he0]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) he1)
      (mul_le_mul_of_nonneg_right hef (norm_nonneg _))
  have hsecond : ‖(e*g) • j - (f*h) • k‖ ≤
      |g| * ‖j-k‖ + |g-h| * ‖k‖ + L * |h| * ‖k‖ := by
    rw [mul_smul, mul_smul]
    refine (hpair (g • j) (h • k)).trans ?_
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact add_le_add (norm_scalar_pair_sub_le g h j k) le_rfl
  calc
    _ = ‖(e • u - f • v) - ((e*g) • j - (f*h) • k)‖ := by congr 1; abel
    _ ≤ ‖e • u - f • v‖ + ‖(e*g) • j - (f*h) • k‖ := norm_sub_le _ _
    _ ≤ (‖u-v‖ + L * ‖v‖) +
        (|g| * ‖j-k‖ + |g-h| * ‖k‖ + L * |h| * ‖k‖) :=
      add_le_add (hpair u v) hsecond
    _ = _ := by ring

/-- The exact same-initial derivative-formula comparison, including every
retained-tail forcing term. Coefficient L1 is genuine; both outer derivative
L1 facts are derived before integral subtraction. The target may be the
actual spatial CLM space, but physical coefficient bounds are not inferred
here from unspecified density data. -/
theorem weighted_frozenGainLossDerivativeFormula_sub_le
    {N M G H psi : ℝ → ℝ} {DN DM DG DH : ℝ → V}
    {a W K A B A0 B0 Delta Gamma t : ℝ} (Di : V)
    (ht : 0 ≤ t) (hW : 0 ≤ W) (hK : 0 ≤ K)
    (hA : 0 ≤ A) (hA0 : 0 ≤ A0) (hDelta : 0 ≤ Delta)
    (hNi : IntervalIntegrable N volume 0 t) (hMi : IntervalIntegrable M volume 0 t)
    (hGi : IntervalIntegrable G volume 0 t) (hHi : IntervalIntegrable H volume 0 t)
    (hDNi : IntervalIntegrable DN volume 0 t) (hDMi : IntervalIntegrable DM volume 0 t)
    (hDGi : IntervalIntegrable DG volume 0 t) (hDHi : IntervalIntegrable DH volume 0 t)
    (hN0 : ∀ s ∈ Icc 0 t, 0 ≤ N s) (hM0 : ∀ s ∈ Icc 0 t, 0 ≤ M s)
    (hpsi : Continuous psi) (hpsi0 : ∀ s ∈ Icc 0 t, 0 ≤ psi s)
    (hfreq : ∀ s ∈ Icc 0 t, |N s - M s| ≤ Delta * K)
    (hDfreq : ∀ s ∈ Icc 0 t, ‖DN s - DM s‖ ≤ Gamma * K)
    (hDM : ∀ s ∈ Icc 0 t, ‖DM s‖ ≤ B * K)
    (hainit : W * |a| ≤ A0 * psi 0) (hDi : W * ‖Di‖ ≤ B0 * psi 0)
    (hG : ∀ s ∈ Icc 0 t, W * |G s| ≤ A ^ 2 * (psi s * K))
    (hH : ∀ s ∈ Icc 0 t, W * |H s| ≤ A ^ 2 * (psi s * K))
    (hGdiff : ∀ s ∈ Icc 0 t, W * |G s - H s| ≤ (2 * A * Delta) * (psi s * K))
    (hDH : ∀ s ∈ Icc 0 t, W * ‖DH s‖ ≤ (2 * A * B) * (psi s * K))
    (hDGdiff : ∀ s ∈ Icc 0 t,
      W * ‖DG s - DH s‖ ≤ (2 * A * Gamma + 2 * B * Delta) * (psi s * K)) :
    let En := fun s => Real.exp (-(∫ r in s..t, N r))
    let Em := fun s => Real.exp (-(∫ r in s..t, M r))
    let Jn := fun s => ∫ r in s..t, DN r
    let Jm := fun s => ∫ r in s..t, DM r
    let Rn := En 0 • Di - (En 0 * a) • Jn 0 +
      ∫ s in (0 : ℝ)..t, En s • DG s - (En s * G s) • Jn s
    let Rm := Em 0 • Di - (Em 0 * a) • Jm 0 +
      ∫ s in (0 : ℝ)..t, Em s • DH s - (Em s * H s) • Jm s
    W * ‖Rn - Rm‖ ≤
      Gamma * (A0 * (t * psi 0 * K) +
        2 * A * (∫ s in (0 : ℝ)..t, psi s * K) +
        A ^ 2 * (∫ s in (0 : ℝ)..t, (t-s) * psi s * K ^ 2)) +
      Delta * (B0 * (t * psi 0 * K) + A0 * B * (t ^ 2 * psi 0 * K ^ 2) +
        2 * B * (∫ s in (0 : ℝ)..t, psi s * K) +
        4 * A * B * (∫ s in (0 : ℝ)..t, (t-s) * psi s * K ^ 2) +
        A ^ 2 * B * (∫ s in (0 : ℝ)..t, (t-s) ^ 2 * psi s * K ^ 3)) := by
  intro En Em Jn Jm Rn Rm
  have hEnc : ContinuousOn En (uIcc 0 t) := (continuousOn_vector_tail hNi).neg.rexp
  have hEmc : ContinuousOn Em (uIcc 0 t) := (continuousOn_vector_tail hMi).neg.rexp
  have hJnc : ContinuousOn Jn (uIcc 0 t) := continuousOn_vector_tail hDNi
  have hJmc : ContinuousOn Jm (uIcc 0 t) := continuousOn_vector_tail hDMi
  have hFni : IntervalIntegrable (fun s => En s • DG s - (En s * G s) • Jn s) volume 0 t :=
    (hDGi.continuousOn_smul hEnc).sub ((hGi.continuousOn_mul hEnc).smul_continuousOn hJnc)
  have hFmi : IntervalIntegrable (fun s => Em s • DH s - (Em s * H s) • Jm s) volume 0 t :=
    (hDHi.continuousOn_smul hEmc).sub ((hHi.continuousOn_mul hEmc).smul_continuousOn hJmc)
  have hEn (s : ℝ) (hs : s ∈ Icc 0 t) : 0 ≤ En s ∧ En s ≤ 1 := by
    refine ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_)⟩
    exact integral_nonneg hs.2 (fun r hr => hN0 r ⟨hs.1.trans hr.1, hr.2⟩)
  have hEsub (s : ℝ) (hs : s ∈ Icc 0 t) : |En s - Em s| ≤ Delta * (t-s) * K := by
    have hi : IntervalIntegrable (fun r => |N r-M r|) volume s t :=
      (hNi.sub hMi).abs.mono_set (by
        rw [uIcc_of_le hs.2, uIcc_of_le ht]
        exact Icc_subset_Icc hs.1 le_rfl)
    refine (abs_attenuation_sub_le_integral_abs_sub ht hNi hMi hN0 hM0 hs).trans ?_
    calc
      _ ≤ ∫ r in s..t, Delta * K := integral_mono_on hs.2 hi intervalIntegrable_const
        (fun r hr => hfreq r ⟨hs.1.trans hr.1, hr.2⟩)
      _ = _ := by rw [intervalIntegral.integral_const]; simp only [smul_eq_mul]; ring
  have hJdiff (s : ℝ) (hs : s ∈ Icc 0 t) : ‖Jn s - Jm s‖ ≤ Gamma * (t-s) * K := by
    have hn := hDNi.mono_set (by
      rw [uIcc_of_le hs.2, uIcc_of_le ht]
      exact Icc_subset_Icc hs.1 le_rfl)
    have hm := hDMi.mono_set (by
      rw [uIcc_of_le hs.2, uIcc_of_le ht]
      exact Icc_subset_Icc hs.1 le_rfl)
    change ‖(∫ r in s..t, DN r) - ∫ r in s..t, DM r‖ ≤ _
    rw [← intervalIntegral.integral_sub hn hm]
    calc
      _ ≤ ∫ r in s..t, Gamma * K := intervalIntegral.norm_integral_le_of_norm_le hs.2
        (Eventually.of_forall fun r hr => hDfreq r ⟨hs.1.trans hr.1.le, hr.2⟩) intervalIntegrable_const
      _ = _ := by rw [intervalIntegral.integral_const]; simp only [smul_eq_mul]; ring
  have hJm (s : ℝ) (hs : s ∈ Icc 0 t) : ‖Jm s‖ ≤ B * (t-s) * K := by
    calc
      _ ≤ ∫ r in s..t, B * K := intervalIntegral.norm_integral_le_of_norm_le hs.2
        (Eventually.of_forall fun r hr => hDM r ⟨hs.1.trans hr.1.le, hr.2⟩) intervalIntegrable_const
      _ = _ := by rw [intervalIntegral.integral_const]; simp only [smul_eq_mul]; ring
  have hzero : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  have hinit :
      W * ‖(En 0 • Di - (En 0*a) • Jn 0) - (Em 0 • Di - (Em 0*a) • Jm 0)‖ ≤
      Gamma * A0 * (t * psi 0 * K) +
        Delta * (B0 * (t * psi 0 * K) + A0 * B * (t ^ 2 * psi 0 * K ^ 2)) := by
    have hL : 0 ≤ Delta * t * K := by positivity
    have hp0 := hpsi0 0 hzero
    have hraw := norm_attenuated_derivative_pair_sub_le
      (hEn 0 hzero).1 (hEn 0 hzero).2 (hEsub 0 hzero) a a Di Di (Jn 0) (Jm 0)
    simp only [sub_zero, sub_self, norm_zero, abs_zero, zero_mul, zero_add, add_zero] at hraw
    calc
      _ ≤ W * (Delta * t * K * ‖Di‖ + |a| * ‖Jn 0-Jm 0‖ + Delta * t * K * |a| * ‖Jm 0‖) :=
        mul_le_mul_of_nonneg_left hraw hW
      _ = (Delta * t * K) * (W * ‖Di‖) +
          (W * |a|) * ‖Jn 0-Jm 0‖ + (Delta * t * K) * ((W * |a|) * ‖Jm 0‖) := by ring
      _ ≤ (Delta * t * K) * (B0 * psi 0) +
          (A0 * psi 0) * (Gamma * t * K) +
          (Delta * t * K) * ((A0 * psi 0) * (B * t * K)) := by
        apply add_le_add
        · apply add_le_add
          · exact mul_le_mul_of_nonneg_left hDi hL
          · exact mul_le_mul hainit (by simpa only [sub_zero] using hJdiff 0 hzero)
              (norm_nonneg _) (mul_nonneg hA0 hp0)
        · apply mul_le_mul_of_nonneg_left _ hL
          exact mul_le_mul hainit (by simpa only [sub_zero] using hJm 0 hzero)
            (norm_nonneg _) (mul_nonneg hA0 hp0)
      _ = _ := by ring
  have hpoint (s : ℝ) (hs : s ∈ Icc 0 t) :
      W * ‖(En s • DG s - (En s*G s) • Jn s) - (Em s • DH s - (Em s*H s) • Jm s)‖ ≤
      Gamma * (2 * A * (psi s*K) + A ^ 2 * ((t-s)*psi s*K ^ 2)) +
        Delta * (2 * B * (psi s*K) + 4*A*B*((t-s)*psi s*K ^ 2) +
          A ^ 2*B*((t-s) ^ 2*psi s*K ^ 3)) := by
    have hp := hpsi0 s hs
    have hr : 0 ≤ t-s := sub_nonneg.mpr hs.2
    have hL : 0 ≤ Delta * (t-s) * K := by positivity
    have hraw := norm_attenuated_derivative_pair_sub_le
      (hEn s hs).1 (hEn s hs).2 (hEsub s hs) (G s) (H s) (DG s) (DH s) (Jn s) (Jm s)
    calc
      _ ≤ W * (‖DG s-DH s‖ + Delta*(t-s)*K*‖DH s‖ + |G s| * ‖Jn s-Jm s‖ +
          |G s-H s| * ‖Jm s‖ + Delta*(t-s)*K*|H s| * ‖Jm s‖) :=
        mul_le_mul_of_nonneg_left hraw hW
      _ = W*‖DG s-DH s‖ + (Delta*(t-s)*K)*(W*‖DH s‖) +
          (W*|G s|)*‖Jn s-Jm s‖ + (W*|G s-H s|)*‖Jm s‖ +
          (Delta*(t-s)*K)*((W*|H s|)*‖Jm s‖) := by ring
      _ ≤ (2*A*Gamma+2*B*Delta)*(psi s*K) + (Delta*(t-s)*K)*((2*A*B)*(psi s*K)) +
          (A ^ 2*(psi s*K))*(Gamma*(t-s)*K) +
          ((2*A*Delta)*(psi s*K))*(B*(t-s)*K) +
          (Delta*(t-s)*K)*((A ^ 2*(psi s*K))*(B*(t-s)*K)) := by
        apply add_le_add
        · apply add_le_add
          · apply add_le_add
            · exact add_le_add (hDGdiff s hs) (mul_le_mul_of_nonneg_left (hDH s hs) hL)
            · exact mul_le_mul (hG s hs) (hJdiff s hs) (norm_nonneg _) (by positivity)
          · exact mul_le_mul (hGdiff s hs) (hJm s hs) (norm_nonneg _) (by positivity)
        · apply mul_le_mul_of_nonneg_left _ hL
          exact mul_le_mul (hH s hs) (hJm s hs) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  let U := fun s : ℝ => psi s*K
  let P := fun s : ℝ => (t-s)*psi s*K ^ 2
  let Q := fun s : ℝ => (t-s) ^ 2*psi s*K ^ 3
  have hUi : IntervalIntegrable U volume 0 t := (hpsi.mul continuous_const).intervalIntegrable 0 t
  have hPi : IntervalIntegrable P volume 0 t :=
    (((continuous_const.sub continuous_id).mul hpsi).mul continuous_const).intervalIntegrable 0 t
  have hQi : IntervalIntegrable Q volume 0 t :=
    ((((continuous_const.sub continuous_id).pow 2).mul hpsi).mul continuous_const).intervalIntegrable 0 t
  have hM1 := (hUi.const_mul (2*A)).add (hPi.const_mul (A ^ 2))
  have hM2 := ((hUi.const_mul (2*B)).add (hPi.const_mul (4*A*B))).add (hQi.const_mul (A ^ 2*B))
  have hint := integral_mono_on ht ((hFni.sub hFmi).norm.const_mul W)
    ((hM1.const_mul Gamma).add (hM2.const_mul Delta)) hpoint
  have hrewrite : Rn-Rm =
      ((En 0 • Di - (En 0*a) • Jn 0) - (Em 0 • Di - (Em 0*a) • Jm 0)) +
      ∫ s in (0 : ℝ)..t, (En s • DG s - (En s*G s) • Jn s) -
        (Em s • DH s - (Em s*H s) • Jm s) := by
    rw [intervalIntegral.integral_sub hFni hFmi]
    dsimp only [Rn, Rm]
    abel
  rw [hrewrite]
  calc
    _ ≤ W * ‖(En 0 • Di - (En 0*a) • Jn 0) - (Em 0 • Di - (Em 0*a) • Jm 0)‖ +
        W * ‖∫ s in (0 : ℝ)..t, (En s • DG s - (En s*G s) • Jn s) -
          (Em s • DH s - (Em s*H s) • Jm s)‖ := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hW
    _ ≤ (Gamma * A0 * (t*psi 0*K) + Delta*(B0*(t*psi 0*K)+A0*B*(t ^ 2*psi 0*K ^ 2))) +
        W * (∫ s in (0 : ℝ)..t, ‖(En s • DG s - (En s*G s) • Jn s) -
          (Em s • DH s - (Em s*H s) • Jm s)‖) :=
      add_le_add hinit (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm ht) hW)
    _ ≤ (Gamma * A0 * (t*psi 0*K) + Delta*(B0*(t*psi 0*K)+A0*B*(t ^ 2*psi 0*K ^ 2))) +
        ∫ s in (0 : ℝ)..t, Gamma*(2*A*U s+A ^ 2*P s)+Delta*(2*B*U s+4*A*B*P s+A ^ 2*B*Q s) := by
      rw [← intervalIntegral.integral_const_mul]
      exact add_le_add le_rfl hint
    _ = _ := by
      rw [intervalIntegral.integral_add (hM1.const_mul Gamma) (hM2.const_mul Delta),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hUi.const_mul (2*A)) (hPi.const_mul (A ^ 2)),
        intervalIntegral.integral_add ((hUi.const_mul (2*B)).add (hPi.const_mul (4*A*B)))
          (hQi.const_mul (A ^ 2*B)),
        intervalIntegral.integral_add (hUi.const_mul (2*B)) (hPi.const_mul (4*A*B))]
      simp only [intervalIntegral.integral_const_mul]
      dsimp only [U, P, Q]
      ring

end

end Boltzmann.Kinetic
