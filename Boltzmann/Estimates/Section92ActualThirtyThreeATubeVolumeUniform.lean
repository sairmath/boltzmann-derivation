module

public import Boltzmann.Estimates.Section92ActualThirtyThreeATubeVolume
public import Boltzmann.Molecule.Cutting.Good

/-!
# Uniform logarithmic form of the {33A} tube volume

Locked arXiv:2408.07818v3, Proposition 9.3(1), printed pages 78--79,
estimate (9.25) for the {33A} case, with the fixed-constant convention on
printed page 14.

At the support speed cap `R = |log ε|^Cstar` the explicit coefficient of
`angularMeasure_contactEvent_le` is at most `tubeLogConstant d T * L^(p+2)`,
`L = |log ε|`, `p = (d+1) * max 0 Cstar`. Below the threshold
`tubeThreshold d T = exp (-(max 1 (tubeLogConstant d T)))`, fixed before ε,
this constant is absorbed into one further logarithm:

`∫⁻ θ, 1_(a,b)(t) 1_E(θ) exp(-γ‖v‖²) ∂angularMeasure d ≤ ofReal (ε^υ * L^(p+3))`

for every chart sign, legal bond, `0 < υ < 1/3`, `0 ≤ γ`, window `(a, b)`
and boundary `z₁, z₇`. The threshold and constant depend only on d and the
clock bound T (for the fold `T = max 1 ellHi * τ`), not on ε, υ, Cstar, γ
or the boundary. The cap is enlarged to `L^(max 0 Cstar) ≥ 1` by monotonicity
of the event, so every real Cstar is allowed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualThirtyThreeATubeVolume

open MeasureTheory Boltzmann.Molecule ActualNormalThreeAngularChart
open scoped ENNReal

noncomputable section

/-- The project's fixed exponent `υ = 3^(-d-1)` (Definition 9.4) lies in the
range `0 < υ < 1/3` of Proposition 9.3(1) in every positive dimension. -/
theorem upsilon_mem_paper_range {d : ℕ} (hd : 1 ≤ d) :
    0 < RawIncidence.upsilon d ∧ RawIncidence.upsilon d < 1 / 3 := by
  refine ⟨RawIncidence.upsilon_pos d, ?_⟩
  have nine : (9 : ℝ) ≤ 3 ^ (d + 1) := by
    calc
      (9 : ℝ) = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ (d + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [RawIncidence.upsilon_eq]
  calc
    ((3 : ℝ) ^ (d + 1))⁻¹ ≤ (9 : ℝ)⁻¹ := inv_anti₀ (by norm_num) nine
    _ < 1 / 3 := by norm_num

/-- The constant multiplying `(2R)^d N^2`; it depends on d and T only. -/
def tubeBaseConstant (d : ℕ) (T : ℝ) : ℝ :=
  sphereMass d * (2 * (2 * max 1 T) + 16 * (2 * max 1 T) + 8 * T) +
    2 * T * (sphereMass d * ((8 : ℝ) ^ (d - 1) + (2 * (3 + T)) ^ d)) +
    ((d : ℝ) * 2 * 2 ^ (d - 1) * (2 * T) + 2 * (2 * max 1 T) * sphereMass d +
      32 * ((d : ℝ) * 2 * 2 ^ (d - 1)) * (2 * max 1 T) +
      16 * ((d : ℝ) * 2 * 2 ^ (d - 1)) * T) +
    2 * T * (17 * ((d : ℝ) * 2 * 2 ^ (d - 1)) +
      sphereMass d * (2 * (3 + T) + (2 * (3 + T)) ^ (d - 1)))

/-- The constant in front of `|log ε|^(p+2)`. -/
def tubeLogConstant (d : ℕ) (T : ℝ) : ℝ :=
  tubeBaseConstant d T * 2 ^ d * (1 + 1 / Real.log 2) ^ 2

/-- The ε-threshold, fixed before ε from d and the clock bound only. -/
def tubeThreshold (d : ℕ) (T : ℝ) : ℝ :=
  Real.exp (-(max 1 (tubeLogConstant d T)))

theorem tubeBaseConstant_nonneg {d : ℕ} {T : ℝ} (hT : 0 ≤ T) : 0 ≤ tubeBaseConstant d T := by
  have hsigma := sphereMass_nonneg d
  unfold tubeBaseConstant
  positivity

theorem tubeCoefficient_le_base {d : ℕ} (hd : 2 ≤ d) {T R N : ℝ} (hT : 0 ≤ T)
    (hR : 1 ≤ 2 * R) (hN : 1 ≤ N) :
    tubeCoefficient d T R N ≤ tubeBaseConstant d T * ((2 * R) ^ d * N ^ 2) := by
  have hsigma := sphereMass_nonneg d
  have hkappa : 0 ≤ 2 * max 1 T := by positivity
  have hD : 0 ≤ (d : ℝ) * 2 * 2 ^ (d - 1) := by positivity
  have hQ : 0 ≤ 2 * (3 + T) := by positivity
  have hQd : 0 ≤ (2 * (3 + T)) ^ d := by positivity
  have hQd1 : 0 ≤ (2 * (3 + T)) ^ (d - 1) := by positivity
  have hE8 : 0 ≤ (8 : ℝ) ^ (d - 1) := by positivity
  have hy : 1 ≤ (2 * R) ^ (d - 1) := one_le_pow₀ hR
  have hpow : (2 * R) ^ d = 2 * R * (2 * R) ^ (d - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  unfold tubeCoefficient highPartnerCoefficient lowPartnerCoefficient highOutputCoefficient
    lowOutputCoefficient tubeBaseConstant
  rw [hpow, mul_pow (8 : ℝ) (2 * R) (d - 1)]
  generalize (2 * R) ^ (d - 1) = y at *
  generalize 2 * R = x at *
  generalize (2 * (3 + T)) ^ d = Qd at *
  generalize (2 * (3 + T)) ^ (d - 1) = Qd1 at *
  generalize 2 * (3 + T) = Q at *
  generalize (8 : ℝ) ^ (d - 1) = E8 at *
  generalize 2 * max 1 T = kappa at *
  generalize (d : ℝ) * 2 * 2 ^ (d - 1) = D at *
  generalize sphereMass d = sigma at *
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hN2 : 1 ≤ N ^ 2 := one_le_pow₀ hN
  have hNN : N ≤ N ^ 2 := by nlinarith
  have hxy : 1 ≤ x * y := one_le_mul_of_one_le_of_one_le hR hy
  have fxy : x * y ≤ x * y * N ^ 2 := le_mul_of_one_le_right (by positivity) hN2
  have fNxy : N * (x * y) ≤ x * y * N ^ 2 := by
    have := mul_le_mul_of_nonneg_left hNN (show 0 ≤ x * y by positivity)
    linarith
  have f1 : 1 ≤ x * y * N ^ 2 := one_le_mul_of_one_le_of_one_le hxy hN2
  have fy : y ≤ x * y * N ^ 2 := (le_mul_of_one_le_left hy0 hR).trans fxy
  have fx : x ≤ x * y * N ^ 2 := (le_mul_of_one_le_right hx0 hy).trans fxy
  have h1 := mul_le_mul_of_nonneg_left fxy (show 0 ≤ sigma * kappa by positivity)
  have h2 := mul_le_mul_of_nonneg_left fNxy (show 0 ≤ sigma * kappa by positivity)
  have h3 := mul_le_mul_of_nonneg_left fxy (show 0 ≤ sigma * T by positivity)
  have h4 := mul_le_mul_of_nonneg_left fxy (show 0 ≤ T * sigma * E8 by positivity)
  have h5 := mul_le_mul_of_nonneg_left f1 (show 0 ≤ T * sigma * Qd by positivity)
  have h6 := mul_le_mul_of_nonneg_left fxy (show 0 ≤ D * T by positivity)
  have h9 := mul_le_mul_of_nonneg_left fNxy (show 0 ≤ D * T by positivity)
  have h12 := mul_le_mul_of_nonneg_left fy (show 0 ≤ T * sigma * Q by positivity)
  have h13 := mul_le_mul_of_nonneg_left fx (show 0 ≤ T * sigma * Qd1 by positivity)
  linarith [h1, h2, h3, h4, h5, h6, h9, h12, h13]

theorem tubeCoefficient_le_log {d : ℕ} (hd : 2 ≤ d) {T : ℝ} (hT : 0 ≤ T) (Cstar : ℝ)
    {L : ℝ} (hL : 1 ≤ L) :
    tubeCoefficient d T (L ^ max 0 Cstar) (1 + L / Real.log 2) ≤
      tubeLogConstant d T * L ^ (((d : ℝ) + 1) * max 0 Cstar + 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL0 : 0 < L := by linarith
  have hR1 : 1 ≤ L ^ max 0 Cstar := Real.one_le_rpow hL (le_max_left 0 Cstar)
  have hN1 : 1 ≤ 1 + L / Real.log 2 :=
    le_add_of_nonneg_right (div_nonneg hL0.le hlog2.le)
  have base := tubeCoefficient_le_base hd hT (show 1 ≤ 2 * L ^ max 0 Cstar by linarith) hN1
  have hbase := tubeBaseConstant_nonneg (d := d) hT
  have powR : (2 * L ^ max 0 Cstar) ^ d ≤
      2 ^ d * L ^ (((d : ℝ) + 1) * max 0 Cstar) := by
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    apply Real.rpow_le_rpow_of_exponent_le hL
    have := le_max_left 0 Cstar
    nlinarith
  have Nle : 1 + L / Real.log 2 ≤ (1 + 1 / Real.log 2) * L := by
    have : L / Real.log 2 = 1 / Real.log 2 * L := by ring
    rw [this]
    linarith
  have Nsq : (1 + L / Real.log 2) ^ 2 ≤ ((1 + 1 / Real.log 2) * L) ^ 2 :=
    pow_le_pow_left₀ (by positivity) Nle 2
  calc
    _ ≤ tubeBaseConstant d T * ((2 * L ^ max 0 Cstar) ^ d * (1 + L / Real.log 2) ^ 2) := base
    _ ≤ tubeBaseConstant d T * ((2 ^ d * L ^ (((d : ℝ) + 1) * max 0 Cstar)) *
          ((1 + 1 / Real.log 2) * L) ^ 2) := by gcongr
    _ = tubeLogConstant d T * (L ^ (((d : ℝ) + 1) * max 0 Cstar) * L ^ (2 : ℝ)) := by
      rw [Real.rpow_two]
      unfold tubeLogConstant
      ring
    _ = _ := by rw [← Real.rpow_add hL0]

/-- The ε-threshold forces `max 1 K ≤ |log ε|` and `ε ≤ 1`. -/
theorem log_bound_of_le_tubeThreshold {d : ℕ} {T epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ tubeThreshold d T) :
    max 1 (tubeLogConstant d T) ≤ |Real.log epsilon| ∧ epsilon ≤ 1 := by
  have logarithm : Real.log epsilon ≤ -(max 1 (tubeLogConstant d T)) :=
    (Real.log_le_iff_le_exp he).mpr hsmall
  refine ⟨(by linarith : max 1 (tubeLogConstant d T) ≤ -Real.log epsilon).trans
    (neg_le_abs _), hsmall.trans ?_⟩
  unfold tubeThreshold
  exact Real.exp_le_one_iff.mpr (by linarith [le_max_left 1 (tubeLogConstant d T)])

/-- Absorption of the explicit coefficient at the support cap `|log ε|^Cstar`. -/
theorem tubeCoefficient_absorbed {d : ℕ} (hd : 2 ≤ d) {T : ℝ} (hT : 0 ≤ T) (Cstar : ℝ)
    {epsilon : ℝ} (he : 0 < epsilon) (hsmall : epsilon ≤ tubeThreshold d T) :
    tubeCoefficient d T (|Real.log epsilon| ^ max 0 Cstar)
        (1 + |Real.log epsilon| / Real.log 2) ≤
      |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3) := by
  obtain ⟨logBound, _⟩ := log_bound_of_le_tubeThreshold he hsmall
  have hL : 1 ≤ |Real.log epsilon| := (le_max_left _ _).trans logBound
  have hL0 : 0 < |Real.log epsilon| := by linarith
  calc
    _ ≤ tubeLogConstant d T * |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 2) :=
      tubeCoefficient_le_log hd hT Cstar hL
    _ ≤ |Real.log epsilon| * |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 2) :=
      mul_le_mul_of_nonneg_right ((le_max_right _ _).trans logBound)
        (Real.rpow_nonneg hL0.le _)
    _ = _ := by
      rw [show ((d : ℝ) + 1) * max 0 Cstar + 3 = ((d : ℝ) + 1) * max 0 Cstar + 2 + 1 by ring,
        Real.rpow_add_one hL0.ne']
      ring

/-- Uniform {33A} bound for any integrand `F ≤ B` supported in the contact
event with the support cap `|log ε|^Cstar`, on the product chart measure. -/
theorem lintegral_le_of_support_subset_contactEvent_log
    {d : ℕ} (hd : 2 ≤ d) (kind : AtomKind) (sign : ChartSign) (slot : BondSlot)
    (legal : slot.Legal kind) {T : ℝ} (hT : 0 ≤ T) (Cstar : ℝ)
    {epsilon : ℝ} (he : 0 < epsilon) (hsmall : epsilon ≤ tubeThreshold d T)
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 3) (z₁ z₇ : PhasePoint d)
    (F : AngularVariables d → ℝ≥0∞) (B : ℝ≥0∞) (bound : ∀ theta, F theta ≤ B)
    (support : ∀ theta, F theta ≠ 0 → theta ∈
      contactEvent kind sign slot epsilon upsilon T (|Real.log epsilon| ^ Cstar) z₁ z₇) :
    (∫⁻ theta, F theta ∂angularMeasure d) ≤
      B * ENNReal.ofReal (epsilon ^ upsilon *
        |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3)) := by
  obtain ⟨logBound, heOne⟩ := log_bound_of_le_tubeThreshold he hsmall
  have hL : 1 ≤ |Real.log epsilon| := (le_max_left _ _).trans logBound
  have radius : |Real.log epsilon| ^ Cstar ≤ |Real.log epsilon| ^ max 0 Cstar :=
    Real.rpow_le_rpow_of_exponent_le hL (le_max_right 0 Cstar)
  have explicit := lintegral_le_of_support_subset_contactEvent hd kind sign slot legal he heOne
    upsilon hupsilon T (|Real.log epsilon| ^ max 0 Cstar) hT
    (Real.rpow_nonneg (abs_nonneg _) _) z₁ z₇ F B bound fun theta nonzero =>
      contactEvent_mono_radius kind sign slot epsilon upsilon T radius z₁ z₇
        (support theta nonzero)
  exact explicit.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (tubeCoefficient_absorbed hd hT Cstar he hsmall)
      (Real.rpow_nonneg he.le _))) B)

/-- The same uniform bound on the iterated `∫ t ∫ ω ∫ v` form. -/
theorem iterated_lintegral_le_of_support_subset_contactEvent_log
    {d : ℕ} (hd : 2 ≤ d) (kind : AtomKind) (sign : ChartSign) (slot : BondSlot)
    (legal : slot.Legal kind) {T : ℝ} (hT : 0 ≤ T) (Cstar : ℝ)
    {epsilon : ℝ} (he : 0 < epsilon) (hsmall : epsilon ≤ tubeThreshold d T)
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 3) (z₁ z₇ : PhasePoint d)
    (F : AngularVariables d → ℝ≥0∞) (B : ℝ≥0∞) (bound : ∀ theta, F theta ≤ B)
    (support : ∀ theta, F theta ≠ 0 → theta ∈
      contactEvent kind sign slot epsilon upsilon T (|Real.log epsilon| ^ Cstar) z₁ z₇) :
    (∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
        F (time, (omega, velocity)) ∂volume ∂HardSphere.collisionSphereMeasure d) ≤
      B * ENNReal.ofReal (epsilon ^ upsilon *
        |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3)) := by
  obtain ⟨logBound, heOne⟩ := log_bound_of_le_tubeThreshold he hsmall
  have hL : 1 ≤ |Real.log epsilon| := (le_max_left _ _).trans logBound
  have radius : |Real.log epsilon| ^ Cstar ≤ |Real.log epsilon| ^ max 0 Cstar :=
    Real.rpow_le_rpow_of_exponent_le hL (le_max_right 0 Cstar)
  have explicit := iterated_lintegral_le_of_support_subset_contactEvent hd kind sign slot legal
    he heOne upsilon hupsilon T (|Real.log epsilon| ^ max 0 Cstar) hT
    (Real.rpow_nonneg (abs_nonneg _) _) z₁ z₇ F B bound fun theta nonzero =>
      contactEvent_mono_radius kind sign slot epsilon upsilon T radius z₁ z₇
        (support theta nonzero)
  exact explicit.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (tubeCoefficient_absorbed hd hT Cstar he hsmall)
      (Real.rpow_nonneg he.le _))) B)

/-- The literal chart integrand `1_(a,b)(t) · 1_E(θ) · exp(-γ‖v‖²)` at the
support cap `|log ε|^Cstar`: `c = 1`, `K = (d+1) max 0 Cstar + 3`. -/
theorem lintegral_window_contactEvent_gaussian_le_log
    {d : ℕ} (hd : 2 ≤ d) (kind : AtomKind) (sign : ChartSign) (slot : BondSlot)
    (legal : slot.Legal kind) {T : ℝ} (hT : 0 ≤ T) (Cstar : ℝ)
    {epsilon : ℝ} (he : 0 < epsilon) (hsmall : epsilon ≤ tubeThreshold d T)
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 3) (z₁ z₇ : PhasePoint d)
    (a b gamma : ℝ) (hgamma : 0 ≤ gamma) :
    (∫⁻ theta, (Set.Ioo a b).indicator 1 theta.1 *
        (contactEvent kind sign slot epsilon upsilon T (|Real.log epsilon| ^ Cstar)
          z₁ z₇).indicator 1 theta *
        ENNReal.ofReal (Real.exp (-gamma * ‖theta.2.2‖ ^ 2)) ∂angularMeasure d) ≤
      ENNReal.ofReal (epsilon ^ upsilon *
        |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3)) := by
  have bound : ∀ theta : AngularVariables d, (Set.Ioo a b).indicator 1 theta.1 *
      (contactEvent kind sign slot epsilon upsilon T (|Real.log epsilon| ^ Cstar)
        z₁ z₇).indicator 1 theta *
      ENNReal.ofReal (Real.exp (-gamma * ‖theta.2.2‖ ^ 2)) ≤ 1 := by
    intro theta
    have window : (Set.Ioo a b).indicator (1 : ℝ → ℝ≥0∞) theta.1 ≤ 1 := by
      by_cases inside : theta.1 ∈ Set.Ioo a b
      · rw [Set.indicator_of_mem inside, Pi.one_apply]
      · rw [Set.indicator_of_notMem inside]
        exact zero_le
    have event : (contactEvent kind sign slot epsilon upsilon T (|Real.log epsilon| ^ Cstar)
        z₁ z₇).indicator (1 : AngularVariables d → ℝ≥0∞) theta ≤ 1 := by
      by_cases inside : theta ∈
          contactEvent kind sign slot epsilon upsilon T (|Real.log epsilon| ^ Cstar) z₁ z₇
      · rw [Set.indicator_of_mem inside, Pi.one_apply]
      · rw [Set.indicator_of_notMem inside]
        exact zero_le
    have gaussian : ENNReal.ofReal (Real.exp (-gamma * ‖theta.2.2‖ ^ 2)) ≤ 1 :=
      ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr
        (by nlinarith [sq_nonneg ‖theta.2.2‖]))
    exact mul_le_one' (mul_le_one' window event) gaussian
  have support : ∀ theta : AngularVariables d, (Set.Ioo a b).indicator 1 theta.1 *
      (contactEvent kind sign slot epsilon upsilon T (|Real.log epsilon| ^ Cstar)
        z₁ z₇).indicator 1 theta *
      ENNReal.ofReal (Real.exp (-gamma * ‖theta.2.2‖ ^ 2)) ≠ 0 →
      theta ∈ contactEvent kind sign slot epsilon upsilon T (|Real.log epsilon| ^ Cstar)
        z₁ z₇ := by
    intro theta nonzero
    by_contra outside
    apply nonzero
    rw [Set.indicator_of_notMem outside, mul_zero, zero_mul]
  simpa only [one_mul] using lintegral_le_of_support_subset_contactEvent_log hd kind sign
    slot legal hT Cstar he hsmall upsilon hupsilon z₁ z₇ _ 1 bound support

end

end Boltzmann.Estimates.Section92ActualThirtyThreeATubeVolume
