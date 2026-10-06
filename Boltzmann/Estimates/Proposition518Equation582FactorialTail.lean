module

public import Boltzmann.Molecule.InitialLinkFactor
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The factorial tail occurring in equation (5.82)

On printed page 56, the last scalar estimate in equation (5.82) uses

```text
sum_{m >= 3 * upsilon * |H1|} epsilon^(m / 2) / m!
  <= epsilon^(upsilon * |H1|),
```

where `upsilon = 3^(-d-1)` is the constant from Definition 1.6(3), equation
(3.9), and equation (5.72).  The lower cutoff is real-valued although the
summation index is natural.  The definition below retains that literal
inequality as a subtype.  Its representation theorem gives the explicit
equivalent shift by the natural ceiling, rather than silently rounding the
paper cutoff.

The displayed estimate is false when `H1` is empty: the left side is then
`exp (sqrt epsilon)`, which is strictly greater than the right side `1` for
positive `epsilon`.  We record both this contradiction and the exact split
into the `m = 0` term plus the positive-index remainder.  For a nonempty
carrier, a corrected uniform statement is true.  Once `d` is fixed, one
positive threshold works for every later cardinality `k >= 1`; no cardinality
cap is required.

This module formalizes only the factorial tail occurring in (5.82).  It is not
a proof of printed equation (5.82), and the nonempty endpoint is explicitly a
corrected auxiliary statement.  In particular, this file does not repair the
local-mass inequality printed before (5.81); construct `H1`, the tail carrier,
or their cardinality bridges; prove equations (5.79)--(5.81), the normalization
by `Z`, tensor-density integrals, Fubini steps, signs, or Penrose factors; or
connect this scalar sum to the equation-(5.80) candidate.  The empty-carrier
remainder is retained and is not absorbed into (5.71).  No forest
reindexing, no-isolated-vertex or singleton case, Proposition 5.18,
zero-time correlation bound, or convergence rate is proved here.  Paper
parameters and any common smallness threshold remain to be supplied by later
callers.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Molecule

noncomputable section

set_option autoImplicit false

/-- The literal scalar factorial tail occurring in equation (5.82).

The natural summation index is represented by the subtype satisfying the
paper's real-valued lower cutoff.  Real exponentiation is used for `m / 2`.
-/
noncomputable def equation582FactorialTail (d k : ℕ) (epsilon : ℝ) : ℝ :=
  ∑' m : {m : ℕ // 3 * initialLinkUpsilon d * (k : ℝ) ≤ (m : ℝ)},
    epsilon ^ ((m.1 : ℝ) / 2) / (m.1.factorial : ℝ)

private def equation582LowerIndex (d k : ℕ) : ℕ :=
  ⌈3 * initialLinkUpsilon d * (k : ℝ)⌉₊

private def natAboveEquiv (N : ℕ) : ℕ ≃ {m : ℕ // N ≤ m} where
  toFun r := ⟨N + r, Nat.le_add_right N r⟩
  invFun m := m.1 - N
  left_inv r := by simp
  right_inv m := by
    apply Subtype.ext
    exact Nat.add_sub_of_le m.2

private theorem lowerIndex_le_iff (d k m : ℕ) :
    equation582LowerIndex d k ≤ m ↔
      3 * initialLinkUpsilon d * (k : ℝ) ≤ (m : ℝ) := by
  exact Nat.ceil_le

private def paperTailIndexEquiv (d k : ℕ) :
    ℕ ≃ {m : ℕ // 3 * initialLinkUpsilon d * (k : ℝ) ≤ (m : ℝ)} :=
  (natAboveEquiv (equation582LowerIndex d k)).trans
    (Equiv.subtypeEquiv (Equiv.refl ℕ) (fun m => lowerIndex_le_iff d k m))

private theorem epsilon_rpow_half_natCast_eq_sqrt_pow
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon) (m : ℕ) :
    epsilon ^ ((m : ℝ) / 2) = Real.sqrt epsilon ^ m := by
  calc
    epsilon ^ ((m : ℝ) / 2) = epsilon ^ ((1 / 2 : ℝ) * (m : ℝ)) := by
      congr 1
      ring
    _ = (epsilon ^ (1 / 2 : ℝ)) ^ (m : ℝ) := Real.rpow_mul hepsilon _ _
    _ = (epsilon ^ (1 / 2 : ℝ)) ^ m := Real.rpow_natCast _ _
    _ = Real.sqrt epsilon ^ m := by rw [Real.sqrt_eq_rpow]

/-- Exact representation of the literal real cutoff as a natural-ceiling
shift.  This is the explicit bridge between the source-facing subtype sum and
the implementation-oriented sequence used in the estimates below. -/
theorem equation582FactorialTail_eq_natCeilShifted
    (d k : ℕ) {epsilon : ℝ} (hepsilon : 0 ≤ epsilon) :
    equation582FactorialTail d k epsilon =
      ∑' r : ℕ,
        Real.sqrt epsilon ^
            (⌈3 * initialLinkUpsilon d * (k : ℝ)⌉₊ + r) /
          ((⌈3 * initialLinkUpsilon d * (k : ℝ)⌉₊ + r).factorial : ℝ) := by
  rw [equation582FactorialTail]
  rw [← (paperTailIndexEquiv d k).tsum_eq]
  apply tsum_congr
  intro r
  rw [epsilon_rpow_half_natCast_eq_sqrt_pow hepsilon]
  rfl

private theorem shifted_factorial_tail_le_two_mul_pow
    (N : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hxhalf : x ≤ 1 / 2) :
    (∑' r : ℕ, x ^ (N + r) / ((N + r).factorial : ℝ)) ≤ 2 * x ^ N := by
  have hxlt : x < 1 := lt_of_le_of_lt hxhalf (by norm_num)
  have hfactorial : Summable
      (fun r : ℕ => x ^ (N + r) / ((N + r).factorial : ℝ)) := by
    have h := (Real.summable_pow_div_factorial x).comp_injective
      (i := fun r : ℕ => N + r) (fun _ _ hEq => Nat.add_left_cancel hEq)
    simpa [Function.comp_def] using h
  have hgeo : Summable (fun r : ℕ => x ^ (N + r)) := by
    have h := (summable_geometric_of_lt_one hx0 hxlt).mul_left (x ^ N)
    simpa [pow_add] using h
  have hhalf : Summable (fun r : ℕ => (1 / 2 : ℝ) ^ r) := by
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  calc
    (∑' r : ℕ, x ^ (N + r) / ((N + r).factorial : ℝ)) ≤
        ∑' r : ℕ, x ^ (N + r) := by
      exact hfactorial.tsum_le_tsum (fun r =>
        div_le_self (pow_nonneg hx0 _)
          (by exact_mod_cast (Nat.factorial_pos (N + r)))) hgeo
    _ = x ^ N * ∑' r : ℕ, x ^ r := by
      simp_rw [pow_add]
      exact tsum_mul_left
    _ ≤ x ^ N * ∑' r : ℕ, (1 / 2 : ℝ) ^ r := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hx0 _)
      exact (summable_geometric_of_lt_one hx0 hxlt).tsum_le_tsum
        (fun r => pow_le_pow_left₀ hx0 hxhalf r) hhalf
    _ = 2 * x ^ N := by
      rw [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)]
      ring

/-- For an empty retained carrier the literal tail is the full exponential
series, not a quantity bounded by `epsilon ^ 0`. -/
theorem equation582FactorialTail_zero_eq_exp
    (d : ℕ) {epsilon : ℝ} (hepsilon : 0 ≤ epsilon) :
    equation582FactorialTail d 0 epsilon = Real.exp (Real.sqrt epsilon) := by
  rw [equation582FactorialTail_eq_natCeilShifted d 0 hepsilon]
  simp only [Nat.cast_zero, mul_zero, Nat.ceil_zero, zero_add]
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- Exact separation of the empty-carrier tail into its `m = 0` term and the
positive-index remainder that a future Proposition-5.18 repair must retain. -/
theorem equation582FactorialTail_zero_eq_one_add_remainder
    (d : ℕ) {epsilon : ℝ} (hepsilon : 0 ≤ epsilon) :
    equation582FactorialTail d 0 epsilon = 1 +
      ∑' r : ℕ,
        Real.sqrt epsilon ^ (1 + r) / ((1 + r).factorial : ℝ) := by
  rw [equation582FactorialTail_eq_natCeilShifted d 0 hepsilon]
  simp only [Nat.cast_zero, mul_zero, Nat.ceil_zero, zero_add]
  have hsum := Real.summable_pow_div_factorial (Real.sqrt epsilon)
  rw [hsum.tsum_eq_zero_add]
  norm_num
  apply tsum_congr
  intro r
  rw [Nat.add_comm]

/-- A simple quantitative bound on the remainder in the empty-carrier split.
It does not remove that remainder from the Proposition-5.18 expansion. -/
theorem equation582FactorialTail_zero_le_one_add_two_sqrt
    (d : ℕ) {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (hsqrtHalf : Real.sqrt epsilon ≤ 1 / 2) :
    equation582FactorialTail d 0 epsilon ≤ 1 + 2 * Real.sqrt epsilon := by
  rw [equation582FactorialTail_zero_eq_one_add_remainder d hepsilon]
  gcongr
  simpa using shifted_factorial_tail_le_two_mul_pow 1
    (Real.sqrt_nonneg epsilon) hsqrtHalf

/-- The scalar inequality printed after (5.82) fails in the empty-carrier
branch for every positive `epsilon`. -/
theorem not_equation582FactorialTail_zero_le_epsilon_rpow
    (d : ℕ) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ¬ equation582FactorialTail d 0 epsilon ≤
        epsilon ^ (initialLinkUpsilon d * (0 : ℝ)) := by
  rw [equation582FactorialTail_zero_eq_exp d hepsilon.le]
  simp only [mul_zero, Real.rpow_zero]
  exact not_le_of_gt (Real.one_lt_exp_iff.mpr (Real.sqrt_pos.2 hepsilon))

private theorem
    equation582FactorialTail_le_epsilon_rpow_of_nonempty_of_sqrt_bounds
    (d : ℕ) {k : ℕ} (hk : 1 ≤ k) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hsqrtHalf : Real.sqrt epsilon ≤ 1 / 2)
    (hupsilonSmall :
      2 * Real.sqrt epsilon ^ initialLinkUpsilon d ≤ 1) :
    equation582FactorialTail d k epsilon ≤
      epsilon ^ (initialLinkUpsilon d * (k : ℝ)) := by
  let x : ℝ := Real.sqrt epsilon
  let nu : ℝ := initialLinkUpsilon d
  let N : ℕ := equation582LowerIndex d k
  have hxpos : 0 < x := Real.sqrt_pos.2 hepsilon
  have hx0 : 0 ≤ x := hxpos.le
  have hxone : x ≤ 1 := hsqrtHalf.trans (by norm_num)
  have hnu : 0 < nu := initialLinkUpsilon_pos d
  have hkReal : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hcut : 3 * nu * (k : ℝ) ≤ (N : ℝ) := by
    exact Nat.le_ceil (3 * nu * (k : ℝ))
  have hpowCut : x ^ N ≤ x ^ (3 * nu * (k : ℝ)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hxpos hxone hcut
  have hnuLe : nu ≤ nu * (k : ℝ) := by nlinarith
  have hpowK : x ^ (nu * (k : ℝ)) ≤ x ^ nu :=
    Real.rpow_le_rpow_of_exponent_ge hxpos hxone hnuLe
  have hsmallK : 2 * x ^ (nu * (k : ℝ)) ≤ 1 := by
    calc
      2 * x ^ (nu * (k : ℝ)) ≤ 2 * x ^ nu := by nlinarith
      _ ≤ 1 := hupsilonSmall
  rw [equation582FactorialTail_eq_natCeilShifted d k hepsilon.le]
  change (∑' r : ℕ, x ^ (N + r) / ((N + r).factorial : ℝ)) ≤ _
  calc
    (∑' r : ℕ, x ^ (N + r) / ((N + r).factorial : ℝ)) ≤
        2 * x ^ N := shifted_factorial_tail_le_two_mul_pow N hx0 hsqrtHalf
    _ ≤ 2 * x ^ (3 * nu * (k : ℝ)) := by nlinarith
    _ = x ^ (2 * nu * (k : ℝ)) *
        (2 * x ^ (nu * (k : ℝ))) := by
      rw [show 3 * nu * (k : ℝ) =
        2 * nu * (k : ℝ) + nu * (k : ℝ) by ring]
      rw [Real.rpow_add hxpos]
      ring
    _ ≤ x ^ (2 * nu * (k : ℝ)) * 1 := by
      exact mul_le_mul_of_nonneg_left hsmallK (Real.rpow_nonneg hx0 _)
    _ = epsilon ^ (nu * (k : ℝ)) := by
      dsimp [x, nu]
      rw [mul_one, Real.sqrt_eq_rpow, ← Real.rpow_mul hepsilon.le]
      congr 1
      ring

private def equation582EpsilonThreshold (d : ℕ) : ℝ :=
  min (1 / 4) ((1 / 2 : ℝ) ^ (2 / initialLinkUpsilon d))

private theorem equation582EpsilonThreshold_pos (d : ℕ) :
    0 < equation582EpsilonThreshold d := by
  apply lt_min
  · norm_num
  · exact Real.rpow_pos_of_pos (by norm_num) _

/-- Corrected uniform estimate for the nonempty branch of the factorial tail
occurring in (5.82).

The dimension is fixed before the threshold.  Afterwards the estimate holds
for every positive `epsilon` below that threshold and every later natural
cardinality `k >= 1`.  The exponent is exactly the paper exponent
`upsilon * k`; no cardinality cap is assumed.
-/
theorem exists_pos_equation582FactorialTail_le_epsilon_rpow_of_nonempty
    (d : ℕ) :
    ∃ epsilon₀ : ℝ, 0 < epsilon₀ ∧
      ∀ {epsilon : ℝ}, 0 < epsilon → epsilon ≤ epsilon₀ →
        ∀ {k : ℕ}, 1 ≤ k →
          equation582FactorialTail d k epsilon ≤
            epsilon ^ (initialLinkUpsilon d * (k : ℝ)) := by
  refine ⟨equation582EpsilonThreshold d, equation582EpsilonThreshold_pos d, ?_⟩
  intro epsilon hepsilon hepsilonThreshold k hk
  have hquarter : epsilon ≤ (1 / 4 : ℝ) :=
    hepsilonThreshold.trans (min_le_left _ _)
  have hsqrtHalf : Real.sqrt epsilon ≤ (1 / 2 : ℝ) := by
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num [hquarter]
  let nu : ℝ := initialLinkUpsilon d
  have hnu : 0 < nu := initialLinkUpsilon_pos d
  have hsecond : epsilon ≤ (1 / 2 : ℝ) ^ (2 / nu) :=
    hepsilonThreshold.trans (min_le_right _ _)
  have hexponent : 0 ≤ nu / 2 := by positivity
  have hrpow : epsilon ^ (nu / 2) ≤
      ((1 / 2 : ℝ) ^ (2 / nu)) ^ (nu / 2) :=
    Real.rpow_le_rpow hepsilon.le hsecond hexponent
  have hpowerIdentity :
      ((1 / 2 : ℝ) ^ (2 / nu)) ^ (nu / 2) = 1 / 2 := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hnuNe : nu ≠ 0 := ne_of_gt hnu
    rw [show (2 / nu) * (nu / 2) = (1 : ℝ) by field_simp]
    rw [Real.rpow_one]
  have hsqrtPower : Real.sqrt epsilon ^ nu = epsilon ^ (nu / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hepsilon.le]
    congr 1
    ring
  apply
    equation582FactorialTail_le_epsilon_rpow_of_nonempty_of_sqrt_bounds
      d hk hepsilon hsqrtHalf
  change 2 * Real.sqrt epsilon ^ nu ≤ 1
  rw [hsqrtPower]
  calc
    2 * epsilon ^ (nu / 2) ≤
        2 * (((1 / 2 : ℝ) ^ (2 / nu)) ^ (nu / 2)) := by nlinarith
    _ = 1 := by rw [hpowerIdentity]; norm_num

end

end Boltzmann.Estimates
