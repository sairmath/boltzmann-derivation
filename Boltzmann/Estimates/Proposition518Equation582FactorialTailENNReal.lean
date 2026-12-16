module

public import Boltzmann.Estimates.Proposition518Equation582FactorialTail
public import Boltzmann.Statistical.GrandCanonicalFixedCardinality

/-!
# ENNReal domain bridge for the factorial tail in equation (5.82)

The scalar tail occurring on printed page 56 in equation (5.82) was first
formalized as a real-valued series.  This module gives the corresponding
`ℝ≥0∞` series with the same literal real cutoff

`3 * initialLinkUpsilon d * k <= m`

on its natural summation index.  Each summand uses the public grand-canonical
`inverseFactorial` and `ENNReal.ofReal` of the paper's real half-power.  For
nonnegative epsilon, the representation theorem proves that this literal
ENNReal series is exactly `ENNReal.ofReal` of the existing real series.  The
corrected uniform nonempty estimate is then transported across that explicit
domain bridge without changing its quantifier order or exponent.

This module proves only a scalar domain equivalence and its nonempty
consequence.  It does not connect the equation-(5.80) cardinality slices to
this tail, identify an equation-(5.79) integrand, prove a sum--integral
interchange or measurability statement, repair (5.81), or combine this tail
with the fixed-cardinality partition-function cancellation.  It constructs
no `H₁`, cutoff identification, or `f_A(0) = f₀` bridge.  The empty-carrier
remainder is not absorbed, and no forest, cumulant, Proposition 5.18,
zero-time rate, or common smallness threshold is proved.  In particular,
this is not a proof of printed equation (5.82) as a whole.
-/

@[expose] public section

namespace Boltzmann.Estimates

open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false

/-- The literal equation-(5.82) factorial tail represented in `ℝ≥0∞`. -/
noncomputable def equation582FactorialTailENNReal
    (d k : ℕ) (epsilon : ℝ) : ℝ≥0∞ :=
  ∑' m : {m : ℕ //
      3 * Boltzmann.Molecule.initialLinkUpsilon d * (k : ℝ) ≤ (m : ℝ)},
    Boltzmann.Statistical.inverseFactorial m.1 *
      ENNReal.ofReal (epsilon ^ ((m.1 : ℝ) / 2))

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

private theorem rpow_half_factorial_summable
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon) :
    Summable (fun m : ℕ ↦
      epsilon ^ ((m : ℝ) / 2) / (m.factorial : ℝ)) := by
  have hs := Real.summable_pow_div_factorial (Real.sqrt epsilon)
  simpa only [epsilon_rpow_half_natCast_eq_sqrt_pow hepsilon] using hs

private theorem inverseFactorial_mul_ofReal_rpow_eq
    (epsilon : ℝ) (m : ℕ) :
    Boltzmann.Statistical.inverseFactorial m *
        ENNReal.ofReal (epsilon ^ ((m : ℝ) / 2)) =
      ENNReal.ofReal
        (epsilon ^ ((m : ℝ) / 2) / (m.factorial : ℝ)) := by
  rw [ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < (m.factorial : ℝ))]
  rw [ENNReal.ofReal_natCast]
  simp only [Boltzmann.Statistical.inverseFactorial, div_eq_mul_inv]
  ac_rfl

/-- For nonnegative epsilon, the literal ENNReal tail is exactly `ofReal` of
the already frozen real tail. -/
theorem equation582FactorialTailENNReal_eq_ofReal
    (d k : ℕ) {epsilon : ℝ} (hepsilon : 0 ≤ epsilon) :
    equation582FactorialTailENNReal d k epsilon =
      ENNReal.ofReal (equation582FactorialTail d k epsilon) := by
  let p : ℕ → Prop := fun m ↦
    3 * Boltzmann.Molecule.initialLinkUpsilon d * (k : ℝ) ≤ (m : ℝ)
  have hsFull := rpow_half_factorial_summable hepsilon
  have hs : Summable (fun m : {m : ℕ // p m} ↦
      epsilon ^ ((m.1 : ℝ) / 2) / (m.1.factorial : ℝ)) := by
    simpa [Function.comp_def] using hsFull.subtype p
  have hnonneg : ∀ m : {m : ℕ // p m},
      0 ≤ epsilon ^ ((m.1 : ℝ) / 2) / (m.1.factorial : ℝ) := by
    intro m
    exact div_nonneg (Real.rpow_nonneg hepsilon _) (by positivity)
  unfold equation582FactorialTailENNReal equation582FactorialTail
  change (∑' m : {m : ℕ // p m},
      Boltzmann.Statistical.inverseFactorial m.1 *
        ENNReal.ofReal (epsilon ^ ((m.1 : ℝ) / 2))) = _
  calc
    (∑' m : {m : ℕ // p m},
        Boltzmann.Statistical.inverseFactorial m.1 *
          ENNReal.ofReal (epsilon ^ ((m.1 : ℝ) / 2))) =
        ∑' m : {m : ℕ // p m},
          ENNReal.ofReal
            (epsilon ^ ((m.1 : ℝ) / 2) / (m.1.factorial : ℝ)) := by
      apply tsum_congr
      intro m
      exact inverseFactorial_mul_ofReal_rpow_eq epsilon m.1
    _ = ENNReal.ofReal
          (∑' m : {m : ℕ // p m},
            epsilon ^ ((m.1 : ℝ) / 2) / (m.1.factorial : ℝ)) :=
      (ENNReal.ofReal_tsum_of_nonneg hnonneg hs).symm

/-- The corrected nonempty real-tail threshold transported exactly to
`ℝ≥0∞`.  The dimension precedes the threshold; epsilon and `k >= 1` follow it.
-/
theorem exists_pos_equation582FactorialTailENNReal_le_of_nonempty
    (d : ℕ) :
    ∃ epsilon₀ : ℝ, 0 < epsilon₀ ∧
      ∀ {epsilon : ℝ}, 0 < epsilon → epsilon ≤ epsilon₀ →
        ∀ {k : ℕ}, 1 ≤ k →
          equation582FactorialTailENNReal d k epsilon ≤
            ENNReal.ofReal
              (epsilon ^
                (Boltzmann.Molecule.initialLinkUpsilon d * (k : ℝ))) := by
  obtain ⟨epsilon₀, hepsilon₀, htail⟩ :=
    exists_pos_equation582FactorialTail_le_epsilon_rpow_of_nonempty d
  refine ⟨epsilon₀, hepsilon₀, ?_⟩
  intro epsilon hepsilon hepsilonThreshold k hk
  rw [equation582FactorialTailENNReal_eq_ofReal d k hepsilon.le]
  exact ENNReal.ofReal_le_ofReal (htail hepsilon hepsilonThreshold hk)

end

end Boltzmann.Estimates
