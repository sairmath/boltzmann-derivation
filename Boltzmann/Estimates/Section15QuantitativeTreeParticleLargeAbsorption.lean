module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Section 15 tree, file 12: the particle-large absorption (pure ℝ)

Locked source: arXiv:2408.07818v3, printed page 178 ("the powers of
`τ^{Λℓ/10}` coming from time integration will provide enough gain") and
equation (1.32) (`Λℓ = Aℓ^{10d}`, `A_L = |log ε|`).

The time factor of the class rate is kept symbolic: `x` stands for the
per-atom factor `C·Δ^{1/9}` (`Δ = t_fin/L`), assumed `≤ 1/2` once `L` is
large.  For a particle-large class with `m` atoms, root number `s ≤ Aℓ` and
`Λℓ ≤ 2m + s` (the size certificate), half of the time factor pays a
constant `ε`-deficit `c₀ + α·s` and a `|log ε|^{C*(1 + s)}` count loss:

  `x^{m/2} ≤ ε^{c₀ + α s} · |log ε|^{−C*(1 + s)}`.

Every hypothesis is explicit; the only largeness condition is
`c₀ + α + C* ≤ Aℓ`, which holds once `|log ε| ≥ c₀ + α + C* + 1` since
`A_L ≤ Aℓ` and `A_L` is the floor of `|log ε|`.

Proof: `Λ ≥ A^{20}` gives `m ≥ 12A³`; with `ℓ = |log ε| ≤ 2A` and
`log ℓ ≤ ℓ`, the exponent `(c₀ + αs)ℓ + C*(1 + s) log ℓ` is at most
`2A(c₀ + C*) + 2A²(α + C*) ≤ 3A³ ≤ m/4 ≤ (m/2) log 2`.

Nonclaims: no class rate, time integration or choice of constants is made
here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTreeParticleLarge

/-- **The particle-large absorption.**  For `0 < x ≤ 1/2`, `Λ ≤ 2m + s`,
`Λ = A^{10d}`, `s ≤ A`, `A ≥ 2`, `d ≥ 2`, `0 < ε < 1`, `|log ε| ≤ 2A`,
nonnegative `c₀, α, C*` with `c₀ + α + C* ≤ A`:
`x^{m/2} ≤ ε^{c₀ + α s} · |log ε|^{−C*(1 + s)}`. -/
def ParticleLargeAbsorption : Prop :=
  ∀ (x epsilon c0 alpha cStar : ℝ) (m s A Lambda d : ℕ),
    0 < x → x ≤ 1 / 2 →
      Lambda ≤ 2 * m + s → Lambda = A ^ (10 * d) → s ≤ A → 2 ≤ A → 2 ≤ d →
      0 < epsilon → epsilon < 1 → |Real.log epsilon| ≤ 2 * (A : ℝ) →
      0 ≤ c0 → 0 ≤ alpha → 0 ≤ cStar → c0 + alpha + cStar ≤ (A : ℝ) →
      x ^ ((m : ℝ) / 2) ≤
        epsilon ^ (c0 + alpha * (s : ℝ)) * |Real.log epsilon| ^ (-(cStar * (1 + (s : ℝ))))

/-- The size certificate with `Λ = A^{10d}`, `d ≥ 2`, `s ≤ A` and `A ≥ 2`
gives `m ≥ 12 A³`. -/
theorem twelve_mul_cube_le {m s A Lambda d : ℕ} (size : Lambda ≤ 2 * m + s)
    (lambdaEq : Lambda = A ^ (10 * d)) (rootCap : s ≤ A) (aTwo : 2 ≤ A) (dimension : 2 ≤ d) :
    12 * A ^ 3 ≤ m := by
  have powLe : A ^ 20 ≤ Lambda := by
    rw [lambdaEq]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have bigPow : 25 * A ^ 3 ≤ A ^ 20 := by
    have split : A ^ 20 = A ^ 17 * A ^ 3 := by rw [← pow_add]
    have large : 25 ≤ A ^ 17 := le_trans (by norm_num) (Nat.pow_le_pow_left aTwo 17)
    rw [split]
    exact Nat.mul_le_mul_right _ large
  have cubeGe : A ≤ A ^ 3 := by
    calc A = A ^ 1 := (pow_one A).symm
      _ ≤ A ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

/-- The exponent budget: `(c₀ + αs)ℓ + C*(1 + s) log ℓ ≤ (m/2) log 2` for
`0 < ℓ ≤ 2A`. -/
theorem exponent_budget {c0 alpha cStar ell : ℝ} {m s A : ℕ} (mBig : 12 * A ^ 3 ≤ m)
    (rootCap : s ≤ A) (aTwo : 2 ≤ A) (ellPos : 0 < ell) (ellCap : ell ≤ 2 * (A : ℝ))
    (c0Nonneg : 0 ≤ c0) (alphaNonneg : 0 ≤ alpha) (cStarNonneg : 0 ≤ cStar)
    (threshold : c0 + alpha + cStar ≤ (A : ℝ)) :
    (c0 + alpha * (s : ℝ)) * ell + cStar * (1 + (s : ℝ)) * Real.log ell ≤
      (m : ℝ) / 2 * Real.log 2 := by
  have mReal : 12 * (A : ℝ) ^ 3 ≤ (m : ℝ) := by exact_mod_cast mBig
  have aReal : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast aTwo
  have sReal : (s : ℝ) ≤ (A : ℝ) := by exact_mod_cast rootCap
  have sNonneg : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have aNonneg : (0 : ℝ) ≤ (A : ℝ) := by linarith
  have logEll : Real.log ell ≤ 2 * (A : ℝ) := by
    have := Real.log_le_sub_one_of_pos ellPos
    linarith
  -- the `ε`-term
  have term1 : (c0 + alpha * (s : ℝ)) * ell ≤ (c0 + alpha * (A : ℝ)) * (2 * (A : ℝ)) := by
    have coefLe : c0 + alpha * (s : ℝ) ≤ c0 + alpha * (A : ℝ) := by
      have := mul_le_mul_of_nonneg_left sReal alphaNonneg
      linarith
    have coefNonneg : 0 ≤ c0 + alpha * (s : ℝ) := by positivity
    calc (c0 + alpha * (s : ℝ)) * ell ≤ (c0 + alpha * (s : ℝ)) * (2 * (A : ℝ)) :=
          mul_le_mul_of_nonneg_left ellCap coefNonneg
      _ ≤ (c0 + alpha * (A : ℝ)) * (2 * (A : ℝ)) :=
          mul_le_mul_of_nonneg_right coefLe (by linarith)
  -- the `|log ε|`-term
  have term2 : cStar * (1 + (s : ℝ)) * Real.log ell ≤ cStar * (1 + (A : ℝ)) * (2 * (A : ℝ)) := by
    have coef : 0 ≤ cStar * (1 + (s : ℝ)) := by positivity
    have coefLe : cStar * (1 + (s : ℝ)) ≤ cStar * (1 + (A : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ cStarNonneg
      linarith
    rcases le_or_gt (Real.log ell) 0 with nonpos | pos
    · have negative : cStar * (1 + (s : ℝ)) * Real.log ell ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos coef nonpos
      have positive : 0 ≤ cStar * (1 + (A : ℝ)) * (2 * (A : ℝ)) := by positivity
      linarith
    · calc cStar * (1 + (s : ℝ)) * Real.log ell ≤ cStar * (1 + (A : ℝ)) * Real.log ell :=
            mul_le_mul_of_nonneg_right coefLe pos.le
        _ ≤ cStar * (1 + (A : ℝ)) * (2 * (A : ℝ)) :=
            mul_le_mul_of_nonneg_left logEll (by positivity)
  -- the budget `≤ 3A³`
  have budget : (c0 + alpha * (A : ℝ)) * (2 * (A : ℝ)) + cStar * (1 + (A : ℝ)) * (2 * (A : ℝ)) ≤
      3 * (A : ℝ) ^ 3 := by
    have k1 : c0 + cStar ≤ (A : ℝ) := by linarith
    have k2 : alpha + cStar ≤ (A : ℝ) := by linarith
    have e1 : 2 * (A : ℝ) * (c0 + cStar) ≤ 2 * (A : ℝ) * (A : ℝ) :=
      mul_le_mul_of_nonneg_left k1 (by linarith)
    have e2 : 2 * (A : ℝ) ^ 2 * (alpha + cStar) ≤ 2 * (A : ℝ) ^ 2 * (A : ℝ) :=
      mul_le_mul_of_nonneg_left k2 (by positivity)
    have e3 : (A : ℝ) ^ 2 * 2 ≤ (A : ℝ) ^ 2 * (A : ℝ) :=
      mul_le_mul_of_nonneg_left aReal (by positivity)
    have expand : (c0 + alpha * (A : ℝ)) * (2 * (A : ℝ)) + cStar * (1 + (A : ℝ)) * (2 * (A : ℝ)) =
        2 * (A : ℝ) * (c0 + cStar) + 2 * (A : ℝ) ^ 2 * (alpha + cStar) := by ring
    have square : 2 * (A : ℝ) * (A : ℝ) = (A : ℝ) ^ 2 * 2 := by ring
    have cube : 2 * (A : ℝ) ^ 2 * (A : ℝ) = 2 * (A : ℝ) ^ 3 := by ring
    have cube' : (A : ℝ) ^ 2 * (A : ℝ) = (A : ℝ) ^ 3 := by ring
    rw [expand]
    linarith
  -- `3A³ ≤ m/4 ≤ (m/2) log 2`
  have half : 3 * (A : ℝ) ^ 3 ≤ (m : ℝ) / 2 * Real.log 2 := by
    have log2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at this
      linarith
    have scaled := mul_le_mul_of_nonneg_left log2 (by positivity : (0 : ℝ) ≤ (m : ℝ) / 2)
    linarith
  linarith

/-- **The particle-large absorption** is proved. -/
theorem particleLargeAbsorption : ParticleLargeAbsorption := by
  intro x epsilon c0 alpha cStar m s A Lambda d xPos xHalf size lambdaEq rootCap aTwo dimension
    epsPos epsOne logCap c0Nonneg alphaNonneg cStarNonneg threshold
  have mBig := twelve_mul_cube_le size lambdaEq rootCap aTwo dimension
  have logNeg : Real.log epsilon < 0 := Real.log_neg epsPos epsOne
  have ellEq : |Real.log epsilon| = -Real.log epsilon := abs_of_neg logNeg
  have ellPos : 0 < |Real.log epsilon| := by
    rw [ellEq]
    linarith
  have key := exponent_budget mBig rootCap aTwo ellPos logCap c0Nonneg alphaNonneg cStarNonneg
    threshold
  -- the left side: `x^{m/2} ≤ (1/2)^{m/2} = exp(−(m/2) log 2)`
  have lhs : x ^ ((m : ℝ) / 2) ≤ Real.exp (-((m : ℝ) / 2 * Real.log 2)) := by
    have step : x ^ ((m : ℝ) / 2) ≤ (1 / 2 : ℝ) ^ ((m : ℝ) / 2) :=
      Real.rpow_le_rpow xPos.le xHalf (by positivity)
    have value : (1 / 2 : ℝ) ^ ((m : ℝ) / 2) = Real.exp (-((m : ℝ) / 2 * Real.log 2)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2), one_div, Real.log_inv]
      ring_nf
    exact step.trans value.le
  -- the right side as one exponential
  have rhs : epsilon ^ (c0 + alpha * (s : ℝ)) * |Real.log epsilon| ^ (-(cStar * (1 + (s : ℝ)))) =
      Real.exp (Real.log epsilon * (c0 + alpha * (s : ℝ)) +
        Real.log |Real.log epsilon| * (-(cStar * (1 + (s : ℝ))))) := by
    rw [Real.rpow_def_of_pos epsPos, Real.rpow_def_of_pos ellPos, ← Real.exp_add]
  rw [rhs]
  refine lhs.trans (Real.exp_le_exp.mpr ?_)
  have rearranged : Real.log epsilon * (c0 + alpha * (s : ℝ)) +
      Real.log |Real.log epsilon| * (-(cStar * (1 + (s : ℝ)))) =
      -((c0 + alpha * (s : ℝ)) * |Real.log epsilon| +
        cStar * (1 + (s : ℝ)) * Real.log |Real.log epsilon|) := by
    rw [ellEq]
    ring
  rw [rearranged]
  exact neg_le_neg key

end Boltzmann.Estimates.Section15QuantitativeTreeParticleLarge
