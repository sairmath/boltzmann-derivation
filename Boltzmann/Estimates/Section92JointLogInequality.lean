module

public import Mathlib.Tactic

/-!
# The per-leaf joint logarithmic inequality of (9.80)–(9.81)

Locked arXiv:2408.07818v3, (9.73), (9.78)–(9.81) and (9.85) (printed pp. 89–90),
with the count bound (9.54).

Per word leaf the logarithmic losses of the actual estimate are: the
Proposition 9.8 factor `|log ε|^(K98 (ρ + a))` with `a` the atoms outside the
normal `{3}` molecules, the Proposition 9.9 velocity-set factor and the local
factors of the non-normal-`{3}` molecules, the deleted atoms and the empty
ends (exponents `KY z`, `Klocal n`), and a case logarithm `Kcase ρ`. Once
(9.54) bounds each count by `c (good + ρ)` the whole exponent is at most
`K (ρ + good)` with the explicit
`K = K98 + Kcase + c (K98 + KY + Klocal)`, the input shape of
`Section92WholeRateNumericAbsorption.exists_whole_rate_numeric_absorption`.

Nonclaims: scalar arithmetic only; the counts and their (9.54) bounds are the
caller's (the (9.54) chain's `Eq954LeafCountBound`).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92JointLogInequality

/-- The explicit joint logarithmic constant. -/
def jointLogConstant (K98 KY Klocal Kcase : ℝ) (c : ℕ) : ℝ :=
  K98 + Kcase + (c : ℝ) * (K98 + KY + Klocal)

theorem jointLogConstant_nonnegative (K98 KY Klocal Kcase : ℝ) (c : ℕ)
    (h98 : 0 ≤ K98) (hY : 0 ≤ KY) (hlocal : 0 ≤ Klocal) (hcase : 0 ≤ Kcase) :
    0 ≤ jointLogConstant K98 KY Klocal Kcase c := by
  unfold jointLogConstant
  have : 0 ≤ (c : ℝ) * (K98 + KY + Klocal) := by positivity
  linarith

/-- **The per-leaf joint logarithmic inequality.** -/
theorem joint_log_inequality (K98 KY Klocal Kcase : ℝ)
    (h98 : 0 ≤ K98) (hY : 0 ≤ KY) (hlocal : 0 ≤ Klocal) (hcase : 0 ≤ Kcase)
    (c good rho a z n : ℕ)
    (ha : a ≤ c * (good + rho)) (hz : z ≤ c * (good + rho)) (hn : n ≤ c * (good + rho)) :
    K98 * ((rho : ℝ) + (a : ℝ)) + KY * (z : ℝ) + Klocal * (n : ℝ) + Kcase * (rho : ℝ) ≤
      jointLogConstant K98 KY Klocal Kcase c * ((rho : ℝ) + (good : ℝ)) := by
  have ha' : (a : ℝ) ≤ (c : ℝ) * ((good : ℝ) + (rho : ℝ)) := by exact_mod_cast ha
  have hz' : (z : ℝ) ≤ (c : ℝ) * ((good : ℝ) + (rho : ℝ)) := by exact_mod_cast hz
  have hn' : (n : ℝ) ≤ (c : ℝ) * ((good : ℝ) + (rho : ℝ)) := by exact_mod_cast hn
  have goodNonnegative : (0 : ℝ) ≤ good := Nat.cast_nonneg good
  have rhoNonnegative : (0 : ℝ) ≤ rho := Nat.cast_nonneg rho
  have t98 := mul_le_mul_of_nonneg_left ha' h98
  have tY := mul_le_mul_of_nonneg_left hz' hY
  have tlocal := mul_le_mul_of_nonneg_left hn' hlocal
  have extra : Kcase * (rho : ℝ) ≤ Kcase * ((rho : ℝ) + (good : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hcase
  have base : K98 * (rho : ℝ) ≤ K98 * ((rho : ℝ) + (good : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) h98
  unfold jointLogConstant
  nlinarith [t98, tY, tlocal, extra, base]

/-- The same inequality from the summed (9.54) form `a + z + n ≤ 3 c (good + ρ)`,
with one coefficient `Kmax` for the three counts. -/
theorem joint_log_inequality_of_total (K98 Kmax Kcase : ℝ)
    (h98 : 0 ≤ K98) (hmax : 0 ≤ Kmax) (hcase : 0 ≤ Kcase) (c good rho a z n : ℕ)
    (total : a + z + n ≤ 3 * c * (good + rho)) :
    K98 * (rho : ℝ) + Kmax * ((a : ℝ) + (z : ℝ) + (n : ℝ)) + Kcase * (rho : ℝ) ≤
      (K98 + Kcase + 3 * (c : ℝ) * Kmax) * ((rho : ℝ) + (good : ℝ)) := by
  have total' : (a : ℝ) + (z : ℝ) + (n : ℝ) ≤ 3 * (c : ℝ) * ((good : ℝ) + (rho : ℝ)) := by
    exact_mod_cast total
  have goodNonnegative : (0 : ℝ) ≤ good := Nat.cast_nonneg good
  have rhoNonnegative : (0 : ℝ) ≤ rho := Nat.cast_nonneg rho
  have tmax := mul_le_mul_of_nonneg_left total' hmax
  have extra : Kcase * (rho : ℝ) ≤ Kcase * ((rho : ℝ) + (good : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hcase
  have base : K98 * (rho : ℝ) ≤ K98 * ((rho : ℝ) + (good : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) h98
  nlinarith [tmax, extra, base]

end Boltzmann.Estimates.Section92JointLogInequality
