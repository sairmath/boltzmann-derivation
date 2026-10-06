module

public import Boltzmann.Molecule.Section10.InitialLinkReplacementFamily
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Remark 10.2: the logarithmic bound for the full candidate family

Locked source: arXiv:2408.07818v3, printed page 96. The position-independent
family already has the proved bound `n^(2*n)`. Under `n <= rho <= L^C` and
`L >= 1`, its cardinality is at most `L^(2*C*rho)`. Taking `L = |log epsilon|`
gives the printed form with an explicit constant. The size hypotheses are
kept explicit; this module does not assert Proposition 7.2.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10

noncomputable section

/-- The count for the entire allowed candidate family is uniform in
positions and bounded by a power linear in the support-size cap. -/
theorem initialLinkReplacement_card_le_rpow
    {V : Type*} [Fintype V] (scale constant rho : ℝ)
    (scaleLarge : 1 ≤ scale) (constantNonnegative : 0 ≤ constant)
    (sizeBound : (Fintype.card V : ℝ) ≤ rho)
    (rhoBound : rho ≤ scale ^ constant) :
    (Fintype.card (InitialLinkReplacement V) : ℝ) ≤
      scale ^ (2 * constant * rho) := by
  have count : (Fintype.card (InitialLinkReplacement V) : ℝ) ≤
      (Fintype.card V : ℝ) ^ (2 * Fintype.card V) := by
    exact_mod_cast InitialLinkReplacement.card_le_pow (V := V)
  calc
    (Fintype.card (InitialLinkReplacement V) : ℝ) ≤
        (Fintype.card V : ℝ) ^ (2 * Fintype.card V) := count
    _ ≤ (scale ^ constant) ^ (2 * Fintype.card V) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (sizeBound.trans rhoBound) _
    _ = scale ^ (constant * (2 * Fintype.card V : ℕ)) :=
      (Real.rpow_mul_natCast (zero_le_one.trans scaleLarge) constant _).symm
    _ ≤ scale ^ (2 * constant * rho) := by
      apply Real.rpow_le_rpow_of_exponent_le scaleLarge
      push_cast
      nlinarith

/-- Remark 10.2 on exactly the original support labels, including empty
support. No ordering or position-dependent word occurs in the family. -/
theorem initialLinkReplacement_card_le_log
    (H0 : Finset ℕ) (epsilon constant rho : ℝ)
    (logLarge : 1 ≤ |Real.log epsilon|) (constantNonnegative : 0 ≤ constant)
    (sizeBound : (H0.card : ℝ) ≤ rho)
    (rhoBound : rho ≤ |Real.log epsilon| ^ constant) :
    (Fintype.card (InitialLinkReplacement ↥H0) : ℝ) ≤
      |Real.log epsilon| ^ (2 * constant * rho) := by
  apply initialLinkReplacement_card_le_rpow _ _ _ logLarge constantNonnegative
  · simpa only [Fintype.card_coe] using sizeBound
  · exact rhoBound

end
end Boltzmann.Molecule.Section10
