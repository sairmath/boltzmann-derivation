module

public import Boltzmann.Molecule.Cutting.Section15QuantitativeCombination

/-!
# Section 15 trees: the (15.2') selection with up to two artificial roots

Source: arXiv:2408.07818v3, printed page 178, proof of Proposition 6.3
assuming Proposition 15.1, equations (15.2)--(15.5):

> "Moreover Definition 3.20 (1a) and (1c) also hold for `ℓ′ = ℓ` with slightly
> worse constants ..., as does Definition 3.20 (1b) if we artificially add a
> particle line in the sole component of `Mℓ` to `r(M)` (this increases `s`
> by 1, so we should replace `s = |H|` in (9.51) by `s + 1`). Therefore, by
> Proposition 9.7, we have (15.4) ... Finally, by optimizing between (15.4)
> and (15.5) we easily get (15.2)."

With `X = (υ/2)·#good + (d-1)·(s - #bad)` (`budget`), adding `j` artificial
root lines turns (9.51) into `C⁻¹ρ - j·(d-1) ≤ X`.  The paper adds `j = 1`;
the uniform route accepted by ROOT adds `j = max(0, 2 - κ) ≤ 2` artificial
roots in every case and needs the same optimization with `j ≤ 2`.  This module
proves, symbolically for every `r, κ ≥ 0`, `0 ≤ υ ≤ 1` and `d ≥ 2`,

  `2υ/5 + (υ/(20d))·(r + κ) ≤ max (r - 2(d-1)) (υ/2 + (d-1)κ)`,

hence the same with `j(d-1)`, `j ≤ 2`, in place of `2(d-1)`.  The `j = 1`
statement is the existing `strong_le_max_caseTwo`; it is re-derived here from
the general one.  Budget monotonicity in `#good` and `#bad` is added for the
ledger consumers.

Arithmetic only.  No cut, word, molecule or integral is used, and nothing
here asserts (15.4), (15.5), Proposition 9.7, 15.1 or 6.3.  In particular the
operation sequences whose ledgers satisfy these bounds are not constructed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTree

open Boltzmann.Molecule.Section15Quantitative

/-! ## Budget monotonicity -/

/-- More good molecules do not decrease the budget. -/
theorem budget_mono_good {upsilon : ℝ} {d good good' s bad : ℕ} (hupsilon : 0 ≤ upsilon)
    (hgood : good ≤ good') :
    budget upsilon d good s bad ≤ budget upsilon d good' s bad := by
  have hg : (good : ℝ) ≤ good' := by exact_mod_cast hgood
  unfold budget
  nlinarith

/-- Fewer bad molecules do not decrease the budget. -/
theorem budget_anti_bad {upsilon : ℝ} {d good s bad bad' : ℕ} (hd : 1 ≤ d)
    (hbad : bad' ≤ bad) :
    budget upsilon d good s bad ≤ budget upsilon d good s bad' := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hb : (bad' : ℝ) ≤ bad := by exact_mod_cast hbad
  unfold budget
  nlinarith

/-- Both monotonicities at once. -/
theorem budget_le_budget {upsilon : ℝ} {d good good' s bad bad' : ℕ} (hd : 1 ≤ d)
    (hupsilon : 0 ≤ upsilon) (hgood : good ≤ good') (hbad : bad' ≤ bad) :
    budget upsilon d good s bad ≤ budget upsilon d good' s bad' :=
  (budget_mono_good hupsilon hgood).trans (budget_anti_bad hd hbad)

/-! ## (15.4) with `j` artificial roots -/

/-- **(15.4) with `j` artificial roots.**  Proposition 9.7 applied after adding
`j` artificial root lines, so that `s` becomes `s + j`, gives the ledger of
the unchanged `s` up to `-j·(d-1)`. -/
theorem budget_ge_artificialRoots_ninetySeven {upsilon C rho : ℝ} {d s good bad j : ℕ}
    (shifted : C⁻¹ * rho ≤
      upsilon / 2 * (good : ℝ) + ((d : ℝ) - 1) * ((s : ℝ) + (j : ℝ) - (bad : ℝ))) :
    C⁻¹ * rho - (j : ℝ) * ((d : ℝ) - 1) ≤ budget upsilon d good s bad := by
  unfold budget
  nlinarith

/-! ## The optimization with two artificial roots -/

/-- **The `j = 2` optimization, on a real `r ≥ 0`.**  For `0 ≤ υ ≤ 1`, `d ≥ 2`,
`r, κ ≥ 0` and `α = υ/(20d)`:
`2υ/5 + α(r + κ) ≤ max (r - 2(d-1)) (υ/2 + (d-1)κ)`.

If `r ≤ 2d`, then `αr ≤ υ/10` and `ακ ≤ (d-1)κ` give the second entry.
If `r > 2d` and `(d-1-α)κ ≥ αr - υ/10`, the second entry again dominates.
Otherwise `(d-1-α)·ακ < α(αr) ≤ (d-1-α)·P` with
`P = r - 2(d-1) - 2υ/5 - αr ≥ (r - 2d)(1-α) + 3/2`, so `ακ ≤ P`, which is the
first entry. -/
theorem strong_le_max_twoRoots_real {upsilon r kappa : ℝ} {d : ℕ}
    (hd : 2 ≤ d) (hupsilon : 0 ≤ upsilon) (hupsilon1 : upsilon ≤ 1)
    (hr : 0 ≤ r) (hkappa : 0 ≤ kappa) :
    2 * upsilon / 5 + strongCoefficient upsilon d * (r + kappa) ≤
      max (r - 2 * ((d : ℝ) - 1)) (upsilon / 2 + ((d : ℝ) - 1) * kappa) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have ha0 : 0 ≤ strongCoefficient upsilon d := strongCoefficient_nonneg hupsilon
  have ha1 : strongCoefficient upsilon d ≤ 1 / 40 := strongCoefficient_le hd hupsilon1
  have ha20 : 20 * (d : ℝ) * strongCoefficient upsilon d = upsilon :=
    twenty_mul_strongCoefficient (by omega)
  set a := strongCoefficient upsilon d with ha
  by_cases hsmall : r ≤ 2 * (d : ℝ)
  · apply le_max_of_le_right
    have h1 : a * r ≤ upsilon / 10 := by nlinarith
    have h2 : a * kappa ≤ ((d : ℝ) - 1) * kappa := by nlinarith
    nlinarith
  · have hlarge : 2 * (d : ℝ) < r := lt_of_not_ge hsmall
    by_cases hsplit : a * r - upsilon / 10 ≤ ((d : ℝ) - 1 - a) * kappa
    · apply le_max_of_le_right
      nlinarith
    · apply le_max_of_le_left
      have hlt : ((d : ℝ) - 1 - a) * kappa < a * r - upsilon / 10 := lt_of_not_ge hsplit
      have hpos : (0 : ℝ) < (d : ℝ) - 1 - a := by linarith
      -- the first entry minus the left side, before `ακ` is subtracted
      have hP : (r - 2 * (d : ℝ)) * (1 - a) + 3 / 2 ≤
          r - 2 * ((d : ℝ) - 1) - 2 * upsilon / 5 - a * r := by
        nlinarith
      have hq : 0 ≤ ((d : ℝ) - 1 - a) * (1 - a) - a * a := by nlinarith
      have hdecomp : ((d : ℝ) - 1 - a) * ((r - 2 * (d : ℝ)) * (1 - a) + 3 / 2) - a * a * r =
          (r - 2 * (d : ℝ)) * (((d : ℝ) - 1 - a) * (1 - a) - a * a) +
            (3 / 2 * ((d : ℝ) - 1 - a) - a * (2 * (d : ℝ) * a)) := by ring
      have hfirst : 0 ≤ (r - 2 * (d : ℝ)) * (((d : ℝ) - 1 - a) * (1 - a) - a * a) :=
        mul_nonneg (by linarith) hq
      have hsecond : 0 ≤ 3 / 2 * ((d : ℝ) - 1 - a) - a * (2 * (d : ℝ) * a) := by
        have hda : 2 * (d : ℝ) * a = upsilon / 10 := by linarith
        rw [hda]
        nlinarith
      have hpoly : a * a * r ≤
          ((d : ℝ) - 1 - a) * (r - 2 * ((d : ℝ) - 1) - 2 * upsilon / 5 - a * r) := by
        have hmono := mul_le_mul_of_nonneg_left hP hpos.le
        nlinarith
      have hak : ((d : ℝ) - 1 - a) * (a * kappa) ≤
          ((d : ℝ) - 1 - a) * (r - 2 * ((d : ℝ) - 1) - 2 * upsilon / 5 - a * r) := by
        calc ((d : ℝ) - 1 - a) * (a * kappa) = a * (((d : ℝ) - 1 - a) * kappa) := by ring
          _ ≤ a * (a * r - upsilon / 10) := mul_le_mul_of_nonneg_left hlt.le ha0
          _ ≤ a * a * r := by nlinarith
          _ ≤ _ := hpoly
      have hkey := le_of_mul_le_mul_left hak hpos
      nlinarith

/-- **The `j = 2` optimization**, in the form of `strong_le_max_caseTwo`:
(15.2') is below the larger of the two printed lower bounds when two
artificial roots are added. -/
theorem strong_le_max_twoRoots {upsilon C rho kappa : ℝ} {d : ℕ}
    (hd : 2 ≤ d) (hupsilon : 0 ≤ upsilon) (hupsilon1 : upsilon ≤ 1)
    (hrho : 0 ≤ C⁻¹ * rho) (hkappa : 0 ≤ kappa) :
    2 * upsilon / 5 + strongCoefficient upsilon d * (C⁻¹ * rho + kappa) ≤
      max (C⁻¹ * rho - 2 * ((d : ℝ) - 1)) (upsilon / 2 + ((d : ℝ) - 1) * kappa) :=
  strong_le_max_twoRoots_real hd hupsilon hupsilon1 hrho hkappa

/-- **Any `j ≤ 2` artificial roots.**  Fewer artificial roots only raise the
first printed lower bound. -/
theorem strong_le_max_artificialRoots {upsilon C rho kappa : ℝ} {d j : ℕ}
    (hd : 2 ≤ d) (hj : j ≤ 2) (hupsilon : 0 ≤ upsilon) (hupsilon1 : upsilon ≤ 1)
    (hrho : 0 ≤ C⁻¹ * rho) (hkappa : 0 ≤ kappa) :
    2 * upsilon / 5 + strongCoefficient upsilon d * (C⁻¹ * rho + kappa) ≤
      max (C⁻¹ * rho - (j : ℝ) * ((d : ℝ) - 1)) (upsilon / 2 + ((d : ℝ) - 1) * kappa) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hj' : (j : ℝ) ≤ 2 := by exact_mod_cast hj
  have hfirst : C⁻¹ * rho - 2 * ((d : ℝ) - 1) ≤ C⁻¹ * rho - (j : ℝ) * ((d : ℝ) - 1) := by
    nlinarith
  exact (strong_le_max_twoRoots hd hupsilon hupsilon1 hrho hkappa).trans
    (max_le_max hfirst le_rfl)

/-- **The `j = 1` twin**, the paper's single artificial root, re-derived from
the general `j ≤ 2` statement (it is the existing `strong_le_max_caseTwo`). -/
theorem strong_le_max_oneRoot {upsilon C rho kappa : ℝ} {d : ℕ}
    (hd : 2 ≤ d) (hupsilon : 0 ≤ upsilon) (hupsilon1 : upsilon ≤ 1)
    (hrho : 0 ≤ C⁻¹ * rho) (hkappa : 0 ≤ kappa) :
    2 * upsilon / 5 + strongCoefficient upsilon d * (C⁻¹ * rho + kappa) ≤
      max (C⁻¹ * rho - ((d : ℝ) - 1)) (upsilon / 2 + ((d : ℝ) - 1) * kappa) := by
  have h := strong_le_max_artificialRoots (j := 1) hd (by norm_num) hupsilon hupsilon1 hrho hkappa
  simpa only [Nat.cast_one, one_mul] using h

/-! ## Consuming the selection -/

/-- **(15.2') from the selected whole sequence.**  For fixed `ρ` and `κ` the
proof uses ONE sequence: the one whose printed lower bound is the larger.
Every sub-case of that sequence has a ledger `X` at least that maximum, so
(15.2') holds for `X`.  No good or bad count of the other sequence is used. -/
theorem strong_of_le_max {upsilon C rho kappa X : ℝ} {d j : ℕ}
    (hd : 2 ≤ d) (hj : j ≤ 2) (hupsilon : 0 ≤ upsilon) (hupsilon1 : upsilon ≤ 1)
    (hrho : 0 ≤ C⁻¹ * rho) (hkappa : 0 ≤ kappa)
    (selected : max (C⁻¹ * rho - (j : ℝ) * ((d : ℝ) - 1))
      (upsilon / 2 + ((d : ℝ) - 1) * kappa) ≤ X) :
    2 * upsilon / 5 + strongCoefficient upsilon d * (C⁻¹ * rho + kappa) ≤ X :=
  (strong_le_max_artificialRoots hd hj hupsilon hupsilon1 hrho hkappa).trans selected

/-- The two possible selections, each read off its own printed bound: if the
artificial-root sequence is selected its bound is the maximum, otherwise the
DOWN sequence's bound is. -/
theorem max_eq_of_selection {first second : ℝ} :
    (second ≤ first → max first second = first) ∧ (first < second → max first second = second) :=
  ⟨fun h => max_eq_left h, fun h => max_eq_right h.le⟩

end Boltzmann.Estimates.Section15QuantitativeTree
