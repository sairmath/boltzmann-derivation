module

public import Mathlib

/-!
# Section 15: the good/bad budget (15.2) from its two cases

Source: arXiv:2408.07818v3, printed page 178, proof of Proposition 6.3
assuming Proposition 15.1, equations (15.2)--(15.5).

Write `X = (υ/2)·#good + (d-1)·(s - #bad)` for the left side of (15.2), with
`υ = 3^(-d-1)`.  Case 1 of the proof gives (15.3); Case 2 gives both (15.4) and
(15.5).  What "the same proof of Proposition 6.2" consumes is a lower bound
with constant term `2υ/5 > υ/3` and positive multiples of `ρ` and `κ`: in Part 5
on printed page 90 the constant `2υ/5` comes from `X ≥ υ/2`, which holds because
`X` lies in `(υ/2)ℤ` and is positive, interpolated with the `ρ` term.  The case
inequalities (15.3)--(15.5) give such a bound directly:

  `X ≥ 2υ/5 + (υ/(20d))·(C13⁻¹·ρ + κ)`.                         (15.2')

The printed (15.2), with right side `(100 d² C13*)^(-1)·(1 + ρ + κ)`, is not
used.  With the SAME constant on both sides its `ρ` coefficient is not reached
by optimizing (15.4) against (15.5) once `d ≥ 5`: at `κ = 0` and
`ρ = (d-1)·C13` the better of the two is `υ/2` (from (15.5); (15.4) gives
`0`), which is below `(d-1)/(100 d²)`.  If the final constant is re-chosen
after the Proposition 9.7 constant `C₀`, e.g. `Ĉ13 ≥ max(C₀, C₀/(5dυ))`,
(15.2') implies the printed form with `Ĉ13`; that constant adaptation is not
formalized here.  Any positive coefficient suffices downstream, so (15.2') is
the form used.  This module proves the three case inequalities from their
printed ingredients and (15.2') from them.

(15.4) and (15.5) come from two DIFFERENT operation sequences.  Their good and
bad counts are never mixed: for fixed `ρ` and `κ` one takes the sequence whose
printed lower bound is larger, and (15.2') follows for every sub-case of that
one sequence (`strong_le_max_caseTwo`).

It is arithmetic only.  The ingredients -- Proposition 9.7 on `M_<ℓ` and on
`M` with one artificial root line, Proposition 15.1 on `M_ℓ`, and the DOWN
bad-count bound `#bad(M_<ℓ) ≤ s - κ` -- are explicit hypotheses to be supplied
by their producers.  Nothing here constructs an operation sequence, a cut, or a
molecule, and nothing here asserts Proposition 6.3.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section15Quantitative

/-- The left side of (15.2) and of (9.51): `(υ/2)·#good + (d-1)·(s - #bad)`. -/
noncomputable def budget (upsilon : ℝ) (d good s bad : ℕ) : ℝ :=
  upsilon / 2 * (good : ℝ) + ((d : ℝ) - 1) * ((s : ℝ) - (bad : ℝ))

/-- The explicit coefficient `υ/(20d)` of (15.2'). -/
noncomputable def strongCoefficient (upsilon : ℝ) (d : ℕ) : ℝ :=
  upsilon / (20 * (d : ℝ))

theorem strongCoefficient_nonneg {upsilon : ℝ} {d : ℕ} (hupsilon : 0 ≤ upsilon) :
    0 ≤ strongCoefficient upsilon d := by
  unfold strongCoefficient
  positivity

theorem strongCoefficient_le {upsilon : ℝ} {d : ℕ} (hd : 2 ≤ d)
    (hupsilon1 : upsilon ≤ 1) : strongCoefficient upsilon d ≤ 1 / 40 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold strongCoefficient
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem twenty_mul_strongCoefficient {upsilon : ℝ} {d : ℕ} (hd : 1 ≤ d) :
    20 * (d : ℝ) * strongCoefficient upsilon d = upsilon := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  unfold strongCoefficient
  field_simp

/-- Scalar identity only: lowering `s` and `#bad` by one each, with `#good`
fixed, leaves the budget unchanged.  It is the arithmetic of the paper's
removal of a root line that is an empty end of `M` and not in `r(M_(ℓ-1))`.
The actual removal is a separate obligation: the removed end must not carry
an initial gain or link (an empty end can be both good and bad by
Definition 9.4), and the source, `ρ` and `κ` must be shown to be preserved. -/
theorem budget_removeEmptyEnd (upsilon : ℝ) (d good s bad : ℕ) (hs : 1 ≤ s)
    (hbad : 1 ≤ bad) :
    budget upsilon d good (s - 1) (bad - 1) = budget upsilon d good s bad := by
  unfold budget
  rw [Nat.cast_sub hs, Nat.cast_sub hbad]
  push_cast
  ring

/-- Equation (15.3), Case 1.  `M_ℓ` and `M_<ℓ` are disconnected; `M_<ℓ` has
`s - κ` root lines.  The lower part is cut by Proposition 9.7 and the top
component by Proposition 15.1. -/
theorem budget_ge_caseOne {upsilon C rho : ℝ}
    {d s kappa goodLow badLow goodTop badTop : ℕ}
    (lower : C⁻¹ * rho ≤
      upsilon / 2 * (goodLow : ℝ) +
        ((d : ℝ) - 1) * ((s : ℝ) - (kappa : ℝ) - (badLow : ℝ)))
    (top : upsilon / 2 ≤ upsilon / 2 * (goodTop : ℝ) - (d : ℝ) * (badTop : ℝ)) :
    ((d : ℝ) - 1) * (kappa : ℝ) + upsilon / 2 + C⁻¹ * rho ≤
      budget upsilon d (goodLow + goodTop) s (badLow + badTop) := by
  have hbad : (0 : ℝ) ≤ (badTop : ℝ) := Nat.cast_nonneg _
  unfold budget
  push_cast
  linarith

/-- Equation (15.4), Case 2, first alternative: Proposition 9.7 applied to `M`
after artificially adding one root line, so `s` becomes `s + 1`. -/
theorem budget_ge_caseTwo_ninetySeven {upsilon C rho : ℝ} {d s good bad : ℕ}
    (shifted : C⁻¹ * rho ≤
      upsilon / 2 * (good : ℝ) + ((d : ℝ) - 1) * ((s : ℝ) + 1 - (bad : ℝ))) :
    C⁻¹ * rho - ((d : ℝ) - 1) ≤ budget upsilon d good s bad := by
  unfold budget
  linarith

/-- Equation (15.5), Case 2, second alternative: cut `M_ℓ` as free and by
Proposition 15.1, then cut `M_<ℓ` by DOWN, which produces at most `s - κ` bad
molecules. -/
theorem budget_ge_caseTwo_down {upsilon : ℝ}
    {d s kappa goodLow badLow goodTop badTop : ℕ}
    (hd : 1 ≤ d) (hupsilon : 0 ≤ upsilon)
    (top : upsilon / 2 ≤ upsilon / 2 * (goodTop : ℝ) - (d : ℝ) * (badTop : ℝ))
    (down : badLow + kappa ≤ s) :
    upsilon / 2 + ((d : ℝ) - 1) * (kappa : ℝ) ≤
      budget upsilon d (goodLow + goodTop) s (badLow + badTop) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdown : (badLow : ℝ) + kappa ≤ s := by exact_mod_cast down
  have hprod : 0 ≤ ((d : ℝ) - 1) * ((s : ℝ) - badLow - kappa) :=
    mul_nonneg (by linarith) (by linarith)
  have hgood : 0 ≤ upsilon / 2 * (goodLow : ℝ) :=
    mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have hbad : (0 : ℝ) ≤ (badTop : ℝ) := Nat.cast_nonneg _
  unfold budget
  push_cast
  nlinarith

/-- (15.2') from Case 1. -/
theorem strong_of_caseOne {upsilon C rho kappa X : ℝ} {d : ℕ}
    (hd : 2 ≤ d) (hupsilon : 0 ≤ upsilon) (hupsilon1 : upsilon ≤ 1)
    (hrho : 0 ≤ C⁻¹ * rho) (hkappa : 0 ≤ kappa)
    (caseOne : ((d : ℝ) - 1) * kappa + upsilon / 2 + C⁻¹ * rho ≤ X) :
    2 * upsilon / 5 + strongCoefficient upsilon d * (C⁻¹ * rho + kappa) ≤ X := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have ha0 := strongCoefficient_nonneg (d := d) hupsilon
  have ha1 := strongCoefficient_le hd hupsilon1
  have hr : strongCoefficient upsilon d * (C⁻¹ * rho) ≤ C⁻¹ * rho := by nlinarith
  have hk : strongCoefficient upsilon d * kappa ≤ ((d : ℝ) - 1) * kappa := by nlinarith
  nlinarith

/-- (15.2') from Case 2.  Both hypotheses bound the same ledger `X`: in the
proof `X` is the ledger of the ONE selected sequence, whose printed lower bound
is the larger of (15.4) and (15.5), so it satisfies both (see
`strong_le_max_caseTwo`). -/
theorem strong_of_caseTwo {upsilon C rho kappa X : ℝ} {d : ℕ}
    (hd : 2 ≤ d) (hupsilon : 0 ≤ upsilon) (hupsilon1 : upsilon ≤ 1)
    (hrho : 0 ≤ C⁻¹ * rho) (hkappa : 0 ≤ kappa)
    (ninetySeven : C⁻¹ * rho - ((d : ℝ) - 1) ≤ X)
    (down : upsilon / 2 + ((d : ℝ) - 1) * kappa ≤ X) :
    2 * upsilon / 5 + strongCoefficient upsilon d * (C⁻¹ * rho + kappa) ≤ X := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have ha0 := strongCoefficient_nonneg (d := d) hupsilon
  have ha1 := strongCoefficient_le hd hupsilon1
  have ha20 := twenty_mul_strongCoefficient (upsilon := upsilon) (d := d) (by omega)
  have hk : strongCoefficient upsilon d * kappa ≤ ((d : ℝ) - 1) / 2 * kappa := by
    nlinarith
  by_cases hbig : 2 * ((d : ℝ) - 1 + upsilon / 2) ≤ C⁻¹ * rho
  · have hr : strongCoefficient upsilon d * (C⁻¹ * rho) ≤ C⁻¹ * rho / 4 := by
      nlinarith
    nlinarith
  · have hsmall : C⁻¹ * rho < 2 * ((d : ℝ) - 1 + upsilon / 2) := not_le.mp hbig
    have hr : strongCoefficient upsilon d * (C⁻¹ * rho) ≤ upsilon / 10 := by
      have hstep : strongCoefficient upsilon d * (C⁻¹ * rho) ≤
          strongCoefficient upsilon d * (2 * ((d : ℝ) - 1 + upsilon / 2)) :=
        mul_le_mul_of_nonneg_left hsmall.le ha0
      nlinarith
    nlinarith

/-- Selection form of Case 2: (15.2') is below the larger of the two printed
lower bounds (15.4) and (15.5).  For fixed `ρ` and `κ` the proof cuts with the
sequence attaining this maximum, so every sub-case of that single sequence
satisfies (15.2'). -/
theorem strong_le_max_caseTwo {upsilon C rho kappa : ℝ} {d : ℕ}
    (hd : 2 ≤ d) (hupsilon : 0 ≤ upsilon) (hupsilon1 : upsilon ≤ 1)
    (hrho : 0 ≤ C⁻¹ * rho) (hkappa : 0 ≤ kappa) :
    2 * upsilon / 5 + strongCoefficient upsilon d * (C⁻¹ * rho + kappa) ≤
      max (C⁻¹ * rho - ((d : ℝ) - 1)) (upsilon / 2 + ((d : ℝ) - 1) * kappa) :=
  strong_of_caseTwo hd hupsilon hupsilon1 hrho hkappa (le_max_left _ _) (le_max_right _ _)

/-- The constant term of (15.2') clears the target `υ/3 = 3^(-d-2)` of (6.5). -/
theorem third_lt_twoFifths {upsilon : ℝ} (hupsilon : 0 < upsilon) :
    upsilon / 3 < 2 * upsilon / 5 := by
  linarith

end Boltzmann.Molecule.Section15Quantitative
