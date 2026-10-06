module

public import Boltzmann.Estimates.Section92Eq954InputsB
public import Boltzmann.Estimates.Section15QuantitativeTreeInterface

/-!
# Section 15 exports: the (9.54) counts from a ledger lower bound

Locked arXiv:2408.07818v3: (9.54) and the monovariant (9.57) in the proof of
Proposition 6.2, Section 9.2 (printed pp. 87–89); the analog (15.2) of (9.51)
and the two printed lower bounds of the proof of Proposition 6.3 (printed
p. 178).

The Section 9.2 per-leaf input reads, on every leaf of a per-leaf core,
`Eq954LeafCountBoundCore C954`: `#¬N{3}`, the deleted atoms and the empty
ends are each at most `C954 · (#good + ρ)`. Main's
`eq954LeafCountBoundCore_of_bad_le` derives it from `#bad ≤ #good + κρ` on any
per-leaf core. Here the bound on `#bad` comes from a lower bound on the leaf
ledger of (15.2), `X = (υ/2)·#good + (d-1)(s - #bad)` (the tree interface's
`ledger`), stated on the abstract ledger:

* `eq954_of_ledger_ge`: if `X ≥ -k(d-1)` and `1 ≤ ρ`, then (9.54) holds with
  `C954 = 4 + 2(1 + k)`. Indeed `(d-1)#bad ≤ (υ/2)#good + (d-1)(s + k)`, and
  `υ ≤ d - 1` gives `#bad ≤ #good + s + k ≤ #good + (1 + k)ρ`, since `s ≤ ρ`
  and `1 ≤ ρ`.
* `eq954_six_of_ledger_nonneg` (`k = 0`, `C954 = 6`) and
  `eq954_ten_of_ledger_ge` (`X ≥ a - 2(d-1)` with `0 ≤ a`, `k = 2`, `C954 = 10`).
* The page-178 instances: (15.2') (`eq954_six_of_fifteenTwoPrime`) and the
  DOWN bound `υ/2 + (d-1)κ` (`eq954_six_of_down`) give `C954 = 6`; the
  artificial-root bound `C13⁻¹ρ' - 2(d-1)` (`eq954_ten_of_artificialRoot`) and
  the particle-large bound `C13⁻¹(ρ' + κ) - 2(d-1)`
  (`eq954_ten_of_particleLarge`) give `C954 = 10`. With
  `eq954LeafCountBoundCore_mono`, `C954 = 10` serves every branch, so it can be
  fixed before `K₀`, `Δ` and `ε₀`.

The constants of a ledger bound need not be those of the per-leaf core: (9.54)
does not read the core's constants.

Nonclaims: no per-leaf core is built from a Chapter 15 output here; no leaf
count, separation or rate is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15Export

open Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.HardSphere.Proposition97Qualified
open Boltzmann.Molecule.RawIncidence
open Boltzmann.Estimates.Section92ActualPerLeafRateB
open Boltzmann.Estimates.Section92Eq954InputsB
open Boltzmann.Estimates.Section15QuantitativeTree
open Boltzmann.Estimates.Section15QuantitativeCount
open Boltzmann.Molecule.Section15Quantitative

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **(9.54) is monotone in its constant.** -/
theorem eq954LeafCountBoundCore_mono {C C' : ℕ} (le : C ≤ C')
    {output : PerLeafCore constants input} {leaf : Leaf output.word}
    (bound : Eq954LeafCountBoundCore C output leaf) : Eq954LeafCountBoundCore C' output leaf :=
  ⟨bound.notNormalThree_le.trans (Nat.mul_le_mul_right _ le),
    bound.deleted_le.trans (Nat.mul_le_mul_right _ le),
    bound.emptyEnd_le.trans (Nat.mul_le_mul_right _ le)⟩

/-- **(9.54) from a ledger lower bound.** On a per-leaf core of a source with
`1 ≤ ρ`, a leaf whose ledger `(υ/2)·#good + (d-1)(s - #bad)` is at least
`-k(d-1)` has the (9.54) counts with the constant `4 + 2(1 + k)`. -/
theorem eq954_of_ledger_ge (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (k : ℕ) (rhoOne : 1 ≤ source.definition71Rho)
    (bound : -((k : ℝ) * ((d : ℝ) - 1)) ≤ ledger input output.word leaf) :
    Eq954LeafCountBoundCore (4 + 2 * (1 + k)) output leaf := by
  unfold ledger at bound
  apply eq954LeafCountBoundCore_of_bad_le output leaf (1 + k)
  have hd := input.dimension
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hups : upsilon d ≤ (d : ℝ) - 1 :=
    Boltzmann.Estimates.Section92ActualNinePointTwoAssembly.upsilon_le_dimension_sub_one hd
  have hupsnn : 0 ≤ upsilon d :=
    Boltzmann.Estimates.Section92ActualNinePointTwoAssembly.upsilon_nonneg' d
  have hg : (0 : ℝ) ≤ goodCount input output.word leaf := Nat.cast_nonneg _
  have h1 : upsilon d / 2 * (goodCount input output.word leaf : ℝ) ≤
      ((d : ℝ) - 1) * goodCount input output.word leaf :=
    mul_le_mul_of_nonneg_right (by linarith) hg
  have hmul : ((d : ℝ) - 1) * (badCount output.word leaf : ℝ) ≤
      ((d : ℝ) - 1) * ((goodCount input output.word leaf : ℝ) + rootCard source + k) := by
    nlinarith
  have hreal : (badCount output.word leaf : ℝ) ≤
      (goodCount input output.word leaf : ℝ) + rootCard source + k :=
    le_of_mul_le_mul_left hmul (by linarith)
  have hnat : badCount output.word leaf ≤
      goodCount input output.word leaf + rootCard source + k := by
    exact_mod_cast hreal
  have hroot := Boltzmann.Estimates.Section92ActualLeafCountsB.rootCard_le_definition71RhoB source
  have hk : k ≤ k * source.definition71Rho := Nat.le_mul_of_pos_right k rhoOne
  have hexp : (1 + k) * source.definition71Rho =
      source.definition71Rho + k * source.definition71Rho := by
    ring
  rw [hexp]
  omega

/-- **(9.54) with `C954 = 6` from a nonnegative ledger.** -/
theorem eq954_six_of_ledger_nonneg (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (rhoOne : 1 ≤ source.definition71Rho)
    (nonneg : 0 ≤ ledger input output.word leaf) : Eq954LeafCountBoundCore 6 output leaf :=
  eq954_of_ledger_ge output leaf 0 rhoOne (by simpa using nonneg)

/-- **(9.54) with `C954 = 10` from a ledger at least `a - 2(d-1)`** with
`0 ≤ a`. -/
theorem eq954_ten_of_ledger_ge (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (rhoOne : 1 ≤ source.definition71Rho) {lower : ℝ} (lowerNonneg : 0 ≤ lower)
    (bound : lower - 2 * ((d : ℝ) - 1) ≤ ledger input output.word leaf) :
    Eq954LeafCountBoundCore 10 output leaf :=
  eq954_of_ledger_ge output leaf 2 rhoOne (by push_cast; linarith)

/-! ## The page-178 ledgers -/

/-- **(15.2') gives (9.54) with `C954 = 6`**: its left side
`2υ/5 + (υ/(20d))(C13⁻¹ρ' + κ)` is nonnegative. The constants of (15.2') may
differ from those of the core. -/
theorem eq954_six_of_fifteenTwoPrime (ledgerConstants : Constants)
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (rhoOne : 1 ≤ source.definition71Rho)
    (strong : FifteenTwoPrime ledgerConstants input output.word leaf) :
    Eq954LeafCountBoundCore 6 output leaf := by
  apply eq954_six_of_ledger_nonneg output leaf rhoOne
  unfold FifteenTwoPrime at strong
  have hups : 0 ≤ upsilon d := (upsilon_pos d).le
  have hcoef : 0 ≤ strongCoefficient (upsilon d) d := strongCoefficient_nonneg hups
  have hrho : 0 ≤ ledgerConstants.cThirteen⁻¹ * (truncationLowerRho source : ℝ) :=
    mul_nonneg (inv_nonneg.mpr ledgerConstants.cThirteen_pos.le) (Nat.cast_nonneg _)
  have hkappa : (0 : ℝ) ≤ (truncationTopKappa source : ℝ) := Nat.cast_nonneg _
  have hleft : 0 ≤ 2 * upsilon d / 5 + strongCoefficient (upsilon d) d *
      (ledgerConstants.cThirteen⁻¹ * (truncationLowerRho source : ℝ) +
        (truncationTopKappa source : ℝ)) := by
    have := mul_nonneg hcoef (add_nonneg hrho hkappa)
    linarith
  exact hleft.trans strong

/-- **The DOWN lower bound `υ/2 + (d-1)κ` gives (9.54) with `C954 = 6`**, for
any natural `κ`. -/
theorem eq954_six_of_down (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (rhoOne : 1 ≤ source.definition71Rho) (kappa : ℕ)
    (bound : upsilon d / 2 + ((d : ℝ) - 1) * (kappa : ℝ) ≤ ledger input output.word leaf) :
    Eq954LeafCountBoundCore 6 output leaf := by
  apply eq954_six_of_ledger_nonneg output leaf rhoOne
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast input.dimension
  have hups : 0 ≤ upsilon d := (upsilon_pos d).le
  have hk : 0 ≤ ((d : ℝ) - 1) * (kappa : ℝ) :=
    mul_nonneg (by linarith) (Nat.cast_nonneg _)
  linarith

/-- **The artificial-root lower bound `C13⁻¹ρ' - 2(d-1)` gives (9.54) with
`C954 = 10`**, for any natural `ρ'` and any constants of the bound. -/
theorem eq954_ten_of_artificialRoot (ledgerConstants : Constants)
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (rhoOne : 1 ≤ source.definition71Rho) (rhoPrime : ℕ)
    (bound : ledgerConstants.cThirteen⁻¹ * (rhoPrime : ℝ) - 2 * ((d : ℝ) - 1) ≤
      ledger input output.word leaf) :
    Eq954LeafCountBoundCore 10 output leaf :=
  eq954_ten_of_ledger_ge output leaf rhoOne
    (mul_nonneg (inv_nonneg.mpr ledgerConstants.cThirteen_pos.le) (Nat.cast_nonneg _)) bound

/-- **The particle-large lower bound `C13⁻¹(ρ' + κ) - 2(d-1)` gives (9.54) with
`C954 = 10`**, for any naturals `ρ'`, `κ` and any constants of the bound. -/
theorem eq954_ten_of_particleLarge (ledgerConstants : Constants)
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (rhoOne : 1 ≤ source.definition71Rho) (rhoPrime kappa : ℕ)
    (bound : ledgerConstants.cThirteen⁻¹ * ((rhoPrime : ℝ) + (kappa : ℝ)) -
        2 * ((d : ℝ) - 1) ≤ ledger input output.word leaf) :
    Eq954LeafCountBoundCore 10 output leaf :=
  eq954_ten_of_ledger_ge output leaf rhoOne
    (mul_nonneg (inv_nonneg.mpr ledgerConstants.cThirteen_pos.le)
      (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) bound

end Boltzmann.Estimates.Section15Export
