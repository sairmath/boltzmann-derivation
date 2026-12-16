module

public import Boltzmann.Estimates.Section15QuantitativeClassSum
public import Boltzmann.Estimates.Section92ActualLinkDeficitAbsorptionB
public import Boltzmann.Estimates.Section15RateAbsorptionCore

/-!
# Section 15 rate absorption: the class rate of one leaf and of one Output

Locked source: arXiv:2408.07818v3, printed page 178 (proof of Proposition 6.3 assuming
Proposition 15.1, (15.2)–(15.5), the removal of the isolated empty top roots, the particle-large
alternative of (3.7)) and printed pages 85 and 90 ((9.52)–(9.53), the per-leaf (9.81), Part 5).

This module states the pure-real absorption of `Section15RateAbsorptionCore` on the published
objects: the per-leaf deficit scalar `leafScalarDeficit` of the Section 9.2 engine
(`CappedLeafSumDeficitInputNB`, through
`normalized_originalPlus_le_leafScalarDeficit_sum_of_cappedAtNB`), the root factor
`ε^(s(d−1))` of `Section15WholeClassRate`, and the page-178 class rate `classRate` of
`Section15QuantitativeClassSum` at the profile `(m, ρ', κ)` and the width `Δ`.

## Conventions

The per-leaf data are those of the class after the removal, `M°`: `ρ = definition71Rho M°`,
`m = atomCount M°` (the atoms of `M`), `roots = rootCard M°` (the `s` of the ledger),
`good`/`bad` the qualified counters of the leaf, `unpaid` the deficit of the engine;
`ρ' = truncationLowerRho`, `κ = truncationTopKappa`.  The `ρ` bound `ρ ≤ Cρ(1 + ρ' + κ) + G` is a
hypothesis (e.g. `Cρ = 2`, `G = 2Γ` from `ρ(M°^{+j}) ≤ 2ρ' + κ + 2 + 2Γ`).

## Constants and their order

`absorbedRateConstant C = max 1 C` reads only the leaf constant (before the layer count);
`absorbedLogPower K Cρ = 2KCρ`, `absorbedRootLogPower K Cρ G = 2K(Cρ + G)` and
`absorbedGain υ d C13 = (υ/(20d)) min(C13⁻¹, 1)` read the layer-dependent `K` and `C13`.  The
threshold of `exists_leafAbsorption` reads only `d` and `K`: it is chosen after the layer count
and does not depend on the width.  The Output's leaf count
`caseBase^m |log ε|^(C*(1 + ρ' + κ))` enters as `caseBase · A`, `L + C*`, `K_root + C*`
(`count_mul_classRate_eq`).

## What is proved

* `RhoLargeLeafAbsorption`, `ParticleLargeLeafAbsorption`, `exists_leafAbsorption`: one leaf,
  both branches of (3.7), one threshold.
* `count_mul_classRate_eq`, `rootFactor_mul_leafSum_le_classRate`: one Output (the leaf count
  absorbed); `rootFactor_mul_leafSum_le_classRate_rhoLarge`,
  `rootFactor_mul_leafSum_le_classRate_particleLarge`: the two branches.
* `removedRoots_factor_le`, `removedRoots_mul_le`, `removedRoots_ofReal_mul_le`: `j` removed
  roots with a per-root factor `P`, `P ε^(d−1) ≤ 1`, paid by their `ε^(d−1)`.
* `ofReal_mul_le_classRate_of_le_absLog`: a prefactor `F ≤ |log ε|^p` paid by `p` more root
  logarithms.

## Nonclaims

No Output, leaf sum, candidate decomposition, removal identity or class statement is produced
here; the per-leaf data, the ledgers, the deficits, the `ρ` bound, the leaf count and the size
certificate are hypotheses.  Proposition 6.3 is not asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15RateAbsorption

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.Molecule.Section15Quantitative
open Boltzmann.Estimates.Section15QuantitativeClassSum
open Boltzmann.Estimates.Section92ActualLinkDeficitAbsorptionB
open scoped ENNReal BigOperators

noncomputable section

/-! ## The published scalars are the pure-real ones -/

/-- `classRate` at `(m, ρ', κ)` is `absorbedRate` at `υ = upsilon d` and `ε = parameters.epsilon`
(`initialLinkUpsilon d` and `upsilon d` are the same number `3^(−d−1)`). -/
theorem classRate_eq_absorbedRate (parameters : Proposition325Parameters) (d : ℕ)
    (rateConstant width logPower rootLogPower c : ℝ) (m rhoPrime kappa : ℕ) :
    classRate parameters d rateConstant width logPower rootLogPower c (m, rhoPrime, kappa) =
      absorbedRate (upsilon d) parameters.epsilon rateConstant width logPower rootLogPower c m
        rhoPrime kappa :=
  rfl

/-- The root factor times `leafScalarDeficit` is `rootedLeaf` at `υ = upsilon d`. -/
theorem rootFactor_mul_leafScalarDeficit_eq_rootedLeaf (d : ℕ) (epsilon C K Delta : ℝ)
    (m rho good bad unpaid roots : ℕ) :
    epsilon ^ (roots * (d - 1)) * leafScalarDeficit d epsilon C K Delta m rho good bad unpaid =
      rootedLeaf (upsilon d) epsilon C K Delta d m rho good bad unpaid roots :=
  rfl

theorem leafScalarDeficit_nonneg {d : ℕ} {epsilon C K Delta : ℝ} {m rho good bad unpaid : ℕ}
    (epsilonPositive : 0 < epsilon) (CDeltaNonnegative : 0 ≤ C * Delta) :
    0 ≤ leafScalarDeficit d epsilon C K Delta m rho good bad unpaid := by
  unfold leafScalarDeficit
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (Real.rpow_nonneg epsilonPositive.le _)) (pow_nonneg CDeltaNonnegative m)

theorem classRate_nonneg (parameters : Proposition325Parameters) (d : ℕ)
    {rateConstant width : ℝ} (logPower rootLogPower c : ℝ) (profile : ℕ × ℕ × ℕ)
    (rateNonnegative : 0 ≤ rateConstant) (widthNonnegative : 0 ≤ width) :
    0 ≤ classRate parameters d rateConstant width logPower rootLogPower c profile := by
  have epsilonNonnegative := parameters.epsilon_positive.le
  have logNonnegative : 0 ≤ |Real.log parameters.epsilon| := abs_nonneg _
  unfold classRate
  exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg epsilonNonnegative _)
    (pow_nonneg (mul_nonneg rateNonnegative (Real.rpow_nonneg widthNonnegative _)) _))
    (pow_nonneg (mul_nonneg (Real.rpow_nonneg logNonnegative _)
      (Real.rpow_nonneg epsilonNonnegative _)) _)) (Real.rpow_nonneg logNonnegative _)

/-! ## One leaf -/

/-- **One leaf, `ρ(Mℓ) > Γ` branch, at one threshold.**  For every parameter record with
`ε ≤ ε₀`, leaf constant `C ≥ 0`, width `0 < Δ ≤ 1`, `C13 > 0`, `Cρ, G ≥ 0`, and every leaf of an
Output of `M°` with deficit `2u ≤ g`, `2u ≤ ρ`, the ledger (15.2') (`Section15Output.estimate`
through `ledger_eq_budget`) and `ρ ≤ Cρ(1 + ρ' + κ) + G`: the root factor times the deficit
scalar is at most the class rate at `(m, ρ', κ)`, width `Δ`. -/
def RhoLargeLeafAbsorption (d : ℕ) (K epsilonZero : ℝ) : Prop :=
  ∀ parameters : Proposition325Parameters, parameters.epsilon ≤ epsilonZero →
  ∀ (C Delta Cthirteen Crho G : ℝ), 0 ≤ C → 0 < Delta → Delta ≤ 1 → 0 < Cthirteen →
    0 ≤ Crho → 0 ≤ G →
  ∀ (m rho good bad unpaid roots rhoPrime kappa : ℕ),
    2 * unpaid ≤ good → 2 * unpaid ≤ rho →
    2 * upsilon d / 5 + strongCoefficient (upsilon d) d *
        (Cthirteen⁻¹ * (rhoPrime : ℝ) + (kappa : ℝ)) ≤ budget (upsilon d) d good roots bad →
    (rho : ℝ) ≤ Crho * (1 + (rhoPrime : ℝ) + (kappa : ℝ)) + G →
    parameters.epsilon ^ (roots * (d - 1)) *
        leafScalarDeficit d parameters.epsilon C K Delta m rho good bad unpaid ≤
      classRate parameters d (absorbedRateConstant C) Delta (absorbedLogPower K Crho)
        (absorbedRootLogPower K Crho G) (absorbedGain (upsilon d) d Cthirteen)
        (m, rhoPrime, kappa)

/-- **One leaf, particle-large branch, at one threshold.**  As `RhoLargeLeafAbsorption`, with
the ledger `X ≥ C13⁻¹(ρ' + κ) − 2(d−1)` of the artificial-root transport (`BranchOutput` of
`ParticleLargeBranchProducer`), the per-atom smallness `max 1 C · Δ^(1/9) ≤ 1/2` (it gives
`Δ ≤ 1`; it follows from the `atomSmall` of the class sum once the final rate constant is at
least `max 1 C`), and the size certificate.  From `Proposition325Parameters` at the layer `ℓ`
with `scaleDimension = d`, `A = A ℓ` and `Λ = Lambda ℓ`, the consumer discharges:
`Λ = A^{10d}` (`Lambda_eq`); `sizeRoots ≤ A` for the root number `s` of the class before the
removal (FRONT's cap `s ≤ A_L`, and `A_L ≤ Aℓ` by `A_previous_eq`); `|log ε| ≤ 2A`
(`log_lt_A_terminal_succ`, `1 ≤ A_L ≤ Aℓ`); and `Λ ≤ 2m + sizeRoots` from `ParticleLargeSize`
(`Λℓ < 2|M°| + s`). -/
def ParticleLargeLeafAbsorption (d : ℕ) (K epsilonZero : ℝ) : Prop :=
  ∀ parameters : Proposition325Parameters, parameters.epsilon ≤ epsilonZero →
  ∀ (C Delta Cthirteen Crho G : ℝ), 0 ≤ C → 0 < Delta → 0 < Cthirteen → 0 ≤ Crho → 0 ≤ G →
    absorbedRateConstant C * Delta ^ (1 / 9 : ℝ) ≤ 1 / 2 →
  ∀ (m rho good bad unpaid roots rhoPrime kappa sizeRoots A Lambda : ℕ),
    2 * unpaid ≤ good → 2 * unpaid ≤ rho →
    Cthirteen⁻¹ * ((rhoPrime : ℝ) + (kappa : ℝ)) - 2 * ((d : ℝ) - 1) ≤
      budget (upsilon d) d good roots bad →
    (rho : ℝ) ≤ Crho * (1 + (rhoPrime : ℝ) + (kappa : ℝ)) + G →
    Lambda ≤ 2 * m + sizeRoots → Lambda = A ^ (10 * d) → sizeRoots ≤ A →
    |Real.log parameters.epsilon| ≤ 2 * (A : ℝ) →
    parameters.epsilon ^ (roots * (d - 1)) *
        leafScalarDeficit d parameters.epsilon C K Delta m rho good bad unpaid ≤
      classRate parameters d (absorbedRateConstant C) Delta (absorbedLogPower K Crho)
        (absorbedRootLogPower K Crho G) (absorbedGain (upsilon d) d Cthirteen)
        (m, rhoPrime, kappa)

theorem rhoLargeLeafAbsorption_of_absorptionAt {d : ℕ} {K epsilonZero : ℝ}
    (absorb : RhoLargeAbsorptionAt d (upsilon d) K epsilonZero) :
    RhoLargeLeafAbsorption d K epsilonZero := by
  intro parameters small C Delta Cthirteen Crho G CNonnegative widthPositive widthOne
    thirteenPositive CrhoNonnegative GNonnegative m rho good bad unpaid roots rhoPrime kappa
    deficitGood deficitRho ledger rhoBound
  exact absorb parameters.epsilon parameters.epsilon_positive small C Delta Cthirteen Crho G
    CNonnegative widthPositive widthOne thirteenPositive CrhoNonnegative GNonnegative m rho good
    bad unpaid roots rhoPrime kappa deficitGood deficitRho ledger rhoBound

theorem particleLargeLeafAbsorption_of_absorptionAt {d : ℕ} {K epsilonZero : ℝ}
    (absorb : ParticleLargeAbsorptionAt d (upsilon d) K epsilonZero) :
    ParticleLargeLeafAbsorption d K epsilonZero := by
  intro parameters small C Delta Cthirteen Crho G CNonnegative widthPositive thirteenPositive
    CrhoNonnegative GNonnegative atomSmall m rho good bad unpaid roots rhoPrime kappa sizeRoots A
    Lambda deficitGood deficitRho ledger rhoBound size lambdaEq rootCap logCap
  exact absorb parameters.epsilon parameters.epsilon_positive small C Delta Cthirteen Crho G
    CNonnegative widthPositive thirteenPositive CrhoNonnegative GNonnegative atomSmall m rho good
    bad unpaid roots rhoPrime kappa sizeRoots A Lambda deficitGood deficitRho ledger rhoBound size
    lambdaEq rootCap logCap

/-- **The per-leaf absorption, both branches, one threshold** reading only `d` and `K`. -/
theorem exists_leafAbsorption (d : ℕ) (hd : 2 ≤ d) (K : ℝ) (KNonnegative : 0 ≤ K) :
    ∃ epsilonZero : ℝ, 0 < epsilonZero ∧ epsilonZero < 1 ∧
      RhoLargeLeafAbsorption d K epsilonZero ∧ ParticleLargeLeafAbsorption d K epsilonZero := by
  obtain ⟨epsilonZero, positive, ltOne, rhoLarge, particleLarge⟩ :=
    exists_absorptionAt d hd (upsilon d) K (RawIncidence.upsilon_pos d)
      (RawIncidence.upsilon_lt_one d).le KNonnegative
  exact ⟨epsilonZero, positive, ltOne, rhoLargeLeafAbsorption_of_absorptionAt rhoLarge,
    particleLargeLeafAbsorption_of_absorptionAt particleLarge⟩

/-! ## One Output: the leaf count -/

/-- **The leaf count enters the class rate exactly**:
`caseBase^m |log ε|^(C*(1 + ρ' + κ)) · classRate(A, L, K_root)
  = classRate(caseBase · A, L + C*, K_root + C*)`. -/
theorem count_mul_classRate_eq (parameters : Proposition325Parameters) (d : ℕ)
    (rateConstant width logPower rootLogPower c caseBase cStar : ℝ) (m rhoPrime kappa : ℕ) :
    caseBase ^ m * Real.rpow |Real.log parameters.epsilon|
        (cStar * (1 + (rhoPrime : ℝ) + (kappa : ℝ))) *
        classRate parameters d rateConstant width logPower rootLogPower c (m, rhoPrime, kappa) =
      classRate parameters d (caseBase * rateConstant) width (logPower + cStar)
        (rootLogPower + cStar) c (m, rhoPrime, kappa) := by
  have qPositive : 0 < |Real.log parameters.epsilon| :=
    abs_pos.mpr (Real.log_neg parameters.epsilon_positive parameters.epsilon_lt_one).ne
  unfold classRate
  dsimp only
  set q := |Real.log parameters.epsilon| with qDef
  have countSplit : Real.rpow q (cStar * (1 + (rhoPrime : ℝ) + (kappa : ℝ))) =
      q ^ cStar * (q ^ cStar) ^ (rhoPrime + kappa) := by
    rw [Real.rpow_eq_pow, ← Real.rpow_mul_natCast qPositive.le, ← Real.rpow_add qPositive]
    congr 1
    push_cast
    ring
  rw [countSplit, Real.rpow_add qPositive logPower cStar,
    Real.rpow_add qPositive rootLogPower cStar]
  ring

/-- **One Output, root-scaled, at the class rate.**  A per-leaf bound at
`classRate(A, L, K_root)` and the Output's leaf count
`#leaves ≤ caseBase^m |log ε|^(C*(1 + ρ' + κ))` (`LeafCountBound`) bound the root factor times
any `I` below the leaf sum by `classRate(caseBase · A, L + C*, K_root + C*)`. -/
theorem rootFactor_mul_leafSum_le_classRate {ι : Type*} [Fintype ι]
    (parameters : Proposition325Parameters) (d : ℕ)
    {C K Delta rateConstant logPower rootLogPower c caseBase cStar : ℝ}
    {m rho roots rhoPrime kappa : ℕ} (good bad unpaid : ι → ℕ)
    (rateNonnegative : 0 ≤ rateConstant) (widthNonnegative : 0 ≤ Delta)
    (count : (Fintype.card ι : ℝ) ≤ caseBase ^ m *
      Real.rpow |Real.log parameters.epsilon| (cStar * (1 + (rhoPrime : ℝ) + (kappa : ℝ))))
    (perLeaf : ∀ i, parameters.epsilon ^ (roots * (d - 1)) *
        leafScalarDeficit d parameters.epsilon C K Delta m rho (good i) (bad i) (unpaid i) ≤
      classRate parameters d rateConstant Delta logPower rootLogPower c (m, rhoPrime, kappa))
    (I : ℝ≥0∞)
    (leafSum : I ≤ ∑ i, ENNReal.ofReal
      (leafScalarDeficit d parameters.epsilon C K Delta m rho (good i) (bad i) (unpaid i))) :
    ENNReal.ofReal (parameters.epsilon ^ (roots * (d - 1))) * I ≤
      ENNReal.ofReal (classRate parameters d (caseBase * rateConstant) Delta (logPower + cStar)
        (rootLogPower + cStar) c (m, rhoPrime, kappa)) := by
  have total := Section92ActualCandidateLeafSum.ofReal_mul_sum_ofReal_le
    (fun i => leafScalarDeficit d parameters.epsilon C K Delta m rho (good i) (bad i) (unpaid i))
    (pow_nonneg parameters.epsilon_positive.le _)
    (classRate_nonneg parameters d logPower rootLogPower c (m, rhoPrime, kappa) rateNonnegative
      widthNonnegative) perLeaf count
  rw [count_mul_classRate_eq] at total
  exact (mul_le_mul' le_rfl leafSum).trans total

/-- **`ρ(Mℓ) > Γ` branch, one Output.**  Below the threshold of `exists_leafAbsorption`, an
Output of `M°` whose leaves satisfy the deficit sides and (15.2'), with the leaf count, pays the
root factor at `classRate(caseBase · max 1 C, 2KCρ + C*, 2K(Cρ + G) + C*, c)`. -/
theorem rootFactor_mul_leafSum_le_classRate_rhoLarge {ι : Type*} [Fintype ι] {d : ℕ}
    {K epsilonZero : ℝ} (absorb : RhoLargeLeafAbsorption d K epsilonZero)
    (parameters : Proposition325Parameters) (small : parameters.epsilon ≤ epsilonZero)
    {C Delta Cthirteen Crho G caseBase cStar : ℝ} {m rho roots rhoPrime kappa : ℕ}
    (CNonnegative : 0 ≤ C) (widthPositive : 0 < Delta) (widthOne : Delta ≤ 1)
    (thirteenPositive : 0 < Cthirteen) (CrhoNonnegative : 0 ≤ Crho) (GNonnegative : 0 ≤ G)
    (rhoBound : (rho : ℝ) ≤ Crho * (1 + (rhoPrime : ℝ) + (kappa : ℝ)) + G)
    (good bad unpaid : ι → ℕ)
    (deficitGood : ∀ i, 2 * unpaid i ≤ good i) (deficitRho : ∀ i, 2 * unpaid i ≤ rho)
    (ledger : ∀ i, 2 * upsilon d / 5 + strongCoefficient (upsilon d) d *
        (Cthirteen⁻¹ * (rhoPrime : ℝ) + (kappa : ℝ)) ≤ budget (upsilon d) d (good i) roots (bad i))
    (count : (Fintype.card ι : ℝ) ≤ caseBase ^ m *
      Real.rpow |Real.log parameters.epsilon| (cStar * (1 + (rhoPrime : ℝ) + (kappa : ℝ))))
    (I : ℝ≥0∞)
    (leafSum : I ≤ ∑ i, ENNReal.ofReal
      (leafScalarDeficit d parameters.epsilon C K Delta m rho (good i) (bad i) (unpaid i))) :
    ENNReal.ofReal (parameters.epsilon ^ (roots * (d - 1))) * I ≤
      ENNReal.ofReal (classRate parameters d (caseBase * absorbedRateConstant C) Delta
        (absorbedLogPower K Crho + cStar) (absorbedRootLogPower K Crho G + cStar)
        (absorbedGain (upsilon d) d Cthirteen) (m, rhoPrime, kappa)) :=
  rootFactor_mul_leafSum_le_classRate parameters d good bad unpaid
    (zero_le_one.trans (one_le_absorbedRateConstant C)) widthPositive.le count
    (fun i => absorb parameters small C Delta Cthirteen Crho G CNonnegative widthPositive widthOne
      thirteenPositive CrhoNonnegative GNonnegative m rho (good i) (bad i) (unpaid i) roots
      rhoPrime kappa (deficitGood i) (deficitRho i) (ledger i) rhoBound) I leafSum

/-- **Particle-large branch, one Output.**  As `rootFactor_mul_leafSum_le_classRate_rhoLarge`
with the particle-large ledger, the per-atom smallness and the size certificate of the class
(see `ParticleLargeLeafAbsorption` for their sources). -/
theorem rootFactor_mul_leafSum_le_classRate_particleLarge {ι : Type*} [Fintype ι] {d : ℕ}
    {K epsilonZero : ℝ} (absorb : ParticleLargeLeafAbsorption d K epsilonZero)
    (parameters : Proposition325Parameters) (small : parameters.epsilon ≤ epsilonZero)
    {C Delta Cthirteen Crho G caseBase cStar : ℝ}
    {m rho roots rhoPrime kappa sizeRoots A Lambda : ℕ}
    (CNonnegative : 0 ≤ C) (widthPositive : 0 < Delta) (thirteenPositive : 0 < Cthirteen)
    (CrhoNonnegative : 0 ≤ Crho) (GNonnegative : 0 ≤ G)
    (atomSmall : absorbedRateConstant C * Delta ^ (1 / 9 : ℝ) ≤ 1 / 2)
    (rhoBound : (rho : ℝ) ≤ Crho * (1 + (rhoPrime : ℝ) + (kappa : ℝ)) + G)
    (size : Lambda ≤ 2 * m + sizeRoots) (lambdaEq : Lambda = A ^ (10 * d))
    (rootCap : sizeRoots ≤ A) (logCap : |Real.log parameters.epsilon| ≤ 2 * (A : ℝ))
    (good bad unpaid : ι → ℕ)
    (deficitGood : ∀ i, 2 * unpaid i ≤ good i) (deficitRho : ∀ i, 2 * unpaid i ≤ rho)
    (ledger : ∀ i, Cthirteen⁻¹ * ((rhoPrime : ℝ) + (kappa : ℝ)) - 2 * ((d : ℝ) - 1) ≤
      budget (upsilon d) d (good i) roots (bad i))
    (count : (Fintype.card ι : ℝ) ≤ caseBase ^ m *
      Real.rpow |Real.log parameters.epsilon| (cStar * (1 + (rhoPrime : ℝ) + (kappa : ℝ))))
    (I : ℝ≥0∞)
    (leafSum : I ≤ ∑ i, ENNReal.ofReal
      (leafScalarDeficit d parameters.epsilon C K Delta m rho (good i) (bad i) (unpaid i))) :
    ENNReal.ofReal (parameters.epsilon ^ (roots * (d - 1))) * I ≤
      ENNReal.ofReal (classRate parameters d (caseBase * absorbedRateConstant C) Delta
        (absorbedLogPower K Crho + cStar) (absorbedRootLogPower K Crho G + cStar)
        (absorbedGain (upsilon d) d Cthirteen) (m, rhoPrime, kappa)) :=
  rootFactor_mul_leafSum_le_classRate parameters d good bad unpaid
    (zero_le_one.trans (one_le_absorbedRateConstant C)) widthPositive.le count
    (fun i => absorb parameters small C Delta Cthirteen Crho G CNonnegative widthPositive
      thirteenPositive CrhoNonnegative GNonnegative atomSmall m rho (good i) (bad i) (unpaid i)
      roots rhoPrime kappa sizeRoots A Lambda (deficitGood i) (deficitRho i) (ledger i) rhoBound
      size lambdaEq rootCap logCap) I leafSum

/-! ## Removed roots and bounded prefactors -/

/-- **Removed roots pay their factor.**  `j` further roots with a per-root factor `P ≥ 0`,
`P ε^(d−1) ≤ 1`: `P^j ε^((s + j)(d−1)) ≤ ε^(s(d−1))`. -/
theorem removedRoots_factor_le {epsilon P : ℝ} {d roots j : ℕ} (epsilonNonnegative : 0 ≤ epsilon)
    (PNonnegative : 0 ≤ P) (paid : P * epsilon ^ (d - 1) ≤ 1) :
    P ^ j * epsilon ^ ((roots + j) * (d - 1)) ≤ epsilon ^ (roots * (d - 1)) := by
  have split : P ^ j * epsilon ^ ((roots + j) * (d - 1)) =
      epsilon ^ (roots * (d - 1)) * (P * epsilon ^ (d - 1)) ^ j := by
    rw [mul_pow, ← pow_mul, add_mul, pow_add, mul_comm (d - 1) j]
    ring
  rw [split]
  calc epsilon ^ (roots * (d - 1)) * (P * epsilon ^ (d - 1)) ^ j
      ≤ epsilon ^ (roots * (d - 1)) * 1 :=
        mul_le_mul_of_nonneg_left
          (pow_le_one₀ (mul_nonneg PNonnegative (pow_nonneg epsilonNonnegative _)) paid)
          (pow_nonneg epsilonNonnegative _)
    _ = epsilon ^ (roots * (d - 1)) := mul_one _

/-- **Removed roots, one leaf**: a bound with root factor `ε^(s(d−1))` (e.g.
`RhoLargeLeafAbsorption`, `ParticleLargeLeafAbsorption`, with the nonnegative scalar
`leafScalarDeficit_nonneg`) gives the same bound for `P^j ε^((s + j)(d−1))`. -/
theorem removedRoots_mul_le {epsilon P leaf bound : ℝ} {d roots j : ℕ}
    (epsilonNonnegative : 0 ≤ epsilon) (PNonnegative : 0 ≤ P)
    (paid : P * epsilon ^ (d - 1) ≤ 1) (leafNonnegative : 0 ≤ leaf)
    (rooted : epsilon ^ (roots * (d - 1)) * leaf ≤ bound) :
    P ^ j * epsilon ^ ((roots + j) * (d - 1)) * leaf ≤ bound :=
  (mul_le_mul_of_nonneg_right (removedRoots_factor_le epsilonNonnegative PNonnegative paid)
    leafNonnegative).trans rooted

/-- **Removed roots, one Output**: the leaf-sum form of `removedRoots_mul_le` (e.g. after
`rootFactor_mul_leafSum_le_classRate_rhoLarge` or `…_particleLarge`). -/
theorem removedRoots_ofReal_mul_le {epsilon P : ℝ} {d roots j : ℕ} {I bound : ℝ≥0∞}
    (epsilonNonnegative : 0 ≤ epsilon) (PNonnegative : 0 ≤ P)
    (paid : P * epsilon ^ (d - 1) ≤ 1)
    (rooted : ENNReal.ofReal (epsilon ^ (roots * (d - 1))) * I ≤ bound) :
    ENNReal.ofReal (P ^ j * epsilon ^ ((roots + j) * (d - 1))) * I ≤ bound :=
  (mul_le_mul' (ENNReal.ofReal_le_ofReal
    (removedRoots_factor_le epsilonNonnegative PNonnegative paid)) le_rfl).trans rooted

/-- **A bounded prefactor costs root logarithms**: `F ≤ |log ε|^p` and `B ≤ classRate(K_root)`
give `F · B ≤ classRate(K_root + p)`.  This is the form in which a factor kept outside the root
factor, e.g. `‖f^A‖_{L1}^{|J|}` of `RemovalWholeIdentity` (whose right side already carries
`ε^(s°(d−1))`) once bounded by `2 ≤ |log ε|`, is paid. -/
theorem ofReal_mul_le_classRate_of_le_absLog (parameters : Proposition325Parameters) (d : ℕ)
    {rateConstant width logPower rootLogPower c p : ℝ} {m rhoPrime kappa : ℕ} {F B : ℝ≥0∞}
    (prefactor : F ≤ ENNReal.ofReal (|Real.log parameters.epsilon| ^ p))
    (rated : B ≤ ENNReal.ofReal
      (classRate parameters d rateConstant width logPower rootLogPower c (m, rhoPrime, kappa))) :
    F * B ≤ ENNReal.ofReal (classRate parameters d rateConstant width logPower (rootLogPower + p)
      c (m, rhoPrime, kappa)) := by
  have qPositive : 0 < |Real.log parameters.epsilon| :=
    abs_pos.mpr (Real.log_neg parameters.epsilon_positive parameters.epsilon_lt_one).ne
  have split : classRate parameters d rateConstant width logPower (rootLogPower + p) c
      (m, rhoPrime, kappa) = |Real.log parameters.epsilon| ^ p *
        classRate parameters d rateConstant width logPower rootLogPower c (m, rhoPrime, kappa) := by
    unfold classRate
    rw [Real.rpow_add qPositive]
    ring
  rw [split, ENNReal.ofReal_mul (Real.rpow_nonneg qPositive.le _)]
  exact mul_le_mul' prefactor rated

end

end Boltzmann.Estimates.Section15RateAbsorption
