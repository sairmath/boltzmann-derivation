module

public import Boltzmann.Main.BlueprintActualCoveredTheoremOneFromCandidateLeafSum
public import Boltzmann.Estimates.Section92ActualNinePointTwoClosure
public import Boltzmann.Main.Proposition61ThroughHolds

/-!
# Proposition 6.2 holds (actual objects, covered induction hypothesis)

Locked arXiv:2408.07818v3: Proposition 6.2 (printed p. 61); the cumulant
`E_H(ℓτ, z_H)` and the first error `Err₁(ℓτ, z_s)` of Proposition 3.25
(printed pp. 33–34, (3.15), (3.17)–(3.18)); Definition 1.6 (printed pp. 13–14:
the layering (1.30), the constant convention (2) with (1.31), the parameters
(1.32)–(1.34) and the standing bound (1.29)); the proof of Proposition 6.2
assuming Proposition 9.7 (Section 9.2, printed pp. 84–90: (9.52)–(9.53), the
remark that `3^(-d-2) = υ/3`, and Part 6 for `Err₁`).

Printed statement: assume (6.1)–(6.2) for every `ℓ' ≤ ℓ - 1`; then
`‖E_H(ℓτ)‖_{L¹} ≤ ε^(3^(-d-2) + (C*₁₄)⁻¹ |H|)` for every `H ≠ ∅` (6.3) and
`‖Err₁(ℓτ)‖_{L¹} ≤ τ^(Λ_ℓ/10)` (6.4).

Until now Proposition 6.2 was proved only inside the Theorem 1 assembly
(`Proposition63SmallWidth`, the call of
`exists_pos_blueprintActualCoveredProposition62_atPaymentWidth_of_rootedPositiveUniformCandidateRateProducer`).
This module states it on its own, on the same actual objects, with the
constants instantiated as in that assembly: the Section 9.2 closure
`uniformActualImageCandidateRateProducerScaledPositive_holds` gives the class
constant `C` (after `T, β, A, B0`) and, for each layer count `L`, the class
rates with their `C13`; then `C14 := 5 · C13 + 1` and the width bound
`(2 · 3125 · 2^33 · max C 1)^(-180)`.

## What is proved

* `blueprintActualCoveredProposition62_holds`: for every `d ≥ 2`, `Γ`,
  `T ≥ 0`, `β > 0`, `A ≥ 0`, `B0 ≥ 0` there is a width bound
  `Δ0 ∈ (0, 1)` such that for every layer count `L ≥ 1` there is `C14 > 0`
  such that for every payment width `Δ ≤ Δ0` there is `ε0 > 0` such that, at
  every dimension-compatible parameter block with `L` layers, recollision cap
  `Γ`, `ε ≤ ε0`, physical width `τ ≤ Δ` and horizon `L τ ≤ T`, for every
  initial law with the Theorem 1 regularity and every classical solution `q`
  on `[0, T]` with the Maxwellian bound and the standing bound (1.29), and
  every layer `ℓ ∈ [1, L]`: the strict induction hypothesis
  `ActualCoveredProposition61Before ℓ` implies the actual (6.3) at `C14` and
  the actual (6.4) at width `Δ`. The conclusion is the body of
  `BlueprintActualCoveredProposition62 … C14 q Δ`.
* `blueprintActualCoveredProposition62_atLayerWidth_holds`: the printed order,
  `L` large: there is `L0 ≥ 1` such that for every `L ≥ L0` there is
  `C14 > 0` such that for every physical width `τ` with `L τ ≤ T` there is
  `ε0 > 0` such that (6.3) and (6.4) at the physical width itself,
  `‖Err₁‖ ≤ τ^(Λ_ℓ/10)`, hold at every block with layer width `τ` (the default
  width of `BlueprintActualEquation64`), under the same hypotheses.
* `actualEquations63And64_holds`: with `1 ≤ Γ`, the induction hypothesis and
  the standing bound are discharged by the proved covered Proposition 6.1
  (`namedActualCoveredThroughProducerRestrictedGamma_holds`): for every
  Theorem 1 datum `(f0, f)` the actual (6.3) and (6.4) (at the physical width)
  hold at every layer of every admitted block. This shows that the premises
  of the two theorems above are jointly satisfiable for every Theorem 1 datum.
* `equation63_exponent_eq`: `initialLinkUpsilon d / 3 = 3^(-d-2)`, the
  printed base exponent of (6.3).
* `proposition62_two_le_Lambda`: every block with `2 ≤ |log ε|` satisfies the
  cluster-cap qualification `two` (`2 ≤ Λ_n` for `1 ≤ n ≤ L`), so the binder
  `two` is never a restriction (here `ε0 ≤ e^(-(Γ+2))`).

## Deviations from the printed statement

1. Payment width in (6.4). The main theorem pays (6.4) at a numerical width
   `Δ ≥ τ` fixed before `ε0`: `‖Err₁(ℓτ)‖ ≤ Δ^(Λ_ℓ/10)`. This is the approved
   uniformity-in-`t` convention (physical `τ = t/L` is kept in the dynamics
   and in `Err₁`; time costs are paid at a fixed width such as `Δ = T/L`, so
   that one `ε0` serves every `t ∈ (0, T]`). Since `Δ < 1`, the bound is
   weaker than `τ^(Λ_ℓ/10)` when `τ < Δ`. At `Δ = τ` it is the printed bound:
   `blueprintActualCoveredProposition62_atLayerWidth_holds` chooses `ε0` after
   `τ`, as the paper chooses `ε` after `τ = t_fin / L`. A bound
   `τ^(Λ_ℓ/10)` with one `ε0` uniform over all small `τ` is not claimed.
2. Smallness of the width. The paper makes `τ` small by taking `L` large
   depending on `(d, t_fin, β, A, B)` (used as `Cτ ≤ τ^(1/8)` in Section 9.2).
   The main theorem instead bounds the payment width, `Δ ≤ Δ0` with `Δ0`
   depending on `(d, Γ, T, β, A, B0)` and fixed before `L`, and admits every
   `L ≥ 1`. The printed form is the second theorem: `L ≥ L0 = ⌈T/Δ0⌉₊ + 1`
   forces `τ < Δ0` whenever `L τ ≤ T`.
3. Order of `C*₁₄`. Definition 1.6(2) fixes `C*₁, …, C*₁₅` "all depending on
   `L`" (constants written `C*` may depend on `L`; plain `C` may not), and
   takes `ε` small depending on them. The theorems choose `C14` after `L` and
   before the width and `ε0`, which is the printed order. An `L`-uniform
   `C14` is not available from the proved chain and is not claimed: the
   class-rate `C13` (and `C14 = 5 · C13 + 1`) is the Proposition 9.7 export
   constant `cThirteen` chosen per layer count
   (`Section92ActualNinePointTwoNoOBornAssemblyRate`,
   `uniformActualImageCandidateRateProducerScaledPositive_of_leafSumBoundedDeficitNB`:
   `intro L`, then `c12_prop97_export d L Gamma`, then
   `leafSumClassRates … outputConstants.cThirteen …`, whose field is
   `C13 := cThirteen`), and that constant comes from
   `half_common_full_profile_root_paid_constants d L Gamma`
   (`Prop97ActualFullProfileRootPaidConstants`, through
   `c12_reduction_one_complementary_export`; `q97ActualSomeBranchwiseCaseConstants`
   keeps `cThirteen`), whose specification contains
   `10 · L (Γ + 2) ≤ K.cFive ≤ cEight` and
   `18 · cEight ≤ α · cThirteen` with `α = θ / (160 L)`; hence
   `cThirteen ≥ 28800 L² (Γ + 2) / θ` for every admissible choice, so `C14`
   grows with `L`.
4. The auxiliary smallness `Γ + 2 ≤ |log ε|` of the producer is absorbed into
   `ε0` (`ε0 ≤ e^(-(Γ+2))`). `Γ` is arbitrary (the paper fixes `Γ = Γ(d)`
   large); every parameter block carries `1 ≤ Γ`.
5. The induction hypothesis "(6.1)–(6.2) for `ℓ' ≤ ℓ - 1`" is
   `ActualCoveredProposition61Before ℓ`: for every `k < ℓ` (including
   `k = 0`) the pointwise `Bol_{β_k}` bound `ε^{θ_k}` on the covered
   pointwise representative of `f^A(kτ)` minus `q(kτ)`, together with that
   representative's measurability and its a.e. identity with the actual layer
   approximation (both proved for every `k ≤ L`,
   `BlueprintActualCoveredNativeLayerRecursion.through_of_bounds`).
6. The standing bound (1.29) is a hypothesis on `q` (the paper derives it from
   the Theorem 1 hypotheses by Proposition A.1). It is satisfiable: the proved
   covered Proposition 6.1 produces, for every Theorem 1 datum, a
   representative `q` of the solution carrying it; `actualEquations63And64_holds`
   discharges it together with the induction hypothesis.
7. Domains and norms. (6.3) is stated for every nonempty finite set `H` of
   positive labels with `|H| ≤ A_ℓ` (the paper's `H ⊆ [s]`, `s ≤ A_ℓ`,
   `H ≠ ∅`); (6.4) for `1 ≤ s ≤ A_ℓ` (`s = 0` is not stated); `ℓ ∈ [1, L]`.
   The `L¹` norms are `∫⁻ ENNReal.ofReal |·|` and the bounds `ENNReal.ofReal`
   of the printed right-hand sides; the base exponent is `υ/3 = 3^(-d-2)`.
8. The binders `two` and `finite` are typing arguments of the actual objects:
   `two` holds at every admitted block (`proposition62_two_le_Lambda`) and
   `finite` is a field of `TheoremOneClassicalInitialRegularity`.
9. The solution class is the explicit classical-along-characteristics class
   of `TheoremOneClassicalStatement` (`FiniteIntervalClassicalBoltzmannSolution`,
   `maxwellianEssSupBound`, `TheoremOneClassicalInitialRegularity`).

## Nonclaims

No estimate is proved here beyond the assembly: the content is the published
covered P6.2 composition and the Section 9.2 closure (and, for
`actualEquations63And64_holds`, the proved covered Proposition 6.1). No
`L`-uniform `C14` and no `ε0` uniform over all physical widths with (6.4) at
the physical width is claimed. Every published module is unchanged; this
module is additive.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Boltzmann.Kinetic Boltzmann.Estimates
open BlueprintNativeLayerRecursion BlueprintActualCoveredNativeLayerRecursion
open BlueprintClassIntegralRateContract
open Boltzmann.Estimates.Section92ActualCandidateLeafSum
open Boltzmann.Main.BlueprintActualCoveredTheoremOneFromCandidateLeafSum
open scoped ENNReal NNReal BigOperators

noncomputable section

/-- The base exponent of the actual (6.3) is the printed `3^(-d-2)`:
`υ / 3 = 3^(-d-1) / 3`. -/
theorem equation63_exponent_eq (d : ℕ) :
    initialLinkUpsilon d / 3 = (3 : ℝ) ^ (-(d : ℤ) - 2) := by
  unfold initialLinkUpsilon
  rw [show (-(d : ℤ) - 2) = (-(d : ℤ) - 1) - 1 by ring,
    zpow_sub_one₀ (by norm_num : (3 : ℝ) ≠ 0) (-(d : ℤ) - 1), div_eq_mul_inv]

/-- Every dimension-compatible block with `2 ≤ |log ε|` satisfies the
cluster-cap qualification `two`: `2 ≤ A_L ≤ A_n ≤ Λ_n` for `n ≤ L`. -/
theorem proposition62_two_le_Lambda {d : ℕ} (hd : 2 ≤ d)
    (parameters : Proposition325Parameters) (compatible : parameters.DimensionCompatible d)
    (logLarge : (2 : ℝ) ≤ |Real.log parameters.epsilon|) :
    ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n := by
  intro n _positive bounded
  have dimension : 1 ≤ parameters.scaleDimension := by
    have same : parameters.scaleDimension = d := compatible
    omega
  have terminalTwo : 2 ≤ parameters.A parameters.L :=
    (parameters.A_terminal_spec 2).mpr logLarge
  exact terminalTwo.trans ((parameters.terminal_le_A dimension bounded).trans
    (parameters.A_le_Lambda dimension bounded))

/-- **Proposition 6.2 holds** on the actual objects, with (6.4) paid at a
numerical width `Δ ≥ τ` fixed before `ε0`. The conclusion is the body of
`BlueprintActualCoveredProposition62 parameters hd two f0 finite beta C14 q
paymentWidth`. -/
theorem blueprintActualCoveredProposition62_holds (d Gamma : ℕ) (hd : 2 ≤ d)
    (T beta A B0 : ℝ) (nonnegativeT : 0 ≤ T) (positiveBeta : 0 < beta)
    (nonnegativeA : 0 ≤ A) (nonnegativeB0 : 0 ≤ B0) :
    ∃ widthBound : ℝ, 0 < widthBound ∧ widthBound < 1 ∧
      ∀ L : ℕ, 1 ≤ L →
        ∃ C14 : ℝ, 0 < C14 ∧
          ∀ paymentWidth : PositiveLayerWidth, (paymentWidth.1 : ℝ) ≤ widthBound →
            ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
              ∀ parameters : Proposition325Parameters,
                parameters.DimensionCompatible d → parameters.L = L →
                parameters.Gamma = Gamma → parameters.epsilon ≤ epsilon0 →
                parameters.tau.1 ≤ paymentWidth.1 →
                nativeGridTime parameters parameters.L ≤ T →
                ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
                  (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
                  (q : TimeDependentDensity d),
                  TheoremOneClassicalInitialRegularity beta B0 f0 →
                  FiniteIntervalClassicalBoltzmannSolution T f0 q →
                  maxwellianEssSupBound beta A q T →
                  (∀ t ∈ paperSolutionTimeInterval T,
                    BolNormBounded beta (q t)
                      (theoremOneSpatialEssentialDensityCoefficient beta T A B0 d).toReal) →
                  ∀ ell : PositiveCumulantLayerIndex parameters.L,
                    ActualCoveredProposition61Before parameters hd two f0 finite beta q ell.1 →
                    BlueprintActualEquation63 parameters hd two f0 finite C14 ell ∧
                      BlueprintActualEquation64 parameters hd two f0 ell paymentWidth := by
  obtain ⟨C, _positiveC, perL⟩ :=
    Section92ActualNinePointTwoClosure.uniformActualImageCandidateRateProducerScaledPositive_holds
      d Gamma hd T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0
  -- The width bound: small against the datum's class constant (as on paper p. 62).
  set M : ℝ := max C 1
  have positiveM : (0 : ℝ) < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hC_le_M : C ≤ M := le_max_left _ _
  set widthReal : ℝ := (2 * 3125 * 2 ^ 33 * M) ^ (-(180 : ℝ)) with hwidthEq
  have baseOne : (1 : ℝ) < 2 * 3125 * 2 ^ 33 * M := by
    exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2 * 3125 * 2 ^ 33 * 1)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
  have widthPositive : 0 < widthReal :=
    hwidthEq ▸ Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * 3125 * 2 ^ 33 * M) _
  have widthSmall : widthReal < 1 := by
    have h180 : (1 : ℝ) < (2 * 3125 * 2 ^ 33 * M) ^ (180 : ℝ) :=
      Real.one_lt_rpow baseOne (by norm_num)
    rw [hwidthEq, Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * 3125 * 2 ^ 33 * M)]
    exact inv_lt_one_of_one_lt₀ h180
  refine ⟨widthReal, widthPositive, widthSmall, ?_⟩
  intro L positiveLayers
  -- The class rates of this layer count; their `C13` gives `C14`.
  obtain ⟨classRates, hclassC, perWidth⟩ := perL L positiveLayers
  have key : widthReal ^ (1 / 180 : ℝ) = (2 * 3125 * 2 ^ 33 * M)⁻¹ := by
    rw [hwidthEq, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * 3125 * 2 ^ 33 * M),
      show (-(180 : ℝ)) * (1 / 180 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have atomSmall64 : ((3125 * 2 ^ 33 : ℝ) * classRates.C) * widthReal ^ (1 / 180 : ℝ) ≤
      1 / 2 := by
    rw [hclassC, key]
    have hBpos : (0 : ℝ) < 2 * 3125 * 2 ^ 33 * M := by positivity
    have hCM : (3125 * 2 ^ 33 : ℝ) * C ≤ (3125 * 2 ^ 33 : ℝ) * M :=
      mul_le_mul_of_nonneg_left hC_le_M (by norm_num)
    calc ((3125 * 2 ^ 33 : ℝ) * C) * (2 * 3125 * 2 ^ 33 * M)⁻¹
        = ((3125 * 2 ^ 33 : ℝ) * C) / (2 * 3125 * 2 ^ 33 * M) := by rw [div_eq_mul_inv]
      _ ≤ ((3125 * 2 ^ 33 : ℝ) * M) / (2 * 3125 * 2 ^ 33 * M) :=
          div_le_div_of_nonneg_right hCM hBpos.le
      _ = 1 / 2 := by field_simp
  have atomSmall63 : ((3125 * 2 ^ 33 : ℝ) * classRates.C) * widthReal ^ (1 / 9 : ℝ) ≤
      1 / 2 := by
    have mono : widthReal ^ (1 / 9 : ℝ) ≤ widthReal ^ (1 / 180 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_ge widthPositive widthSmall.le
      norm_num
    calc ((3125 * 2 ^ 33 : ℝ) * classRates.C) * widthReal ^ (1 / 9 : ℝ)
        ≤ ((3125 * 2 ^ 33 : ℝ) * classRates.C) * widthReal ^ (1 / 180 : ℝ) :=
          mul_le_mul_of_nonneg_left mono
            (mul_nonneg (by norm_num) classRates.C_positive.le)
      _ ≤ 1 / 2 := atomSmall64
  set C14 : ℝ := 5 * classRates.C13 + 1 with hC14eq
  have positiveC14 : 0 < C14 := by
    rw [hC14eq]
    linarith [classRates.C13_positive]
  have hierarchy : 1 / C14 < 1 / (5 * classRates.C13) := by
    rw [hC14eq]
    exact one_div_lt_one_div_of_lt (by linarith [classRates.C13_positive])
      (by linarith [classRates.C13_positive])
  refine ⟨C14, positiveC14, ?_⟩
  intro paymentWidth paymentBound
  have paymentPositive : (0 : ℝ) < (paymentWidth.1 : ℝ) := NNReal.coe_pos.mpr paymentWidth.2
  have paymentSmall : (paymentWidth.1 : ℝ) < 1 := paymentBound.trans_lt widthSmall
  obtain ⟨rateEpsilon0, ratePositive, rates⟩ :=
    perWidth (paymentWidth.1 : ℝ) paymentPositive paymentSmall
  obtain ⟨eps62, pos62, p62⟩ :=
    exists_pos_blueprintActualCoveredProposition62_atPaymentWidth_of_rootedPositiveUniformCandidateRateProducer
      d L Gamma hd T beta A B0 classRates widthReal C14 widthPositive widthSmall positiveC14
      atomSmall63 atomSmall64 hierarchy
      (paymentWidth.1 : ℝ) paymentPositive paymentBound rateEpsilon0 ratePositive nonnegativeT
      positiveBeta rates
  refine ⟨min eps62 (Real.exp (-((Gamma : ℝ) + 2))), lt_min pos62 (Real.exp_pos _), ?_⟩
  intro parameters compatible sameL sameGamma small widthLe gridBound two f0 finite q regularity
    solution maxwellian standing
  have small62 : parameters.epsilon ≤ eps62 := small.trans (min_le_left _ _)
  have smallExp : parameters.epsilon ≤ Real.exp (-((Gamma : ℝ) + 2)) :=
    small.trans (min_le_right _ _)
  have logSmall : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon| := by
    rw [sameGamma]
    have logLe : Real.log parameters.epsilon ≤ -((Gamma : ℝ) + 2) := by
      have bound := Real.log_le_log parameters.epsilon_positive smallExp
      rwa [Real.log_exp] at bound
    have logNeg : Real.log parameters.epsilon < 0 :=
      Real.log_neg parameters.epsilon_positive parameters.epsilon_lt_one
    rw [abs_of_neg logNeg]
    linarith
  have widthLeReal : (parameters.tau.1 : ℝ) ≤ (paymentWidth.1 : ℝ) :=
    NNReal.coe_le_coe.mpr widthLe
  exact p62 parameters compatible sameL sameGamma small62 logSmall widthLeReal gridBound two f0
    finite q regularity solution maxwellian standing

/-- **Proposition 6.2 holds in the printed order** (`L` large, `C14` after
`L`, `ε0` after the layer width `τ`), with (6.4) at the physical width:
`‖Err₁(ℓτ)‖ ≤ τ^(Λ_ℓ/10)` (the default width of `BlueprintActualEquation64`).
The conclusion is the body of `BlueprintActualCoveredProposition62 parameters
hd two f0 finite beta C14 q`. -/
theorem blueprintActualCoveredProposition62_atLayerWidth_holds (d Gamma : ℕ) (hd : 2 ≤ d)
    (T beta A B0 : ℝ) (nonnegativeT : 0 ≤ T) (positiveBeta : 0 < beta)
    (nonnegativeA : 0 ≤ A) (nonnegativeB0 : 0 ≤ B0) :
    ∃ L0 : ℕ, 1 ≤ L0 ∧
      ∀ L : ℕ, L0 ≤ L →
        ∃ C14 : ℝ, 0 < C14 ∧
          ∀ tau : PositiveLayerWidth, (L : ℝ) * (tau.1 : ℝ) ≤ T →
            ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
              ∀ parameters : Proposition325Parameters,
                parameters.DimensionCompatible d → parameters.L = L →
                parameters.Gamma = Gamma → parameters.epsilon ≤ epsilon0 →
                parameters.tau = tau →
                ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
                  (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
                  (q : TimeDependentDensity d),
                  TheoremOneClassicalInitialRegularity beta B0 f0 →
                  FiniteIntervalClassicalBoltzmannSolution T f0 q →
                  maxwellianEssSupBound beta A q T →
                  (∀ t ∈ paperSolutionTimeInterval T,
                    BolNormBounded beta (q t)
                      (theoremOneSpatialEssentialDensityCoefficient beta T A B0 d).toReal) →
                  ∀ ell : PositiveCumulantLayerIndex parameters.L,
                    ActualCoveredProposition61Before parameters hd two f0 finite beta q ell.1 →
                    BlueprintActualEquation63 parameters hd two f0 finite C14 ell ∧
                      BlueprintActualEquation64 parameters hd two f0 ell := by
  obtain ⟨widthBound, widthPositive, _widthSmall, atWidth⟩ :=
    blueprintActualCoveredProposition62_holds d Gamma hd T beta A B0 nonnegativeT positiveBeta
      nonnegativeA nonnegativeB0
  refine ⟨⌈T / widthBound⌉₊ + 1, Nat.le_add_left 1 _, ?_⟩
  intro L layers
  have positiveLayers : 1 ≤ L := le_trans (Nat.le_add_left 1 _) layers
  obtain ⟨C14, positiveC14, atPayment⟩ := atWidth L positiveLayers
  refine ⟨C14, positiveC14, ?_⟩
  intro tau horizon
  -- `L > T / Δ0`, so `L τ ≤ T < L Δ0` and the physical width is below `Δ0`.
  have tauSmall : (tau.1 : ℝ) ≤ widthBound := by
    have layersPositive : (0 : ℝ) < (L : ℝ) := by exact_mod_cast positiveLayers
    have ceilBound : T / widthBound < (L : ℝ) := by
      calc T / widthBound ≤ (⌈T / widthBound⌉₊ : ℝ) := Nat.le_ceil _
        _ < (⌈T / widthBound⌉₊ : ℝ) + 1 := lt_add_one _
        _ ≤ (L : ℝ) := by exact_mod_cast layers
    have horizonLt : T < (L : ℝ) * widthBound := by
      rw [div_lt_iff₀ widthPositive] at ceilBound
      exact ceilBound
    exact (lt_of_mul_lt_mul_left (horizon.trans_lt horizonLt) layersPositive.le).le
  obtain ⟨epsilon0, positiveEpsilon, bound⟩ := atPayment tau tauSmall
  refine ⟨epsilon0, positiveEpsilon, ?_⟩
  intro parameters compatible sameL sameGamma small sameTau two f0 finite q regularity solution
    maxwellian standing
  subst sameTau
  have gridBound : nativeGridTime parameters parameters.L ≤ T := by
    show ((((parameters.L : ℝ≥0) * parameters.tau.1 : ℝ≥0)) : ℝ) ≤ T
    rw [NNReal.coe_mul, NNReal.coe_natCast, sameL]
    exact horizon
  exact bound parameters compatible sameL sameGamma small le_rfl gridBound two f0 finite q
    regularity solution maxwellian standing

/-- **The actual (6.3) and (6.4) hold for every Theorem 1 datum**: the
induction hypothesis of Proposition 6.2 and the standing bound (1.29) are
discharged by the proved covered Proposition 6.1, for the representative `q`
of the solution that it produces. Since `E_H` and `Err₁` are built from `f0`
alone, the conclusion does not mention `q`. Printed order as in
`blueprintActualCoveredProposition62_atLayerWidth_holds`; the layer threshold
also dominates the Proposition 6.1 one. -/
theorem actualEquations63And64_holds (d Gamma : ℕ) (hd : 2 ≤ d) (positiveGamma : 1 ≤ Gamma)
    (T beta A B0 : ℝ) (nonnegativeT : 0 ≤ T) (positiveBeta : 0 < beta)
    (nonnegativeA : 0 ≤ A) (nonnegativeB0 : 0 ≤ B0) :
    ∃ L0 : ℕ, 1 ≤ L0 ∧
      ∀ L : ℕ, L0 ≤ L →
        ∃ C14 : ℝ, 0 < C14 ∧
          ∀ tau : PositiveLayerWidth, (L : ℝ) * (tau.1 : ℝ) ≤ T →
            ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
              ∀ (f0 : OneParticleProbabilityDensity d) (f : TimeDependentDensity d),
                TheoremOneClassicalInitialRegularity beta B0 f0 →
                FiniteIntervalClassicalBoltzmannSolution T f0 f →
                maxwellianEssSupBound beta A f T →
                ∀ parameters : Proposition325Parameters,
                  parameters.DimensionCompatible d → parameters.L = L →
                  parameters.Gamma = Gamma → parameters.epsilon ≤ epsilon0 →
                  parameters.tau = tau →
                  ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
                    (finite : ∀ point, f0 point ≠ ⊤)
                    (ell : PositiveCumulantLayerIndex parameters.L),
                    BlueprintActualEquation63 parameters hd two f0 finite C14 ell ∧
                      BlueprintActualEquation64 parameters hd two f0 ell := by
  obtain ⟨L062, positiveL062, p62⟩ :=
    blueprintActualCoveredProposition62_atLayerWidth_holds d Gamma hd T beta A B0 nonnegativeT
      positiveBeta nonnegativeA nonnegativeB0
  obtain ⟨L061, positiveL061, epsilon61, positive61, p61⟩ :=
    namedActualCoveredThroughProducerRestrictedGamma_holds d Gamma hd positiveGamma T beta A B0
      nonnegativeT positiveBeta
  refine ⟨max L061 L062, le_max_of_le_left positiveL061, ?_⟩
  intro L layers
  have layers61 : L061 ≤ L := le_of_max_le_left layers
  have layers62 : L062 ≤ L := le_of_max_le_right layers
  obtain ⟨C14, positiveC14, atTau⟩ := p62 L layers62
  refine ⟨C14, positiveC14, ?_⟩
  intro tau horizon
  obtain ⟨epsilon62, positive62, bound⟩ := atTau tau horizon
  refine ⟨min epsilon62 (epsilon61 ⟨L, layers61⟩), lt_min positive62 (positive61 _), ?_⟩
  intro f0 f regularity solution maxwellian parameters compatible sameL sameGamma small sameTau
    two finite ell
  obtain ⟨q, qSolution, _qMeasurable, qAE, qStanding, through⟩ :=
    p61 f0 f regularity solution maxwellian
  have qMaxwellian : maxwellianEssSupBound beta A q T :=
    (maxwellianEssSupBound_congr_ae (d := d) (beta := beta) (A := A) (T := T)
      (f := f) (g := q) (fun t ht => (qAE t ht).symm)).mp maxwellian
  have gridBound : nativeGridTime parameters parameters.L ≤ T := by
    show ((((parameters.L : ℝ≥0) * parameters.tau.1 : ℝ≥0)) : ℝ) ≤ T
    rw [NNReal.coe_mul, NNReal.coe_natCast, sameL, sameTau]
    exact horizon
  have throughL := through ⟨L, layers61⟩ parameters compatible sameL sameGamma
    (small.trans (min_le_right _ _)) gridBound two finite
  have before : ActualCoveredProposition61Before parameters hd two f0 finite beta q ell.1 := {
    ell_le := (Finset.mem_Icc.mp ell.2).2
    measurable := fun k earlier => throughL.measurable k
      (earlier.le.trans (Finset.mem_Icc.mp ell.2).2)
    actualAE := fun k earlier => throughL.actualAE k
      (earlier.le.trans (Finset.mem_Icc.mp ell.2).2)
    bound := fun k earlier => throughL.bound k
      (earlier.le.trans (Finset.mem_Icc.mp ell.2).2) }
  exact bound parameters compatible sameL sameGamma (small.trans (min_le_left _ _)) sameTau two
    f0 finite q regularity qSolution qMaxwellian qStanding ell before

end

end Boltzmann.Main
