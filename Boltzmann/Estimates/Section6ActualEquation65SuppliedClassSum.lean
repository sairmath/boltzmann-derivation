module

public import Boltzmann.Estimates.Section15SuppliedClassRate

/-!
# One layer of the (6.5) class sum over the supplied classes, with slack

Locked source: arXiv:2408.07818v3, printed page 178 (proof of Proposition 6.3 assuming
Proposition 15.1: "the number of choices ... is bounded by `C^|M| |log ε|^(C* ρ)`", then
"by the same proof of Proposition 6.2 ... Proposition 6.3 holds, provided ... (15.2)") and
printed pages 85 and 90 ((9.52)–(9.53), Part 5).

The (3.20) readback over the supplied classes
(`Section15ClassCoverage.exists_pos_actualErrorCorrelation_le_fullLayerSuppliedClassPLUSSum_fixedScales`)
bounds the actual (6.5) correlation by twice the sum, over the `L` prior sectors, of the
supplied-class layer mass and the previous-residual mass.  The published one-layer class
sum (`Section15QuantitativeClassSum.exists_pos_truncation_classSum_le`) pays one layer by
`ε^(υ/3)`, the target of (6.5) itself, which leaves no room for the factor two and the `L`
layers.  The per-class rate `ε^(2υ/5) · …` has room: this module reruns the scalar sum and
the class sum with any target exponent below `2υ/5`, and fixes the slack exponent
`11υ/30 ∈ (υ/3, 2υ/5)`.

## What is proved

* `exists_pos_truncation_triple_sum_le_target`, `truncation_classSum_le_of_rate_target`,
  `exists_pos_truncation_classSum_le_target`: the published scalar sum and class sum
  (`exists_pos_truncation_triple_sum_le`, `truncation_classSum_le_of_rate`,
  `exists_pos_truncation_classSum_le`) with the target exponent `υ/3` replaced by any
  `target < 2υ/5`; the proofs are the published ones;
* `equation65CountingExponent` and `truncationCountingExponent_one_eq`: the counting exponent
  at root-label exponent `1` reads only `d, L, Γ`;
* `equation65SlackExponent d = 11υ/30`, strictly between `υ/3` and `2υ/5`;
* `exists_pos_actualFullTruncationSuppliedClassPLUSLayerMass_le_slack`: below one threshold
  fixed from `d, L, Γ` and the rate constants (before the width, the parameter block, the
  initial law and the roots), the supplied-class layer mass of every prior sector is at most
  `ε^(11υ/30)` whenever every supplied whole class of its layer obeys the root-scaled
  page-178 class rate at a width `0 < width ≤ widthMax` (the conclusion of
  `Section15SuppliedClassRate`).

## Nonclaims

The per-class rate is a hypothesis here; it is not proved.  No residual mass, no
Proposition 6.3 and no (6.5) is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6ActualEquation65SuppliedClassSum

open Classical Boltzmann.Molecule Boltzmann.Statistical Boltzmann.HardSphere
open Boltzmann.Estimates.Section15QuantitativeCount
open Boltzmann.Estimates.Section15QuantitativeClassSum
open Boltzmann.Estimates.Section15ClassCoverage
open Boltzmann.Estimates.Section15ActualFullTruncationCountClassBridge
open Boltzmann.Estimates.Section6ActualPositiveLayerTruncationClassReadback
open Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualMeasurableLayerApproximation
open Boltzmann.Estimates.Section15SuppliedClassRateStatement
  (rootScaled_suppliedIndicator_le_classRate)
open scoped ENNReal BigOperators

noncomputable section

/-! ## The scalar sum with a general target -/

/-- Restatement of the published private `finite_half_triple_sum_le_eight`. -/
private theorem finite_half_triple_sum_le_eight (profiles : Finset (ℕ × ℕ × ℕ)) :
    (∑ p ∈ profiles, (1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2.1 * (1 / 2 : ℝ) ^ p.2.2) ≤ 8 := by
  have geom (s : Finset ℕ) : (∑ n ∈ s, (1 / 2 : ℝ) ^ n) ≤ 2 := by
    have := summable_geometric_two.sum_le_tsum s (fun _ _ => by positivity)
    rwa [tsum_geometric_two] at this
  let A := profiles.image Prod.fst
  let B := profiles.image (fun p => p.2.1)
  let C := profiles.image (fun p => p.2.2)
  calc
    _ ≤ ∑ p ∈ A ×ˢ (B ×ˢ C), (1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2.1 * (1 / 2 : ℝ) ^ p.2.2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p member
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst member,
          Finset.mem_product.mpr ⟨Finset.mem_image_of_mem (fun p => p.2.1) member,
            Finset.mem_image_of_mem (fun p => p.2.2) member⟩⟩
      · intro _ _ _
        positivity
    _ = ∑ m ∈ A, ∑ rk ∈ B ×ˢ C,
          (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ rk.1 * (1 / 2 : ℝ) ^ rk.2 :=
      Finset.sum_product _ _ _
    _ = ∑ m ∈ A, (1 / 2 : ℝ) ^ m * ∑ rk ∈ B ×ˢ C, (1 / 2 : ℝ) ^ rk.1 * (1 / 2 : ℝ) ^ rk.2 := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun rk _ => ?_
      ring
    _ = (∑ m ∈ A, (1 / 2 : ℝ) ^ m) *
          ∑ rk ∈ B ×ˢ C, (1 / 2 : ℝ) ^ rk.1 * (1 / 2 : ℝ) ^ rk.2 :=
      (Finset.sum_mul _ _ _).symm
    _ = (∑ m ∈ A, (1 / 2 : ℝ) ^ m) * ((∑ r ∈ B, (1 / 2 : ℝ) ^ r) *
          (∑ k ∈ C, (1 / 2 : ℝ) ^ k)) := by
      congr 1
      rw [Finset.sum_mul_sum, Finset.sum_product]
    _ ≤ 2 * (2 * 2) := by
      apply mul_le_mul (geom A) (mul_le_mul (geom B) (geom C) (by positivity) (by norm_num))
        (by positivity) (by norm_num)
    _ = 8 := by norm_num

/-- **The scalar sum over distinct profiles, any target below `2υ/5`.**  The published
`exists_pos_truncation_triple_sum_le` with the target exponent `υ/3` replaced by any
`target < 2υ/5`.  The threshold is chosen from the constants alone, before the width and
the profiles. -/
theorem exists_pos_truncation_triple_sum_le_target
    (d : ℕ) (atomConstant widthMax logPower rootLogPower c multiplier target : ℝ)
    (atomNonnegative : 0 ≤ atomConstant)
    (atomSmall : atomConstant * widthMax ^ (1 / 9 : ℝ) ≤ 1 / 2)
    (cPositive : 0 < c) (multiplierNonnegative : 0 ≤ multiplier)
    (targetBelow : target < 2 * initialLinkUpsilon d / 5) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ ∀ epsilon : ℝ,
      0 < epsilon → epsilon ≤ epsilon0 → ∀ width : ℝ,
      0 < width → width ≤ widthMax → ∀ profiles : Finset (ℕ × ℕ × ℕ),
      multiplier * |Real.log epsilon| ^ rootLogPower *
          (∑ p ∈ profiles,
            epsilon ^ (2 * initialLinkUpsilon d / 5) *
              (atomConstant * width ^ (1 / 9 : ℝ)) ^ p.1 *
              (|Real.log epsilon| ^ logPower * epsilon ^ c) ^ (p.2.1 + p.2.2)) ≤
        epsilon ^ target := by
  obtain ⟨logThreshold, logPositive, logBound⟩ :=
    exists_pos_ennreal_const_mul_absLog_rpow_mul_rpow_le_rpow
      (ENNReal.ofReal 2) ENNReal.ofReal_ne_top logPower c 0 cPositive
  obtain ⟨powerThreshold, powerPositive, powerBound⟩ :=
    exists_pos_ennreal_const_mul_absLog_rpow_mul_rpow_le_rpow
      (ENNReal.ofReal (8 * multiplier)) ENNReal.ofReal_ne_top rootLogPower
      (2 * initialLinkUpsilon d / 5) target targetBelow
  refine ⟨min logThreshold powerThreshold, lt_min logPositive powerPositive, ?_⟩
  intro epsilon positive small width widthPositive widthBound profiles
  have logSmall : epsilon ≤ logThreshold := small.trans (min_le_left _ _)
  have powerSmall : epsilon ≤ powerThreshold := small.trans (min_le_right _ _)
  have logReal : 2 * |Real.log epsilon| ^ logPower * epsilon ^ c ≤ 1 := by
    have bound := logBound epsilon positive logSmall
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (by positivity), Real.rpow_zero] at bound
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp bound
  have powerReal : 8 * multiplier * |Real.log epsilon| ^ rootLogPower *
      epsilon ^ (2 * initialLinkUpsilon d / 5) ≤ epsilon ^ target := by
    have bound := powerBound epsilon positive powerSmall
    rw [← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)] at bound
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp bound
  set a := atomConstant * width ^ (1 / 9 : ℝ) with aDef
  set b := |Real.log epsilon| ^ logPower * epsilon ^ c with bDef
  set base := epsilon ^ (2 * initialLinkUpsilon d / 5) with baseDef
  have aNonnegative : 0 ≤ a := mul_nonneg atomNonnegative (Real.rpow_nonneg widthPositive.le _)
  have aSmall : a ≤ 1 / 2 := by
    refine le_trans ?_ atomSmall
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow widthPositive.le widthBound (by norm_num)) atomNonnegative
  have bNonnegative : 0 ≤ b := by rw [bDef]; positivity
  have bSmall : b ≤ 1 / 2 := by rw [bDef]; linarith
  have baseNonnegative : 0 ≤ base := by rw [baseDef]; positivity
  have each (p : ℕ × ℕ × ℕ) :
      base * a ^ p.1 * b ^ (p.2.1 + p.2.2) ≤
        base * ((1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2.1 * (1 / 2 : ℝ) ^ p.2.2) := by
    have hb : b ^ (p.2.1 + p.2.2) ≤ (1 / 2 : ℝ) ^ p.2.1 * (1 / 2 : ℝ) ^ p.2.2 := by
      rw [pow_add]
      exact mul_le_mul (pow_le_pow_left₀ bNonnegative bSmall _)
        (pow_le_pow_left₀ bNonnegative bSmall _) (pow_nonneg bNonnegative _) (by positivity)
    have ha : a ^ p.1 ≤ (1 / 2 : ℝ) ^ p.1 := pow_le_pow_left₀ aNonnegative aSmall _
    calc
      base * a ^ p.1 * b ^ (p.2.1 + p.2.2)
          ≤ base * (1 / 2 : ℝ) ^ p.1 * ((1 / 2 : ℝ) ^ p.2.1 * (1 / 2 : ℝ) ^ p.2.2) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left ha baseNonnegative) hb
          (pow_nonneg bNonnegative _) (by positivity)
      _ = _ := by ring
  have sumBound :
      (∑ p ∈ profiles, base * a ^ p.1 * b ^ (p.2.1 + p.2.2)) ≤ 8 * base := calc
    _ ≤ ∑ p ∈ profiles, base * ((1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2.1 * (1 / 2 : ℝ) ^ p.2.2) :=
      Finset.sum_le_sum fun p _ => each p
    _ = base * ∑ p ∈ profiles, (1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2.1 * (1 / 2 : ℝ) ^ p.2.2 :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ base * 8 := mul_le_mul_of_nonneg_left (finite_half_triple_sum_le_eight profiles)
      baseNonnegative
    _ = 8 * base := by ring
  have prefactor : 0 ≤ multiplier * |Real.log epsilon| ^ rootLogPower := by positivity
  calc
    multiplier * |Real.log epsilon| ^ rootLogPower *
        (∑ p ∈ profiles, base * a ^ p.1 * b ^ (p.2.1 + p.2.2))
        ≤ multiplier * |Real.log epsilon| ^ rootLogPower * (8 * base) :=
      mul_le_mul_of_nonneg_left sumBound prefactor
    _ = 8 * multiplier * |Real.log epsilon| ^ rootLogPower * base := by ring
    _ ≤ epsilon ^ target := powerReal

/-! ## One layer of the class sum with a general target -/

/-- **One layer of the class sum, any target.**  The published
`truncation_classSum_le_of_rate` with the target exponent `υ/3` replaced by `target`:
counted classes with the named per-class rate sum to at most `ε^target`, provided the
scalar profile sums obey the bound `exists_pos_truncation_triple_sum_le_target` supplies. -/
theorem truncation_classSum_le_of_rate_target
    (parameters : Proposition325Parameters) (dimension : 1 ≤ parameters.scaleDimension)
    (small : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (predicate : InitialGainMolecule → Prop)
    (clauses : ∀ M, predicate M → TruncationCountClauses (parameters.fParameters ell) M)
    (H : Finset ℕ) (h : ℕ)
    (labels : (H.card : ℝ) ≤ |Real.log parameters.epsilon| ^ h) (d : ℕ)
    {ι : Type*} [Fintype ι] (classOf : ι → TruncationRootClass predicate H)
    (injective : Function.Injective classOf) (weight : ι → ℝ≥0∞)
    (Kc : ℕ) (countExponent : truncationCountingExponent parameters h ≤ Kc)
    (rateConstant width logPower rootLogPower c target : ℝ)
    (rateNonnegative : 0 ≤ rateConstant) (widthPositive : 0 < width)
    (rate : ∀ index, weight index ≤ ENNReal.ofReal
      (classRate parameters d rateConstant width logPower rootLogPower c
        (truncationProfile (classOf index))))
    (scalar : ∀ profiles : Finset (ℕ × ℕ × ℕ),
      1 * |Real.log parameters.epsilon| ^ ((Kc : ℝ) + rootLogPower) *
          (∑ p ∈ profiles,
            parameters.epsilon ^ (2 * initialLinkUpsilon d / 5) *
              ((3125 * 2 ^ 33 : ℝ) * rateConstant * width ^ (1 / 9 : ℝ)) ^ p.1 *
              (|Real.log parameters.epsilon| ^ ((Kc : ℝ) + logPower) *
                parameters.epsilon ^ c) ^ (p.2.1 + p.2.2)) ≤
        parameters.epsilon ^ target) :
    (∑ index, weight index) ≤ ENNReal.ofReal (parameters.epsilon ^ target) := by
  set q := |Real.log parameters.epsilon| with qDef
  set ε := parameters.epsilon with εDef
  have εPositive : 0 < ε := parameters.epsilon_positive
  have qOne : 1 ≤ q := by
    have := Nat.cast_nonneg (α := ℝ) parameters.Gamma
    linarith
  have qPositive : 0 < q := lt_of_lt_of_le one_pos qOne
  set K := truncationCountingExponent parameters h with KDef
  have grouped := truncation_classSum_le_counted_fiberSup parameters dimension small ell
    predicate clauses H h labels classOf injective weight
  set S := Finset.univ.image fun index => truncationProfile (classOf index) with SDef
  have fiberSup (profile : ℕ × ℕ × ℕ) :
      (Finset.univ.filter fun index => truncationProfile (classOf index) = profile).sup
          weight ≤
        ENNReal.ofReal (classRate parameters d rateConstant width logPower rootLogPower c
          profile) := by
    apply Finset.sup_le
    intro index member
    have same := (Finset.mem_filter.mp member).2
    rw [← same]
    exact rate index
  have term (profile : ℕ × ℕ × ℕ) :
      (3125 * 2 ^ 33 : ℝ) ^ profile.1 * q ^ (K * (profile.2.1 + 1 + profile.2.2)) *
          classRate parameters d rateConstant width logPower rootLogPower c profile ≤
        1 * q ^ ((Kc : ℝ) + rootLogPower) *
          (ε ^ (2 * initialLinkUpsilon d / 5) *
            ((3125 * 2 ^ 33 : ℝ) * rateConstant * width ^ (1 / 9 : ℝ)) ^ profile.1 *
            (q ^ ((Kc : ℝ) + logPower) * ε ^ c) ^ (profile.2.1 + profile.2.2)) := by
    obtain ⟨m, r, k⟩ := profile
    simp only
    have countPow : q ^ (K * (r + 1 + k)) ≤ q ^ (Kc * (r + 1 + k)) :=
      pow_le_pow_right₀ qOne (Nat.mul_le_mul_right _ countExponent)
    have split : q ^ (Kc * (r + 1 + k)) = q ^ (Kc : ℝ) * (q ^ (Kc : ℝ)) ^ (r + k) := by
      rw [Real.rpow_natCast, ← pow_mul, ← pow_add]
      congr 1
      ring
    have rpowAdd (x y : ℝ) : q ^ (x + y) = q ^ x * q ^ y := Real.rpow_add qPositive x y
    unfold classRate
    rw [← εDef, ← qDef]
    have nonnegRate : 0 ≤ ε ^ (2 * initialLinkUpsilon d / 5) *
        (rateConstant * width ^ (1 / 9 : ℝ)) ^ m *
        (q ^ logPower * ε ^ c) ^ (r + k) * q ^ rootLogPower := by positivity
    calc
      (3125 * 2 ^ 33 : ℝ) ^ m * q ^ (K * (r + 1 + k)) *
          (ε ^ (2 * initialLinkUpsilon d / 5) * (rateConstant * width ^ (1 / 9 : ℝ)) ^ m *
            (q ^ logPower * ε ^ c) ^ (r + k) * q ^ rootLogPower)
          ≤ (3125 * 2 ^ 33 : ℝ) ^ m * q ^ (Kc * (r + 1 + k)) *
          (ε ^ (2 * initialLinkUpsilon d / 5) * (rateConstant * width ^ (1 / 9 : ℝ)) ^ m *
            (q ^ logPower * ε ^ c) ^ (r + k) * q ^ rootLogPower) := by
        apply mul_le_mul_of_nonneg_right _ nonnegRate
        exact mul_le_mul_of_nonneg_left countPow (by positivity)
      _ = 1 * q ^ ((Kc : ℝ) + rootLogPower) *
          (ε ^ (2 * initialLinkUpsilon d / 5) *
            ((3125 * 2 ^ 33 : ℝ) * rateConstant * width ^ (1 / 9 : ℝ)) ^ m *
            (q ^ ((Kc : ℝ) + logPower) * ε ^ c) ^ (r + k)) := by
        rw [split, rpowAdd, rpowAdd]
        ring
  calc
    (∑ index, weight index)
        ≤ ∑ profile ∈ S, ENNReal.ofReal ((3125 * 2 ^ 33 : ℝ) ^ profile.1 *
            q ^ (K * (profile.2.1 + 1 + profile.2.2))) *
          (Finset.univ.filter fun index => truncationProfile (classOf index) = profile).sup
            weight := grouped
    _ ≤ ∑ profile ∈ S, ENNReal.ofReal ((3125 * 2 ^ 33 : ℝ) ^ profile.1 *
            q ^ (K * (profile.2.1 + 1 + profile.2.2))) *
          ENNReal.ofReal (classRate parameters d rateConstant width logPower rootLogPower c
            profile) := by
        gcongr with profile
        exact fiberSup profile
    _ = ENNReal.ofReal (∑ profile ∈ S, (3125 * 2 ^ 33 : ℝ) ^ profile.1 *
            q ^ (K * (profile.2.1 + 1 + profile.2.2)) *
          classRate parameters d rateConstant width logPower rootLogPower c profile) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        · refine Finset.sum_congr rfl fun profile _ => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
        · intro profile _
          unfold classRate
          positivity
    _ ≤ ENNReal.ofReal (∑ profile ∈ S, 1 * q ^ ((Kc : ℝ) + rootLogPower) *
          (ε ^ (2 * initialLinkUpsilon d / 5) *
            ((3125 * 2 ^ 33 : ℝ) * rateConstant * width ^ (1 / 9 : ℝ)) ^ profile.1 *
            (q ^ ((Kc : ℝ) + logPower) * ε ^ c) ^ (profile.2.1 + profile.2.2))) :=
        ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun profile _ => term profile)
    _ = ENNReal.ofReal (1 * q ^ ((Kc : ℝ) + rootLogPower) *
          (∑ profile ∈ S, ε ^ (2 * initialLinkUpsilon d / 5) *
            ((3125 * 2 ^ 33 : ℝ) * rateConstant * width ^ (1 / 9 : ℝ)) ^ profile.1 *
            (q ^ ((Kc : ℝ) + logPower) * ε ^ c) ^ (profile.2.1 + profile.2.2))) := by
        rw [Finset.mul_sum]
    _ ≤ ENNReal.ofReal (ε ^ target) :=
        ENNReal.ofReal_le_ofReal (scalar S)

/-- **One layer, threshold first, any target below `2υ/5`.**  The published
`exists_pos_truncation_classSum_le` with the target `υ/3` replaced by `target`; the
threshold depends only on `d`, the counting exponent bound `Kc`, the rate constants, the
maximal width and the target. -/
theorem exists_pos_truncation_classSum_le_target (d Kc : ℕ)
    (rateConstant widthMax logPower rootLogPower c target : ℝ)
    (rateNonnegative : 0 ≤ rateConstant)
    (atomSmall : (3125 * 2 ^ 33 : ℝ) * rateConstant * widthMax ^ (1 / 9 : ℝ) ≤ 1 / 2)
    (cPositive : 0 < c) (targetBelow : target < 2 * initialLinkUpsilon d / 5) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters) (_ : 1 ≤ parameters.scaleDimension)
        (_ : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|)
        (ell : PositiveCumulantLayerIndex parameters.L)
        (predicate : InitialGainMolecule → Prop)
        (_ : ∀ M, predicate M → TruncationCountClauses (parameters.fParameters ell) M)
        (H : Finset ℕ) (h : ℕ)
        (_ : (H.card : ℝ) ≤ |Real.log parameters.epsilon| ^ h),
        parameters.epsilon ≤ epsilon0 →
        truncationCountingExponent parameters h ≤ Kc →
        ∀ width : ℝ, 0 < width → width ≤ widthMax →
        ∀ {ι : Type} [Fintype ι] (classOf : ι → TruncationRootClass predicate H),
          Function.Injective classOf → ∀ weight : ι → ℝ≥0∞,
          (∀ index, weight index ≤ ENNReal.ofReal
            (classRate parameters d rateConstant width logPower rootLogPower c
              (truncationProfile (classOf index)))) →
          (∑ index, weight index) ≤ ENNReal.ofReal (parameters.epsilon ^ target) := by
  obtain ⟨epsilon0, positive0, scalarBound⟩ :=
    exists_pos_truncation_triple_sum_le_target d ((3125 * 2 ^ 33 : ℝ) * rateConstant) widthMax
      ((Kc : ℝ) + logPower) ((Kc : ℝ) + rootLogPower) c 1 target
      (by positivity) atomSmall cPositive zero_le_one targetBelow
  refine ⟨epsilon0, positive0, ?_⟩
  intro parameters dimension small ell predicate clauses H h labels epsilonSmall countExponent
    width widthPositive widthBound ι _ classOf injective weight rate
  exact truncation_classSum_le_of_rate_target parameters dimension small ell predicate clauses
    H h labels d classOf injective weight Kc countExponent rateConstant width logPower
    rootLogPower c target rateNonnegative widthPositive rate
    (scalarBound parameters.epsilon parameters.epsilon_positive epsilonSmall width widthPositive
      widthBound)

/-! ## The counting exponent and the slack exponent -/

/-- The class-sum counting exponent at root-label exponent `1`, as a function of `d`, `L`
and `Γ` alone. -/
def equation65CountingExponent (d L Gamma : ℕ) : ℕ :=
  let e := L + ((10 * d) ^ 2) ^ L * (1 + 20 * d) + 2 + 1
  let b := e + L + 3
  kappaCodeExponent e 1 (2 * Gamma) +
    ((e + 1) * L + (b + 3) * L + (b + 1 + 2) * L + (b + 1))

/-- `truncationCountingExponent` at root-label exponent `1` reads only `d`, `L` and `Γ`. -/
theorem truncationCountingExponent_one_eq {d L Gamma : ℕ}
    (parameters : Proposition325Parameters) (compatible : parameters.DimensionCompatible d)
    (sameL : parameters.L = L) (sameGamma : parameters.Gamma = Gamma) :
    truncationCountingExponent parameters 1 = equation65CountingExponent d L Gamma := by
  have dimension : parameters.scaleDimension = d := compatible
  simp only [truncationCountingExponent, equation65CountingExponent,
    Proposition325Parameters.proposition104SizeExponent,
    Proposition325Parameters.layerSizeExponent, Proposition325Parameters.maximalLayerExponent,
    dimension, sameL, sameGamma]

/-- The slack exponent `11υ/30` of one layer of the (6.5) class sum. -/
def equation65SlackExponent (d : ℕ) : ℝ :=
  11 * initialLinkUpsilon d / 30

/-- The slack exponent lies above the (6.5) target `υ/3`. -/
theorem initialLinkUpsilon_div_three_lt_equation65SlackExponent (d : ℕ) :
    initialLinkUpsilon d / 3 < equation65SlackExponent d := by
  have positive := initialLinkUpsilon_pos d
  unfold equation65SlackExponent
  linarith

/-- The slack exponent lies below the class-rate exponent `2υ/5`. -/
theorem equation65SlackExponent_lt (d : ℕ) :
    equation65SlackExponent d < 2 * initialLinkUpsilon d / 5 := by
  have positive := initialLinkUpsilon_pos d
  unfold equation65SlackExponent
  linarith

/-! ## One layer of the supplied-class sum -/

/-- **One layer of the supplied-class mass, with slack.**  Below one threshold fixed from
`d, L, Γ` and the rate constants of `Section15SuppliedClassRate` (before the width, the
parameter block, the initial law and the roots), the supplied-class layer mass of a prior
sector is at most `ε^(11υ/30)` whenever every supplied whole class of its layer obeys the
root-scaled page-178 class rate at a width `0 < width ≤ widthMax`.  The class count is the
published one (`truncation_classSum_le_counted_fiberSup` through `wholeClassMap`); the
unsupplied classes contribute nothing. -/
theorem exists_pos_actualFullTruncationSuppliedClassPLUSLayerMass_le_slack
    (d L Gamma : ℕ) (rateConstant widthMax logPower rootLogPower c : ℝ)
    (rateNonnegative : 0 ≤ rateConstant)
    (atomSmall : (3125 * 2 ^ 33 : ℝ) * rateConstant * widthMax ^ (1 / 9 : ℝ) ≤ 1 / 2)
    (cPositive : 0 < c) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters) (hd : 2 ≤ d),
        parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
        parameters.epsilon ≤ epsilon0 →
        (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon| →
        ∀ width : ℝ, 0 < width → width ≤ widthMax →
        ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
          (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
          (s : ℕ), (s : ℝ) ≤ |Real.log parameters.epsilon| →
        ∀ prior : Fin parameters.L,
          (∀ target : ActualPositiveTruncationWholeClass
              (parameters.fParameters (priorNextLayer parameters prior)) s,
            WholeClassTopSupplied d parameters.epsilon parameters.Gamma target →
            ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
                actualPositiveTruncationWholeClassPLUS parameters.epsilon
                  parameters.epsilon_positive parameters.tau
                  (actualMeasurableLayerApproximation parameters hd two f0 finite) .near
                  target ≤
              ENNReal.ofReal (classRate parameters d rateConstant width logPower
                rootLogPower c (wholeClassProfile target))) →
          actualFullTruncationSuppliedClassPLUSLayerMass parameters hd two f0 finite s prior ≤
            ENNReal.ofReal (parameters.epsilon ^ equation65SlackExponent d) := by
  obtain ⟨epsilon0, positive0, classSum⟩ :=
    exists_pos_truncation_classSum_le_target d (equation65CountingExponent d L Gamma)
      rateConstant widthMax logPower rootLogPower c (equation65SlackExponent d)
      rateNonnegative atomSmall cPositive (equation65SlackExponent_lt d)
  refine ⟨epsilon0, positive0, ?_⟩
  intro parameters hd compatible sameL sameGamma small gammaLog width widthPositive widthBound
    two f0 finite s logRange prior supplied
  have dimension : 1 ≤ parameters.scaleDimension := by
    have same : parameters.scaleDimension = d := compatible
    omega
  have labels : ((Finset.Icc 1 s).card : ℝ) ≤ |Real.log parameters.epsilon| ^ (1 : ℕ) := by
    rw [Nat.card_Icc, Nat.add_sub_cancel, pow_one]
    exact logRange
  haveI := wholeClass_finite parameters dimension gammaLog (priorNextLayer parameters prior) s
  letI := Fintype.ofFinite (ActualPositiveTruncationWholeClass
    (parameters.fParameters (priorNextLayer parameters prior)) s)
  have bound := classSum parameters dimension gammaLog (priorNextLayer parameters prior)
    (wholePredicate (parameters.fParameters (priorNextLayer parameters prior)))
    (fun M member => wholePredicate_clauses M member) (Finset.Icc 1 s) 1 labels small
    (truncationCountingExponent_one_eq parameters compatible sameL sameGamma).le
    width widthPositive widthBound wholeClassMap wholeClassMap_injective
    (fun target => ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
      (suppliedClasses d parameters (priorNextLayer parameters prior) s).indicator
        (actualPositiveTruncationWholeClassPLUS parameters.epsilon parameters.epsilon_positive
          parameters.tau (actualMeasurableLayerApproximation parameters hd two f0 finite) .near)
        target)
    (fun target => by
      rw [truncationProfile_wholeClassMap]
      exact rootScaled_suppliedIndicator_le_classRate parameters hd two f0 finite
        (priorNextLayer parameters prior) s
        (classRate parameters d rateConstant width logPower rootLogPower c) supplied target)
  unfold actualFullTruncationSuppliedClassPLUSLayerMass
  rw [← ENNReal.tsum_mul_left, tsum_fintype]
  exact bound

end
end Boltzmann.Estimates.Section6ActualEquation65SuppliedClassSum
