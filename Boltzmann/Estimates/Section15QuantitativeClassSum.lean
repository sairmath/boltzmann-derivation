module

public import Boltzmann.Estimates.Section15QuantitativeCountGrouping
public import Boltzmann.Estimates.Section15QuantitativeSum

/-!
# One layer of the Proposition 6.3 class sum, from the count and a class rate

Source: arXiv:2408.07818v3, printed page 178 (proof of Proposition 6.3:
"the number of choices for layers `M_ℓ'` (`ℓ' ≤ ℓ - 1`), initial links and
merging top and bottom ends, is bounded by `C^|M| |log ε|^(C* ρ)`" and "the
number of choices of `M_ℓ` is bounded by `C^|M| · |log ε|^(C*(1+κ))`", then
"by the same proof of Proposition 6.2 ... Proposition 6.3 holds, provided
...") and printed pages 85 and 90 ((9.52)--(9.53), Part 5).

The truncation-error classes of one layer with `r(M) = H` are grouped by their
profile `(m, ρ', κ)` with the proved multiplicity
`truncation_classSum_le_counted_fiberSup`.  If every class weight is at most
the per-class rate

  `ε^(2υ/5) · (A w^(1/9))^m · (|log ε|^L ε^c)^(ρ'+κ) · |log ε|^K₀`

(the form the lower bound (15.2') gives through the Section 9.2 analysis, with
`w` the numerical time width), then the whole class sum is at most `ε^(υ/3)`
below one threshold chosen from the constants alone, before the parameter
record, the width, the roots and the classes.

The per-class rate is an explicit named premise (`rate`): it is the
Section 9.2 analysis applied to the Chapter 15 operation sequences and is NOT
proved here.  The counting is proved (`Section15QuantitativeCount`); the
scalar summation is proved below.  This is not Proposition 6.3: the layer sum
of (3.20), the error term, the particle-large branch and the rate itself are
separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeClassSum

open Classical Boltzmann.Molecule Boltzmann.Estimates.Section15QuantitativeCount
open scoped ENNReal BigOperators

noncomputable section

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

/-- The scalar sum over distinct profiles `(m, ρ', κ)`.  The threshold is
chosen from the constants alone, before the width and the profiles. -/
theorem exists_pos_truncation_triple_sum_le
    (d : ℕ) (atomConstant widthMax logPower rootLogPower c multiplier : ℝ)
    (atomNonnegative : 0 ≤ atomConstant)
    (atomSmall : atomConstant * widthMax ^ (1 / 9 : ℝ) ≤ 1 / 2)
    (cPositive : 0 < c) (multiplierNonnegative : 0 ≤ multiplier) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ ∀ epsilon : ℝ,
      0 < epsilon → epsilon ≤ epsilon0 → ∀ width : ℝ,
      0 < width → width ≤ widthMax → ∀ profiles : Finset (ℕ × ℕ × ℕ),
      multiplier * |Real.log epsilon| ^ rootLogPower *
          (∑ p ∈ profiles,
            epsilon ^ (2 * initialLinkUpsilon d / 5) *
              (atomConstant * width ^ (1 / 9 : ℝ)) ^ p.1 *
              (|Real.log epsilon| ^ logPower * epsilon ^ c) ^ (p.2.1 + p.2.2)) ≤
        epsilon ^ (initialLinkUpsilon d / 3) := by
  obtain ⟨logThreshold, logPositive, logBound⟩ :=
    exists_pos_ennreal_const_mul_absLog_rpow_mul_rpow_le_rpow
      (ENNReal.ofReal 2) ENNReal.ofReal_ne_top logPower c 0 cPositive
  obtain ⟨powerThreshold, powerPositive, powerBound⟩ :=
    exists_pos_ennreal_const_mul_absLog_rpow_mul_rpow_le_rpow
      (ENNReal.ofReal (8 * multiplier)) ENNReal.ofReal_ne_top rootLogPower
      (2 * initialLinkUpsilon d / 5) (initialLinkUpsilon d / 3)
      (by have := initialLinkUpsilon_pos d; linarith)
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
      epsilon ^ (2 * initialLinkUpsilon d / 5) ≤ epsilon ^ (initialLinkUpsilon d / 3) := by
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
    _ ≤ epsilon ^ (initialLinkUpsilon d / 3) := powerReal

section ClassSum

/-- The per-class rate of the `ρ(M_ℓ) > Γ` branch at profile `(m, ρ', κ)`. -/
def classRate (parameters : Proposition325Parameters) (d : ℕ) (rateConstant width logPower rootLogPower c : ℝ)
    (profile : ℕ × ℕ × ℕ) : ℝ :=
  parameters.epsilon ^ (2 * initialLinkUpsilon d / 5) *
    (rateConstant * width ^ (1 / 9 : ℝ)) ^ profile.1 *
    (|Real.log parameters.epsilon| ^ logPower * parameters.epsilon ^ c) ^
      (profile.2.1 + profile.2.2) *
    |Real.log parameters.epsilon| ^ rootLogPower

/-- **One layer of the class sum.**  Counted classes with the named per-class
rate sum to at most `ε^(υ/3)`, provided the scalar profile sums obey the bound
that `exists_pos_truncation_triple_sum_le` supplies below its threshold. -/
theorem truncation_classSum_le_of_rate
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
    (rateConstant width logPower rootLogPower c : ℝ)
    (rateNonnegative : 0 ≤ rateConstant) (widthPositive : 0 < width)
    (rate : ∀ target, weight target ≤ ENNReal.ofReal
      (classRate parameters d rateConstant width logPower rootLogPower c
        (truncationProfile (classOf target))))
    (scalar : ∀ profiles : Finset (ℕ × ℕ × ℕ),
      1 * |Real.log parameters.epsilon| ^ ((Kc : ℝ) + rootLogPower) *
          (∑ p ∈ profiles,
            parameters.epsilon ^ (2 * initialLinkUpsilon d / 5) *
              ((3125 * 2 ^ 33 : ℝ) * rateConstant * width ^ (1 / 9 : ℝ)) ^ p.1 *
              (|Real.log parameters.epsilon| ^ ((Kc : ℝ) + logPower) *
                parameters.epsilon ^ c) ^ (p.2.1 + p.2.2)) ≤
        parameters.epsilon ^ (initialLinkUpsilon d / 3)) :
    (∑ target, weight target) ≤
      ENNReal.ofReal (parameters.epsilon ^ (initialLinkUpsilon d / 3)) := by
  set q := |Real.log parameters.epsilon| with qDef
  set ε := parameters.epsilon with εDef
  have εPositive : 0 < ε := parameters.epsilon_positive
  have qOne : 1 ≤ q := by
    have := Nat.cast_nonneg (α := ℝ) parameters.Gamma
    linarith
  have qPositive : 0 < q := lt_of_lt_of_le one_pos qOne
  set K := truncationCountingExponent parameters h with KDef
  -- the grouped count
  have grouped := truncation_classSum_le_counted_fiberSup parameters dimension small ell
    predicate clauses H h labels classOf injective weight
  set S := Finset.univ.image fun target => truncationProfile (classOf target) with SDef
  -- each fiber supremum is at most the rate of its profile
  have fiberSup (profile : ℕ × ℕ × ℕ) :
      (Finset.univ.filter fun target => truncationProfile (classOf target) = profile).sup
          weight ≤
        ENNReal.ofReal (classRate parameters d rateConstant width logPower rootLogPower c
          profile) := by
    apply Finset.sup_le
    intro target member
    have same := (Finset.mem_filter.mp member).2
    rw [← same]
    exact rate target
  -- one profile term, as a real number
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
  -- assemble
  calc
    (∑ target, weight target)
        ≤ ∑ profile ∈ S, ENNReal.ofReal ((3125 * 2 ^ 33 : ℝ) ^ profile.1 *
            q ^ (K * (profile.2.1 + 1 + profile.2.2))) *
          (Finset.univ.filter fun target => truncationProfile (classOf target) = profile).sup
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
    _ ≤ ENNReal.ofReal (ε ^ (initialLinkUpsilon d / 3)) :=
        ENNReal.ofReal_le_ofReal (scalar S)

/-- **One layer, threshold first.**  The threshold depends only on the
dimension, the counting exponent bound `Kc`, the rate constants and the
maximal width; every parameter record below it, every width up to the maximum
and every injective family of counted classes with the named rate obey the
bound `ε^(υ/3)`. -/
theorem exists_pos_truncation_classSum_le (d Kc : ℕ)
    (rateConstant widthMax logPower rootLogPower c : ℝ)
    (rateNonnegative : 0 ≤ rateConstant)
    (atomSmall : (3125 * 2 ^ 33 : ℝ) * rateConstant * widthMax ^ (1 / 9 : ℝ) ≤ 1 / 2)
    (cPositive : 0 < c) :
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
          (∀ target, weight target ≤ ENNReal.ofReal
            (classRate parameters d rateConstant width logPower rootLogPower c
              (truncationProfile (classOf target)))) →
          (∑ target, weight target) ≤
            ENNReal.ofReal (parameters.epsilon ^ (initialLinkUpsilon d / 3)) := by
  obtain ⟨epsilon0, positive0, scalarBound⟩ :=
    exists_pos_truncation_triple_sum_le d ((3125 * 2 ^ 33 : ℝ) * rateConstant) widthMax
      ((Kc : ℝ) + logPower) ((Kc : ℝ) + rootLogPower) c 1
      (by positivity) atomSmall cPositive zero_le_one
  refine ⟨epsilon0, positive0, ?_⟩
  intro parameters dimension small ell predicate clauses H h labels epsilonSmall countExponent
    width widthPositive widthBound ι _ classOf injective weight rate
  exact truncation_classSum_le_of_rate parameters dimension small ell predicate clauses H h
    labels d classOf injective weight Kc countExponent rateConstant width logPower rootLogPower c
    rateNonnegative widthPositive rate
    (scalarBound parameters.epsilon parameters.epsilon_positive epsilonSmall width widthPositive
      widthBound)

end ClassSum

end
end Boltzmann.Estimates.Section15QuantitativeClassSum
