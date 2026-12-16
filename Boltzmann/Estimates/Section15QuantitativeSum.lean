module

public import Boltzmann.Estimates.Main
public import Boltzmann.Estimates.PageSixtyTwoCommonStepFiveLogRate
public import Boltzmann.Molecule.InitialLinkFactor

/-!
# The scalar class sum for Proposition 6.3

Source: arXiv:2408.07818v3, printed page 178 (proof of Proposition 6.3:
"By the same proof of Proposition 6.2 (in Section 9.2), we know that
Proposition 6.3 holds, provided ...") and printed pages 85 and 90 (equations
(9.52)--(9.53) and Part 5 of the proof of Proposition 6.2).

After the class multiplicities are counted, the truncation-error classes of
one layer with `r(M) = [s]` and `ρ(M_ℓ) > Γ` leave a sum over distinct
profiles `(m, R)`, where `m = |M|` and `R = ρ' + κ` (`ρ'` sums the layers
`ℓ' ≤ ℓ - 1` only and `κ` counts the root lines with an atom in `M_ℓ`).  With
the lower bound (15.2') each profile contributes at most

  `ε^(2υ/5) · (A τ^(1/9))^m · (|log ε|^K ε^c)^R`

times one profile-independent factor `N · |log ε|^K₀`: the factor `|log ε|^K₀`
carries the `1` in the printed counts `|log ε|^(C*(1+κ))`, and `N` carries the
remaining fixed multiplicities such as the number of layers.  This module
proves that this whole sum is at most `ε^(υ/3)` below one threshold that is
uniform in the profiles, the layer width `τ ≤ τ_max` and the number of roots.
Here `υ/3 = 3^(-d-2)` is the exponent of (6.5) (`mainEstimateBaseExponent_eq`).

Scalar only.  No class, count, integral, cut or physical source is used, and
nothing here asserts Proposition 6.3.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeSum
open Classical Boltzmann.Molecule
open scoped ENNReal BigOperators
noncomputable section

/-- `υ = 3^(-d-1) ≤ 1`. -/
theorem initialLinkUpsilon_le_one (d : ℕ) : initialLinkUpsilon d ≤ 1 := by
  unfold initialLinkUpsilon
  exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)

/-- The exponent `3^(-d-2)` of (6.3) and (6.5) is `υ/3`. -/
theorem mainEstimateBaseExponent_eq (d : ℕ) :
    mainEstimateBaseExponent d = initialLinkUpsilon d / 3 := by
  unfold mainEstimateBaseExponent initialLinkUpsilon
  rw [← Real.rpow_intCast, show ((-(d : ℤ) - 1 : ℤ) : ℝ) = -((d : ℝ) + 2) + 1 by
    push_cast; ring, Real.rpow_add (by norm_num), Real.rpow_one]
  field_simp

private theorem finite_half_double_sum_le_four (profiles : Finset (ℕ × ℕ)) :
    (∑ index ∈ profiles, (1 / 2 : ℝ) ^ index.1 * (1 / 2 : ℝ) ^ index.2) ≤ 4 := by
  have first := summable_geometric_two.sum_le_tsum (profiles.image Prod.fst)
    (fun _ _ => by positivity)
  have second := summable_geometric_two.sum_le_tsum (profiles.image Prod.snd)
    (fun _ _ => by positivity)
  rw [tsum_geometric_two] at first second
  calc
    _ ≤ ∑ index ∈ (profiles.image Prod.fst) ×ˢ (profiles.image Prod.snd),
        (1 / 2 : ℝ) ^ index.1 * (1 / 2 : ℝ) ^ index.2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro index member
        exact Finset.mem_product.mpr
          ⟨Finset.mem_image.mpr ⟨index, member, rfl⟩,
            Finset.mem_image.mpr ⟨index, member, rfl⟩⟩
      · intro _ _ _
        positivity
    _ = (∑ m ∈ profiles.image Prod.fst, (1 / 2 : ℝ) ^ m) *
        (∑ rho ∈ profiles.image Prod.snd, (1 / 2 : ℝ) ^ rho) := by
      rw [Finset.sum_product]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]
    _ ≤ 2 * 2 := mul_le_mul first second (by positivity) (by norm_num)
    _ = 4 := by norm_num

/-- The truncation-class sum of Proposition 6.3 in the `ρ(M_ℓ) > Γ` branch.
`multiplier` and `rootLogPower` are the profile-independent factors; the
geometric factors are the atom factor `A τ^(1/9)` and the `(ρ' + κ)` factor
`|log ε|^K ε^c` coming from (15.2').  The threshold is chosen before `τ`,
the profiles and the roots. -/
theorem exists_pos_truncation_double_sum_le
    (d : ℕ) (atomConstant tauMax logPower rootLogPower c multiplier : ℝ)
    (atomNonnegative : 0 ≤ atomConstant)
    (atomSmall : atomConstant * tauMax ^ (1 / 9 : ℝ) ≤ 1 / 2)
    (cPositive : 0 < c) (multiplierNonnegative : 0 ≤ multiplier) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ ∀ epsilon : ℝ,
      0 < epsilon → epsilon ≤ epsilon0 → ∀ tau : ℝ,
      0 < tau → tau ≤ tauMax → ∀ profiles : Finset (ℕ × ℕ),
      multiplier * |Real.log epsilon| ^ rootLogPower *
          (∑ index ∈ profiles,
            epsilon ^ (2 * initialLinkUpsilon d / 5) *
              (atomConstant * tau ^ (1 / 9 : ℝ)) ^ index.1 *
              (|Real.log epsilon| ^ logPower * epsilon ^ c) ^ index.2) ≤
        epsilon ^ (initialLinkUpsilon d / 3) := by
  obtain ⟨logThreshold, logPositive, logBound⟩ :=
    exists_pos_ennreal_const_mul_absLog_rpow_mul_rpow_le_rpow
      (ENNReal.ofReal 2) ENNReal.ofReal_ne_top logPower c 0 cPositive
  obtain ⟨powerThreshold, powerPositive, powerBound⟩ :=
    exists_pos_ennreal_const_mul_absLog_rpow_mul_rpow_le_rpow
      (ENNReal.ofReal (4 * multiplier)) ENNReal.ofReal_ne_top rootLogPower
      (2 * initialLinkUpsilon d / 5) (initialLinkUpsilon d / 3)
      (by have := initialLinkUpsilon_pos d; linarith)
  refine ⟨min 1 (min logThreshold powerThreshold),
    lt_min (by norm_num) (lt_min logPositive powerPositive), ?_⟩
  intro epsilon positive small tau tauPositive tauBound profiles
  have logSmall : epsilon ≤ logThreshold :=
    small.trans ((min_le_right _ _).trans (min_le_left _ _))
  have powerSmall : epsilon ≤ powerThreshold :=
    small.trans ((min_le_right _ _).trans (min_le_right _ _))
  have logReal : 2 * |Real.log epsilon| ^ logPower * epsilon ^ c ≤ 1 := by
    have bound := logBound epsilon positive logSmall
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (by positivity), Real.rpow_zero] at bound
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp bound
  have powerReal : 4 * multiplier * |Real.log epsilon| ^ rootLogPower *
      epsilon ^ (2 * initialLinkUpsilon d / 5) ≤ epsilon ^ (initialLinkUpsilon d / 3) := by
    have bound := powerBound epsilon positive powerSmall
    rw [← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)] at bound
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp bound
  let a := atomConstant * tau ^ (1 / 9 : ℝ)
  let b := |Real.log epsilon| ^ logPower * epsilon ^ c
  let base := epsilon ^ (2 * initialLinkUpsilon d / 5)
  have aNonnegative : 0 ≤ a :=
    mul_nonneg atomNonnegative (Real.rpow_nonneg tauPositive.le _)
  have aSmall : a ≤ 1 / 2 := by
    refine le_trans ?_ atomSmall
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow tauPositive.le tauBound (by norm_num)) atomNonnegative
  have bNonnegative : 0 ≤ b := by dsimp [b]; positivity
  have bSmall : b ≤ 1 / 2 := by dsimp [b]; linarith
  have baseNonnegative : 0 ≤ base := by dsimp [base]; positivity
  have each (index : ℕ × ℕ) :
      base * a ^ index.1 * b ^ index.2 ≤
        base * ((1 / 2 : ℝ) ^ index.1 * (1 / 2 : ℝ) ^ index.2) := by
    rw [← mul_assoc]
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ aNonnegative aSmall _)
        baseNonnegative
    · exact pow_le_pow_left₀ bNonnegative bSmall _
    · exact pow_nonneg bNonnegative _
    · exact mul_nonneg baseNonnegative (by positivity)
  have sumBound : (∑ index ∈ profiles, base * a ^ index.1 * b ^ index.2) ≤ 4 * base := calc
    _ ≤ ∑ index ∈ profiles, base * ((1 / 2 : ℝ) ^ index.1 * (1 / 2 : ℝ) ^ index.2) :=
      Finset.sum_le_sum fun index _ => each index
    _ = base * ∑ index ∈ profiles, (1 / 2 : ℝ) ^ index.1 * (1 / 2 : ℝ) ^ index.2 :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ base * 4 :=
      mul_le_mul_of_nonneg_left (finite_half_double_sum_le_four profiles) baseNonnegative
    _ = 4 * base := by ring
  have prefactor : 0 ≤ multiplier * |Real.log epsilon| ^ rootLogPower := by positivity
  calc
    multiplier * |Real.log epsilon| ^ rootLogPower *
        (∑ index ∈ profiles, base * a ^ index.1 * b ^ index.2)
        ≤ multiplier * |Real.log epsilon| ^ rootLogPower * (4 * base) :=
      mul_le_mul_of_nonneg_left sumBound prefactor
    _ = 4 * multiplier * |Real.log epsilon| ^ rootLogPower * base := by ring
    _ ≤ epsilon ^ (initialLinkUpsilon d / 3) := powerReal

end
end Boltzmann.Estimates.Section15QuantitativeSum
