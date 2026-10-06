module

public import Boltzmann.Estimates.Proposition72CompleteCodePowerBound
public import Boltzmann.HardSphere.Proposition72NumericalProfiles

/-!
# Bound the whole finite profile union with the original atom exponential

All numerical profiles and every dependent complete code are counted.
The original fixed total atom count bounds each layer coordinate; each
profile's exact rho identity bounds roots, extra edges, initial links and
every injectively indexed interface. No molecule-counting premise is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical
noncomputable section

private theorem sum_along_injection_le
    {Index Interface : Type*} [Fintype Index] [Fintype Interface]
    (lower : Interface → Index) (injective : Function.Injective lower) (s : Index → ℕ) :
    (∑ boundary, s (lower boundary)) ≤ ∑ k, s k := by
  calc
    _ = ∑ k ∈ (Finset.univ : Finset Interface).image lower, s k :=
      (Finset.sum_image injective.injOn).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Count the WHOLE finite profile union with the complete profile cost.
The exponential forest constant remains independent of the layer count. -/
theorem proposition72ProfiledCodeChoices_card_le
    (Index Interface : Type*) [Fintype Index] [Fintype Interface]
    (totalAtoms rho P : ℕ) (lower upper : Interface → Index)
    (first last : Index) (H : Finset ℕ) (injective : Function.Injective lower)
    (q : ℝ) (large : 2 ≤ q) (e h : ℕ)
    (atoms : (totalAtoms : ℝ) ≤ q ^ e) (lines : (P : ℝ) ≤ q ^ e)
    (labels : (H.card : ℝ) ≤ q ^ h) :
    (Nat.card (Proposition72ProfiledCodeChoices Index Interface totalAtoms rho P lower upper first last H) : ℝ) ≤
      ((totalAtoms : ℝ) + 1) ^ Fintype.card Index *
        ((rho : ℝ) + 1) ^ (2 * Fintype.card Index + 1) *
        ((3125 * 2 ^ 33 : ℝ) ^ totalAtoms * q ^ ((8 * e + h + 6) * rho)) := by
  letI : Fintype (Proposition72NumericalProfile Index totalAtoms rho) := Fintype.ofFinite _
  have uniform (profile : Proposition72NumericalProfile Index totalAtoms rho) :
      (Nat.card (Proposition72FullCodeChoices Index Interface profile.atoms profile.extras profile.roots P
        lower upper first last profile.initial H) : ℝ) ≤
        (3125 * 2 ^ 33 : ℝ) ^ totalAtoms * q ^ ((8 * e + h + 6) * rho) :=
    proposition72FullCodeChoices_card_le_power Index Interface profile.atoms profile.extras profile.roots P
      lower upper first last profile.initial H q large e h totalAtoms rho profile.2.1
      (fun k => (Nat.cast_le.mpr (profile.atoms_le k)).trans atoms) lines labels
      profile.extras_sum_le profile.roots_sum_le
      ((sum_along_injection_le lower injective profile.roots).trans profile.roots_sum_le)
      profile.initial_le (profile.roots_le last)
  have profiles : (Nat.card (Proposition72NumericalProfile Index totalAtoms rho) : ℝ) ≤
      ((totalAtoms : ℝ) + 1) ^ Fintype.card Index * ((rho : ℝ) + 1) ^ (2 * Fintype.card Index + 1) := by
    exact_mod_cast (Proposition72NumericalProfile.card_le (Index := Index) (totalAtoms := totalAtoms) (rho := rho))
  calc
    _ = ∑ profile : Proposition72NumericalProfile Index totalAtoms rho,
        (Nat.card (Proposition72FullCodeChoices Index Interface profile.atoms profile.extras profile.roots P
          lower upper first last profile.initial H) : ℝ) := by
      rw [show Proposition72ProfiledCodeChoices Index Interface totalAtoms rho P lower upper first last H =
        (Σ profile : Proposition72NumericalProfile Index totalAtoms rho,
          Proposition72FullCodeChoices Index Interface profile.atoms profile.extras profile.roots P
            lower upper first last profile.initial H) from rfl, Nat.card_sigma, Nat.cast_sum]
    _ ≤ ∑ _profile : Proposition72NumericalProfile Index totalAtoms rho,
        ((3125 * 2 ^ 33 : ℝ) ^ totalAtoms * q ^ ((8 * e + h + 6) * rho)) :=
      Finset.sum_le_sum (fun profile _ => uniform profile)
    _ = (Nat.card (Proposition72NumericalProfile Index totalAtoms rho) : ℝ) *
        ((3125 * 2 ^ 33 : ℝ) ^ totalAtoms * q ^ ((8 * e + h + 6) * rho)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    _ ≤ _ := mul_le_mul_of_nonneg_right profiles (by positivity)

private theorem add_one_le_power_succ (q : ℝ) (large : 2 ≤ q) (value power : ℕ)
    (bound : (value : ℝ) ≤ q ^ power) : (value : ℝ) + 1 ≤ q ^ (power + 1) := by
  have one : 1 ≤ q ^ power := one_le_pow₀ (by linarith)
  rw [pow_succ]
  nlinarith

/-- For positive rho the full numerical-profile cost is absorbed into
an explicit logarithmic exponent, preserving the universal atom constant. -/
theorem proposition72ProfiledCodeChoices_card_le_power
    (Index Interface : Type*) [Fintype Index] [Fintype Interface]
    (totalAtoms rho P : ℕ) (lower upper : Interface → Index)
    (first last : Index) (H : Finset ℕ) (injective : Function.Injective lower)
    (q : ℝ) (large : 2 ≤ q) (e h b : ℕ)
    (atoms : (totalAtoms : ℝ) ≤ q ^ e) (lines : (P : ℝ) ≤ q ^ e)
    (labels : (H.card : ℝ) ≤ q ^ h) (budget : (rho : ℝ) ≤ q ^ b) (positive : 1 ≤ rho) :
    (Nat.card (Proposition72ProfiledCodeChoices Index Interface totalAtoms rho P lower upper first last H) : ℝ) ≤
      (3125 * 2 ^ 33 : ℝ) ^ totalAtoms *
        q ^ (((e + 1) * Fintype.card Index + (b + 1) * (2 * Fintype.card Index + 1) +
          (8 * e + h + 6)) * rho) := by
  have one : 1 ≤ q := by linarith
  have profiles : ((totalAtoms : ℝ) + 1) ^ Fintype.card Index *
      ((rho : ℝ) + 1) ^ (2 * Fintype.card Index + 1) ≤
      q ^ (((e + 1) * Fintype.card Index + (b + 1) * (2 * Fintype.card Index + 1)) * rho) := by
    calc
      _ ≤ (q ^ (e + 1)) ^ Fintype.card Index * (q ^ (b + 1)) ^ (2 * Fintype.card Index + 1) := by
        gcongr
        · exact add_one_le_power_succ q large totalAtoms e atoms
        · exact add_one_le_power_succ q large rho b budget
      _ = q ^ ((e + 1) * Fintype.card Index + (b + 1) * (2 * Fintype.card Index + 1)) := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
      _ ≤ _ := pow_le_pow_right₀ one (Nat.le_mul_of_pos_right _ positive)
  calc
    _ ≤ _ := proposition72ProfiledCodeChoices_card_le Index Interface totalAtoms rho P
      lower upper first last H injective q large e h atoms lines labels
    _ ≤ q ^ (((e + 1) * Fintype.card Index + (b + 1) * (2 * Fintype.card Index + 1)) * rho) *
        ((3125 * 2 ^ 33 : ℝ) ^ totalAtoms * q ^ ((8 * e + h + 6) * rho)) :=
      mul_le_mul_of_nonneg_right profiles (by positivity)
    _ = _ := by rw [mul_left_comm, ← pow_add]; congr 2; ring

/-- The zero-atom zero-budget union already has at most one complete code;
no positivity assumption or artificial logarithmic loss is added. -/
theorem proposition72ProfiledCodeChoices_zero_card_le_one
    (Index Interface : Type*) [Fintype Index] [Fintype Interface]
    (P : ℕ) (lower upper : Interface → Index) (first last : Index) (H : Finset ℕ)
    (injective : Function.Injective lower) (q : ℝ) (large : 2 ≤ q) (e h : ℕ)
    (lines : (P : ℝ) ≤ q ^ e) (labels : (H.card : ℝ) ≤ q ^ h) :
    (Nat.card (Proposition72ProfiledCodeChoices Index Interface 0 0 P lower upper first last H) : ℝ) ≤ 1 := by
  simpa only [Nat.cast_zero, zero_add, one_pow, Nat.mul_zero, pow_zero, mul_one] using
    proposition72ProfiledCodeChoices_card_le Index Interface 0 0 P lower upper first last H
    injective q large e h (by simpa only [Nat.cast_zero] using pow_nonneg (by linarith : 0 ≤ q) e) lines labels

end
end Boltzmann.HardSphere
