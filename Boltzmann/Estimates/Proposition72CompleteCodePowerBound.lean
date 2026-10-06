module

public import Boltzmann.HardSphere.Proposition72FiniteCodeCarrier
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Complete fixed-profile finite-code bound with one exponential atom factor

This combines the proved cardinality of the WHOLE dependent code carrier.
The inputs are explicit numerical line/atom/label bounds and the original
profile sums, not a molecule-counting or encoding hypothesis. The forest
constant is independent of the number of layers. The original-real-scale
application must derive these numerical inputs from its original source.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical
noncomputable section

private theorem product_power_budget {Index : Type*} [Fintype Index]
    (q : ℝ) (large : 1 ≤ q) (exponent rho : ℕ)
    (weight : Index → ℕ) (factor : Index → ℝ)
    (nonnegative : ∀ k, 0 ≤ factor k)
    (individual : ∀ k, factor k ≤ q ^ (exponent * weight k))
    (budget : (∑ k, weight k) ≤ rho) :
    (∏ k, factor k) ≤ q ^ (exponent * rho) := by
  calc
    _ ≤ ∏ k, q ^ (exponent * weight k) :=
      Finset.prod_le_prod₀ (fun k _ => nonnegative k) (fun k _ => individual k)
    _ = q ^ (exponent * ∑ k, weight k) := by
      rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
    _ ≤ _ := pow_le_pow_right₀ large (Nat.mul_le_mul_left _ budget)

/-- The complete finite dependent carrier has one universal exponential
atom factor and a logarithmic-power budget proportional to rho. Every
root, matching, initial-link and terminal-label alternative is included. -/
theorem proposition72FullCodeChoices_card_le_power
    (Index Interface : Type*) [Fintype Index] [Fintype Interface]
    (m R s : Index → ℕ) (P : ℕ)
    (lower upper : Interface → Index) (first last : Index) (s0 : ℕ) (H : Finset ℕ)
    (q : ℝ) (large : 2 ≤ q) (e h totalAtoms rho : ℕ)
    (atomSum : (∑ k, m k) = totalAtoms)
    (atomBounds : ∀ k, (m k : ℝ) ≤ q ^ e)
    (lineBound : (P : ℝ) ≤ q ^ e) (labelBound : (H.card : ℝ) ≤ q ^ h)
    (extraBudget : (∑ k, R k) ≤ rho) (rootBudget : (∑ k, s k) ≤ rho)
    (matchingBudget : (∑ boundary, s (lower boundary)) ≤ rho)
    (initialBudget : s0 ≤ rho) (terminalBudget : s last ≤ rho) :
    (Nat.card (Proposition72FullCodeChoices Index Interface m R s P lower upper first last s0 H) : ℝ) ≤
      (3125 * 2 ^ 33 : ℝ) ^ totalAtoms * q ^ ((8 * e + h + 6) * rho) := by
  have one : 1 ≤ q := by linarith
  have nonneg : 0 ≤ q := by linarith
  have four : (4 : ℝ) ≤ q ^ 2 := by nlinarith
  have extra : (∏ k, ((4 : ℝ) * m k) ^ (2 * R k)) ≤ q ^ (2 * (e + 2) * rho) := by
    apply product_power_budget q one (2 * (e + 2)) rho R _ (fun _ => by positivity) _ extraBudget
    intro k
    have base : (4 : ℝ) * m k ≤ q ^ (e + 2) := by
      calc
        _ ≤ q ^ 2 * q ^ e := mul_le_mul four (atomBounds k) (by positivity) (by positivity)
        _ = _ := by rw [← pow_add, Nat.add_comm]
    calc
      _ ≤ (q ^ (e + 2)) ^ (2 * R k) := pow_le_pow_left₀ (by positivity) base _
      _ = _ := by rw [← pow_mul]; congr 1; ring
  have empty : (∏ k, ((s k : ℝ) + 1)) ≤ q ^ rho := by
    have bound := product_power_budget q one 1 rho s (fun k => (s k : ℝ) + 1)
      (fun _ => by positivity) (fun k => by
        have count : (s k : ℝ) + 1 ≤ (2 : ℝ) ^ s k := by exact_mod_cast (s k).lt_two_pow_self
        simpa only [one_mul] using count.trans (pow_le_pow_left₀ (by positivity) large _)) rootBudget
    simpa only [one_mul] using bound
  have roots : (∏ k, (P : ℝ) ^ s k) ≤ q ^ (e * rho) :=
    product_power_budget q one e rho s _ (fun _ => by positivity)
      (fun k => (pow_le_pow_left₀ (by positivity) lineBound (s k)).trans_eq (pow_mul _ _ _).symm) rootBudget
  have matchingBound : (∏ boundary, ((P : ℝ) * P) ^ s (lower boundary)) ≤ q ^ (2 * e * rho) := by
    apply product_power_budget q one (2 * e) rho (fun boundary => s (lower boundary)) _
      (fun _ => by positivity) _ matchingBudget
    intro boundary
    have base := mul_le_mul lineBound lineBound (by positivity) (pow_nonneg nonneg e)
    calc
      _ ≤ (q ^ e * q ^ e) ^ s (lower boundary) := pow_le_pow_left₀ (by positivity) base _
      _ = _ := by rw [← pow_add, ← pow_mul]; congr 1; ring
  have initial : ((P : ℝ) * P + 1) ^ s0 ≤ q ^ ((2 * e + 1) * rho) := by
    have square : (P : ℝ) * P ≤ q ^ (2 * e) := by
      simpa only [two_mul, pow_add] using
        mul_le_mul lineBound lineBound (by positivity) (pow_nonneg nonneg e)
    have positivePower : 1 ≤ q ^ (2 * e) := one_le_pow₀ one
    have base : (P : ℝ) * P + 1 ≤ q ^ (2 * e + 1) := by
      calc
        _ ≤ q ^ (2 * e) * 2 := by nlinarith
        _ ≤ q ^ (2 * e) * q := mul_le_mul_of_nonneg_left large (pow_nonneg nonneg _)
        _ = _ := (pow_succ _ _).symm
    calc
      _ ≤ (q ^ (2 * e + 1)) ^ s0 := pow_le_pow_left₀ (by positivity) base _
      _ = q ^ ((2 * e + 1) * s0) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ one (Nat.mul_le_mul_left _ initialBudget)
  have labels : ((P : ℝ) * H.card) ^ s last ≤ q ^ ((e + h) * rho) := by
    have base : (P : ℝ) * H.card ≤ q ^ (e + h) := by
      rw [pow_add]
      exact mul_le_mul lineBound labelBound (by positivity) (pow_nonneg nonneg e)
    calc
      _ ≤ (q ^ (e + h)) ^ s last := pow_le_pow_left₀ (by positivity) base _
      _ = q ^ ((e + h) * s last) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ one (Nat.mul_le_mul_left _ terminalBudget)
  have count :
      (Nat.card (Proposition72FullCodeChoices Index Interface m R s P lower upper first last s0 H) : ℝ) ≤
      (∏ k, ((3125 * 2 ^ 33 : ℝ) ^ m k * (4 * (m k : ℝ)) ^ (2 * R k)) * ((s k : ℝ) + 1)) *
        ((∏ k, (P : ℝ) ^ s k) *
          ((∏ boundary, ((P : ℝ) * P) ^ s (lower boundary)) *
            (((P : ℝ) * P + 1) ^ s0 * ((P : ℝ) * H.card) ^ s last))) := by
    exact_mod_cast proposition72FullCodeChoices_card_le Index Interface m R s P lower upper first last s0 H
  calc
    _ ≤ _ := count
    _ = (((3125 * 2 ^ 33 : ℝ) ^ totalAtoms *
        (∏ k, ((4 : ℝ) * m k) ^ (2 * R k))) * (∏ k, ((s k : ℝ) + 1))) *
        ((∏ k, (P : ℝ) ^ s k) *
          ((∏ boundary, ((P : ℝ) * P) ^ s (lower boundary)) *
            (((P : ℝ) * P + 1) ^ s0 * ((P : ℝ) * H.card) ^ s last))) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, atomSum]
    _ ≤ (((3125 * 2 ^ 33 : ℝ) ^ totalAtoms * q ^ (2 * (e + 2) * rho)) * q ^ rho) *
        (q ^ (e * rho) * (q ^ (2 * e * rho) * (q ^ ((2 * e + 1) * rho) * q ^ ((e + h) * rho)))) := by
      gcongr
    _ = _ := by
      simp only [mul_assoc, ← pow_add]
      congr 2
      ring

end
end Boltzmann.HardSphere
