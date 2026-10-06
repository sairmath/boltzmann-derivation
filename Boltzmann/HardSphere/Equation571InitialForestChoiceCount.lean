module

public import Boltzmann.HardSphere.Equation571InitialForestCount
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# Counting the literal initial set together with its forest

Source: the complete literal forest restriction after (5.71), page 54,
and Proposition 7.2, proof part 4, page 63 of the locked paper.

For a supplied finite particle-label set P and prescribed s0, the carrier
chooses a literal subset H0 of cardinality s0 and the EXISTING full-support
forest on that subset. An explicit equivalence identifies the powerset
implementation with those exact subset/cardinality clauses. The bound
counts both choices, including empty sets, without asserting realization
by a molecule or counting the other parts of Proposition 7.2.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

noncomputable section

/-- The actual literal H0 and L choices with fixed initial-set size. -/
abbrev Equation571InitialForestChoice (P : Finset ℕ) (s0 : ℕ) :=
  Σ H0 : {H0 : Finset ℕ // H0 ∈ Finset.powersetCard s0 P},
    Equation571InitialForestSummand H0.1

/-- Exact representation bridge retaining the literal subset and every
original forest clause. -/
def equation571InitialForestChoiceEquivSubset (P : Finset ℕ) (s0 : ℕ) :
    Equation571InitialForestChoice P s0 ≃
      Σ H0 : {H0 : Finset ℕ // H0 ⊆ P ∧ H0.card = s0},
        Equation571InitialForestSummand H0.1 where
  toFun input := ⟨⟨input.1.1, Finset.mem_powersetCard.mp input.1.2⟩, input.2⟩
  invFun input := ⟨⟨input.1.1, Finset.mem_powersetCard.mpr input.1.2⟩, input.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Quantitative bound for the complete H0/L choice, using the proved
parent-code bound for each actual full-support forest. -/
theorem equation571InitialForestChoice_card_le_choose_mul_pow
    (P : Finset ℕ) (s0 : ℕ) :
    Nat.card (Equation571InitialForestChoice P s0) ≤
      P.card.choose s0 * s0 ^ s0 := by
  classical
  letI (H0 : {H0 : Finset ℕ // H0 ∈ Finset.powersetCard s0 P}) :
      Finite (Equation571InitialForestSummand H0.1) :=
    Equation571InitialForestSummand.finite H0.1
  rw [Equation571InitialForestChoice, Nat.card_sigma]
  calc
    (∑ H0 : {H0 : Finset ℕ // H0 ∈ Finset.powersetCard s0 P},
        Nat.card (Equation571InitialForestSummand H0.1)) ≤
        ∑ _H0 : {H0 : Finset ℕ // H0 ∈ Finset.powersetCard s0 P}, s0 ^ s0 := by
      apply Finset.sum_le_sum
      intro H0 _
      simpa only [(Finset.mem_powersetCard.mp H0.2).2] using
        Equation571InitialForestSummand.card_le_card_pow_card H0.1
    _ = P.card.choose s0 * s0 ^ s0 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        Finset.card_powersetCard, smul_eq_mul]

/-- A single power bounds both literal choices, with no positivity or
nonempty-carrier assumption. This is only the initial-set/forest factor. -/
theorem equation571InitialForestChoice_card_le_mul_pow
    (P : Finset ℕ) (s0 : ℕ) :
    Nat.card (Equation571InitialForestChoice P s0) ≤ (P.card * s0) ^ s0 := by
  calc
    Nat.card (Equation571InitialForestChoice P s0) ≤
        P.card.choose s0 * s0 ^ s0 :=
      equation571InitialForestChoice_card_le_choose_mul_pow P s0
    _ ≤ P.card ^ s0 * s0 ^ s0 := Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)
    _ = _ := (mul_pow _ _ _).symm

end

end Boltzmann.HardSphere
