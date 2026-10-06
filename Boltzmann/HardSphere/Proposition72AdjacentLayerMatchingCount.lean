module

public import Boltzmann.Molecule.LayerCutRawIncidence
public import Boltzmann.Molecule.LayerOccurrenceInterfaces
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# The complete matching factor between consecutive physical layers

Source: arXiv:2408.07818v3, Proposition 7.2, proof part 3, printed p.63.
The carrier retains both selected subsets AND their bijection. Its exact
cardinality includes the factorial matching multiplicity, even for empty
subsets. The resulting power bound needs no natural truncation of the
paper's real scales. The actual reader uses the SAME original crossing
lines on both sides, including atom-free lines.

This is the adjacent-layer factor, not the full graph/forest encoding or
the complete Proposition 7.2 bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
noncomputable section

/-- Two literal subsets of the prescribed size and every matching between
them; no identification of different bijections is made. -/
abbrev Proposition72MatchingChoice {α β : Type*}
    (P : Finset α) (Q : Finset β) (s : ℕ) :=
  Σ A : {A : Finset α // A ∈ P.powersetCard s},
    Σ B : {B : Finset β // B ∈ Q.powersetCard s}, A.1 ≃ B.1

/-- Exact count of both selected subsets and the full matching multiplicity. -/
theorem proposition72MatchingChoice_card {α β : Type*}
    (P : Finset α) (Q : Finset β) (s : ℕ) :
    Nat.card (Proposition72MatchingChoice P Q s) =
      P.card.choose s * Q.card.choose s * s.factorial := by
  classical
  have cardEquiv (A : {A : Finset α // A ∈ P.powersetCard s})
      (B : {B : Finset β // B ∈ Q.powersetCard s}) :
      Nat.card (A.1 ≃ B.1) = s.factorial := by
    have hA := (Finset.mem_powersetCard.mp A.2).2
    have hB := (Finset.mem_powersetCard.mp B.2).2
    let equivalence : A.1 ≃ B.1 := Fintype.equivOfCardEq (by
      simp only [Fintype.card_coe, hA, hB])
    rw [Nat.card_eq_fintype_card, Fintype.card_equiv equivalence,
      Fintype.card_coe, hA]
  rw [Proposition72MatchingChoice, Nat.card_sigma]
  calc
    _ = ∑ _A : {A : Finset α // A ∈ P.powersetCard s},
        Q.card.choose s * s.factorial := by
      apply Finset.sum_congr rfl
      intro A _
      rw [Nat.card_sigma]
      simp only [cardEquiv, Finset.sum_const, Finset.card_univ,
        Fintype.card_coe, Finset.card_powersetCard, smul_eq_mul]
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        Finset.card_powersetCard, smul_eq_mul, Nat.mul_assoc]

/-- The factorial cost is already absorbed by this power bound; no
positivity or nonempty-set premise is needed. -/
theorem proposition72MatchingChoice_card_le_mul_pow {α β : Type*}
    (P : Finset α) (Q : Finset β) (s : ℕ) :
    Nat.card (Proposition72MatchingChoice P Q s) ≤ (P.card * Q.card) ^ s := by
  rw [proposition72MatchingChoice_card, Nat.mul_assoc,
    Nat.mul_comm (Q.card.choose s) s.factorial,
    ← Nat.descFactorial_eq_factorial_mul_choose]
  exact (Nat.mul_le_mul (Nat.choose_le_pow _ _)
    (Nat.descFactorial_le_pow _ _)).trans_eq (mul_pow _ _ _).symm

end
end Boltzmann.HardSphere
