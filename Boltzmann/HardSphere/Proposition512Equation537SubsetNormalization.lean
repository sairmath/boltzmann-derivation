module

public import Boltzmann.HardSphere.Proposition512Equation537Factorial
public import Mathlib.Data.Fintype.Powerset

/-!
# The finite subset normalization in equation (5.37)

In the proof of Proposition 5.12, after the `s` root labels have been fixed,
the `m - s` retained non-root labels are chosen from the `n` additional
labels.  The corresponding finite family is
`Finset.powersetCard (m - s) univ` on `Fin n`, and therefore has cardinality
`n.choose (m - s)`.

The paper identifies all terms in this family by label relabeling.  This file
does not prove that coordinate, operator, or integral invariance.  Instead it
records its exact finite consequence as the explicit premise
`Definition537SubsetTermConstant`.  Under that premise, the subset sum is the
binomial coefficient times any supplied representative term.  Combining this
identity with `definition537_inverseFactorialReal_mul_choose_nonroot` gives
the precise factorial coefficient displayed in (5.37).

No subset reindexing of an infinite series, interchange of sums and
integrals, flow invariance, or recurrence identity is asserted here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open scoped BigOperators

noncomputable section

/-! ## The fixed-cardinality subset family -/

/-- Membership in the subset family means exactly that the selected subset
has the paper's retained non-root cardinality `m - s`. -/
theorem definition537_mem_nonrootPowersetCard_iff
    {n m s : ℕ} (subset : Finset (Fin n)) :
    subset ∈ Finset.powersetCard (m - s)
        (Finset.univ : Finset (Fin n)) ↔
      subset.card = m - s := by
  simp

/-- There are exactly `n.choose (m - s)` choices of the retained non-root
labels among the `n` additional labels. -/
theorem definition537_card_nonrootPowersetCard
    (n m s : ℕ) :
    (Finset.powersetCard (m - s)
      (Finset.univ : Finset (Fin n))).card =
        n.choose (m - s) := by
  rw [Finset.card_powersetCard]
  simp

/-! ## Explicit constancy input -/

/-- The exact finite consequence of the label-permutation invariance used in
the passage to (5.37): every term indexed by an admissible subset has the
same value.  Establishing this premise for a concrete operator or integral
is deliberately outside this module. -/
def Definition537SubsetTermConstant
    {n m s : ℕ} (term : Finset (Fin n) → ℝ) : Prop :=
  ∀ first ∈ Finset.powersetCard (m - s)
      (Finset.univ : Finset (Fin n)),
    ∀ second ∈ Finset.powersetCard (m - s)
      (Finset.univ : Finset (Fin n)),
      term first = term second

/-- A constant sum over the admissible subset family is the binomial
coefficient times the value at any supplied admissible representative. -/
theorem definition537_sum_nonrootPowersetCard_of_constant
    {n m s : ℕ} (term : Finset (Fin n) → ℝ)
    (representative : Finset (Fin n))
    (representative_mem :
      representative ∈ Finset.powersetCard (m - s)
        (Finset.univ : Finset (Fin n)))
    (constant : Definition537SubsetTermConstant (m := m) (s := s) term) :
    (∑ subset ∈ Finset.powersetCard (m - s)
        (Finset.univ : Finset (Fin n)), term subset) =
      (n.choose (m - s) : ℝ) * term representative := by
  calc
    (∑ subset ∈ Finset.powersetCard (m - s)
        (Finset.univ : Finset (Fin n)), term subset) =
        ∑ _subset ∈ Finset.powersetCard (m - s)
          (Finset.univ : Finset (Fin n)), term representative := by
      apply Finset.sum_congr rfl
      intro subset subset_mem
      exact constant subset subset_mem representative representative_mem
    _ = (n.choose (m - s) : ℝ) * term representative := by
      simp

/-! ## The coefficient in equation (5.37) -/

/-- Multiplying the constant subset sum by the ambient `1 / n!` coefficient
produces exactly
`1 / ((m-s)! (n-(m-s))!)` times the normalized representative term.

The inequalities are the paper's range conditions.  In particular,
`n - (m - s)` is the natural-number encoding of the printed
`n - m + s`, avoiding intermediate truncation. -/
theorem definition537_inverseFactorialReal_mul_nonrootSubsetSum
    {n m s : ℕ} (term : Finset (Fin n) → ℝ)
    (representative : Finset (Fin n))
    (representative_mem :
      representative ∈ Finset.powersetCard (m - s)
        (Finset.univ : Finset (Fin n)))
    (constant : Definition537SubsetTermConstant (m := m) (s := s) term)
    (s_le_m : s ≤ m) (nonroot_le_n : m - s ≤ n) :
    definition48InverseFactorialReal n *
        (∑ subset ∈ Finset.powersetCard (m - s)
          (Finset.univ : Finset (Fin n)), term subset) =
      (definition48InverseFactorialReal (m - s) *
          definition48InverseFactorialReal (n - (m - s))) *
        term representative := by
  rw [definition537_sum_nonrootPowersetCard_of_constant term representative
    representative_mem constant]
  rw [← mul_assoc,
    definition537_inverseFactorialReal_mul_choose_nonroot
      s_le_m nonroot_le_n]

/-- The same normalization with the ambient inverse factorial attached to
each subset term, matching the coefficient placement before the finite
subset sum is collapsed. -/
theorem definition537_sum_inverseFactorialReal_mul_nonrootSubsetTerm
    {n m s : ℕ} (term : Finset (Fin n) → ℝ)
    (representative : Finset (Fin n))
    (representative_mem :
      representative ∈ Finset.powersetCard (m - s)
        (Finset.univ : Finset (Fin n)))
    (constant : Definition537SubsetTermConstant (m := m) (s := s) term)
    (s_le_m : s ≤ m) (nonroot_le_n : m - s ≤ n) :
    (∑ subset ∈ Finset.powersetCard (m - s)
        (Finset.univ : Finset (Fin n)),
      definition48InverseFactorialReal n * term subset) =
      (definition48InverseFactorialReal (m - s) *
          definition48InverseFactorialReal (n - (m - s))) *
        term representative := by
  rw [← Finset.mul_sum]
  exact definition537_inverseFactorialReal_mul_nonrootSubsetSum term
    representative representative_mem constant s_le_m nonroot_le_n

end

end Boltzmann.HardSphere
