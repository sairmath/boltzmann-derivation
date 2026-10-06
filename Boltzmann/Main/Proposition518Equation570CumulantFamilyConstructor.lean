module

public import Boltzmann.Main.Proposition518Equation570PenroseCumulantConstruction

/-!
# Finite-carrier constructor for the equation-(5.70) cumulant family

## Source map and construction

Proposition 5.18 on printed page 54 states equation (5.70), the initial
cumulant expansion over every subset `H0` of a finite carrier `Q0`.  This
subset system is triangular: the coefficient indexed by the top subset
`H0 = Q0` is multiplied by the tensor over the empty complement, hence by
one.  Consequently, once an arbitrary real target correlation is supplied
on every finite carrier, its equation-(5.70) coefficient family can be
constructed recursively from the proper-subset coefficients.

This module implements exactly that finite algebra.  Strong induction on the
carrier defines the top coefficient as the target correlation minus all
proper-subset contributions.  The reconstruction theorem proves pointwise
that the complete subset expansion of the resulting family equals the
supplied target.  The construction never divides by the one-particle
function, so no nonvanishing hypothesis on that function is needed.  On the
empty carrier the constructed coefficient is exactly the supplied empty-
carrier target.

## Scope and nonclaims

The target is an arbitrary `Equation570CumulantFamily`; this module does not
construct it from the equation-(1.7) initial law, the original flow, or
Definition 4.8.  It proves no naturality under relabeling and does not supply
an all-carrier realization of the paper's zero-time correlation.

No declaration constructs a raw Penrose family, proves its bounded expansion,
or supplies the ambient lift required by
`Proposition518Equation570PenroseCumulantConstruction`.  In particular, no
locality or factor-through property of the ambient equation-(5.79) graph sum
is inferred.  The module does not alter a `Proposition325Dependencies`
package, prove equation (3.15), Proposition 5.18, an estimate, a rate, or
Theorem 1.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Molecule
open scoped BigOperators

noncomputable section

set_option autoImplicit false
set_option warningAsError true

private def equation570ConstructorTopSubset (Q : Finset ℕ) :
    Equation570Subset Q :=
  ⟨Q, Finset.mem_powerset.mpr Finset.Subset.rfl⟩

private theorem equation570ConstructorSubset_strict_of_ne_top
    {Q : Finset ℕ} (H : Equation570Subset Q)
    (hne : H ≠ equation570ConstructorTopSubset Q) :
    H.1 ⊂ Q := by
  refine Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.mem_powerset.mp H.2, ?_⟩
  intro hEq
  apply hne
  apply Subtype.ext
  exact hEq

private noncomputable def equation570CumulantConstructorStep
    {d : ℕ} (f : Boltzmann.PhasePoint d → ℝ)
    (target : Equation570CumulantFamily d)
    (Q : Finset ℕ)
    (smaller : (H : Finset ℕ) → H ⊂ Q → LabelConfiguration d H → ℝ)
    (z : LabelConfiguration d Q) : ℝ :=
  target Q z -
    ∑ H ∈ (Finset.univ : Finset (Equation570Subset Q)).erase
        (equation570ConstructorTopSubset Q),
      if hproper : H.1 ⊂ Q then
        equation570TensorComplement f H z *
          smaller H.1 hproper (equation570Restrict H z)
      else 0

/-- The coefficient family obtained by solving the equation-(5.70)
triangular subset system for an arbitrary finite-carrier target family.
No division by, or nonvanishing hypothesis on, `f` is used. -/
noncomputable def equation570CumulantFamilyOfCorrelation
    {d : ℕ} (f : Boltzmann.PhasePoint d → ℝ)
    (target : Equation570CumulantFamily d) :
    Equation570CumulantFamily d :=
  Finset.strongInduction (equation570CumulantConstructorStep f target)

/-- The constructed top coefficient is the target value minus all
already-constructed proper-subset contributions. -/
theorem equation570CumulantFamilyOfCorrelation_eq
    {d : ℕ} (f : Boltzmann.PhasePoint d → ℝ)
    (target : Equation570CumulantFamily d)
    (Q : Finset ℕ) (z : LabelConfiguration d Q) :
    equation570CumulantFamilyOfCorrelation f target Q z =
      target Q z -
        ∑ H ∈ (Finset.univ : Finset (Equation570Subset Q)).erase
            ⟨Q, Finset.mem_powerset.mpr Finset.Subset.rfl⟩,
          equation570TensorComplement f H z *
            equation570CumulantFamilyOfCorrelation f target H.1
              (equation570Restrict H z) := by
  rw [equation570CumulantFamilyOfCorrelation,
    Finset.strongInduction_eq]
  unfold equation570CumulantConstructorStep
  congr 1
  apply Finset.sum_congr rfl
  intro H hH
  have hne : H ≠ equation570ConstructorTopSubset Q :=
    (Finset.mem_erase.mp hH).1
  have hproper : H.1 ⊂ Q :=
    equation570ConstructorSubset_strict_of_ne_top H hne
  rw [dite_eq_left hproper]

private theorem equation570ConstructorTopTensor
    {d : ℕ} (f : Boltzmann.PhasePoint d → ℝ)
    (Q : Finset ℕ) (z : LabelConfiguration d Q) :
    equation570TensorComplement f (equation570ConstructorTopSubset Q) z = 1 := by
  unfold equation570TensorComplement
  apply Finset.prod_eq_one
  intro label _hlabel
  simp [equation570ConstructorTopSubset]

private theorem equation570ConstructorTopRestrict
    {d : ℕ} (Q : Finset ℕ) (z : LabelConfiguration d Q) :
    equation570Restrict (equation570ConstructorTopSubset Q) z = z := by
  funext label
  rfl

/-- The complete equation-(5.70) subset expansion of the constructed
coefficient family is pointwise the supplied finite-carrier target. -/
theorem equation570Expansion_cumulantFamilyOfCorrelation
    {d : ℕ} (f : Boltzmann.PhasePoint d → ℝ)
    (target : Equation570CumulantFamily d)
    (Q : Finset ℕ) (z : LabelConfiguration d Q) :
    equation570Expansion f
        (equation570CumulantFamilyOfCorrelation f target) Q z =
      target Q z := by
  unfold equation570Expansion
  let top : Equation570Subset Q := equation570ConstructorTopSubset Q
  have htop_mem : top ∈ (Finset.univ : Finset (Equation570Subset Q)) :=
    Finset.mem_univ top
  rw [← Finset.add_sum_erase
      (Finset.univ : Finset (Equation570Subset Q))
      (fun H => equation570TensorComplement f H z *
        equation570CumulantFamilyOfCorrelation f target H.1
          (equation570Restrict H z)) htop_mem]
  change equation570TensorComplement f top z *
        equation570CumulantFamilyOfCorrelation f target top.1
          (equation570Restrict top z) + _ = _
  have htopTensor : equation570TensorComplement f top z = 1 := by
    simpa [top] using equation570ConstructorTopTensor f Q z
  have htopRestrict : equation570Restrict top z = z := by
    simpa [top] using equation570ConstructorTopRestrict Q z
  rw [htopTensor, one_mul]
  change equation570CumulantFamilyOfCorrelation f target Q z + _ = _
  rw [equation570CumulantFamilyOfCorrelation_eq]
  have htop_eq : top =
      (⟨Q, Finset.mem_powerset.mpr Finset.Subset.rfl⟩ :
        Equation570Subset Q) := rfl
  rw [htop_eq]
  ring

/-- On the empty carrier, the constructed coefficient is exactly the
supplied empty-carrier target. -/
theorem equation570CumulantFamilyOfCorrelation_empty
    {d : ℕ} (f : Boltzmann.PhasePoint d → ℝ)
    (target : Equation570CumulantFamily d)
    (z : LabelConfiguration d ∅) :
    equation570CumulantFamilyOfCorrelation f target ∅ z =
      target ∅ z := by
  have h := equation570Expansion_cumulantFamilyOfCorrelation
    f target ∅ z
  let top : Equation570Subset ∅ := equation570ConstructorTopSubset ∅
  have huniv : (Finset.univ : Finset (Equation570Subset ∅)) = {top} := by
    ext H
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    apply Subtype.ext
    exact Finset.Subset.antisymm
      (Finset.mem_powerset.mp H.2) (Finset.empty_subset _)
  unfold equation570Expansion at h
  rw [huniv] at h
  simp only [Finset.sum_singleton] at h
  change equation570TensorComplement f top z *
      equation570CumulantFamilyOfCorrelation f target top.1
        (equation570Restrict top z) = target ∅ z at h
  have htopTensor : equation570TensorComplement f top z = 1 := by
    simpa [top] using equation570ConstructorTopTensor f ∅ z
  have htopRestrict : equation570Restrict top z = z := by
    simpa [top] using equation570ConstructorTopRestrict ∅ z
  rw [htopTensor, one_mul, htopRestrict] at h
  simpa [top, equation570ConstructorTopSubset] using h

end

end Boltzmann.Main
