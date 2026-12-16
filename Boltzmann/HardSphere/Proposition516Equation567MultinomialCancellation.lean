module

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The exact multinomial cancellation in equation (5.67)

The passage from (5.67) to (5.68) uses one elementary but essential
coefficient identity.  After the non-root labels have been split among the
single components and the retained component, their multinomial number is
multiplied by the factorial orbit sizes of all pieces and by the inverse
factorial of the ambient non-root set.  These factors cancel exactly.

This file records that cancellation over an arbitrary finite component
carrier, and then specializes it to the `Option` carrier used by the exact
Definition-5.14 residual/single decomposition.  It does not count molecule
orbits, establish the relabeling invariance used in (5.65)--(5.66), exchange
infinite sums, or claim equation (5.61) or Proposition 5.16.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical
open scoped BigOperators

noncomputable section

/-- The multinomial coefficient, all component factorial orbit sizes, and
the inverse ambient factorial cancel exactly.  This is the coefficient
calculation invoked between equations (5.67) and (5.68). -/
theorem proposition516Equation567_multinomial_factorial_cancel
    {Component : Type*} [Fintype Component]
    (componentNonrootCount : Component → ℕ) :
    (1 / (Nat.factorial (∑ component, componentNonrootCount component) : ℝ)) *
        ((Nat.multinomial Finset.univ componentNonrootCount : ℝ) *
          ∏ component, (Nat.factorial (componentNonrootCount component) : ℝ)) =
      1 := by
  have hnat := Nat.multinomial_spec
    (Finset.univ : Finset Component) componentNonrootCount
  have hcast :
      (∏ component,
          (Nat.factorial (componentNonrootCount component) : ℝ)) *
          (Nat.multinomial Finset.univ componentNonrootCount : ℝ) =
        (Nat.factorial (∑ component, componentNonrootCount component) : ℝ) := by
    exact_mod_cast (by simpa using hnat)
  calc
    (1 / (Nat.factorial (∑ component, componentNonrootCount component) : ℝ)) *
        ((Nat.multinomial Finset.univ componentNonrootCount : ℝ) *
          ∏ component,
            (Nat.factorial (componentNonrootCount component) : ℝ)) =
      (1 / (Nat.factorial (∑ component, componentNonrootCount component) : ℝ)) *
        ((∏ component,
            (Nat.factorial (componentNonrootCount component) : ℝ)) *
          (Nat.multinomial Finset.univ componentNonrootCount : ℝ)) := by
            ring
    _ = (1 /
          (Nat.factorial (∑ component, componentNonrootCount component) : ℝ)) *
        (Nat.factorial (∑ component, componentNonrootCount component) : ℝ) := by
          rw [hcast]
    _ = 1 := by
      simp [Nat.factorial_ne_zero]

/-- Weighted form of the same cancellation.  It is the literal algebraic
rewrite used in (5.67): the coefficient multiplying an arbitrary product of
component summands disappears, without any assumption on those summands. -/
theorem proposition516Equation567_multinomial_factorial_cancel_mul
    {Component : Type*} [Fintype Component]
    (componentNonrootCount : Component → ℕ)
    (componentTerm : Component → ℝ) :
    ((1 / (Nat.factorial (∑ component, componentNonrootCount component) : ℝ)) *
        ((Nat.multinomial Finset.univ componentNonrootCount : ℝ) *
          ∏ component,
            (Nat.factorial (componentNonrootCount component) : ℝ))) *
        (∏ component, componentTerm component) =
      ∏ component, componentTerm component := by
  rw [proposition516Equation567_multinomial_factorial_cancel]
  exact one_mul _

/-- Definition 5.14 has one retained component and one single component for
each discarded root.  On its exact `Option` index, the ambient non-root
count is the residual count plus the sum of the single-component counts. -/
theorem proposition516Equation567_option_component_count
    {SingleRoot : Type*} [Fintype SingleRoot]
    (componentNonrootCount : Option SingleRoot → ℕ) :
    (∑ component, componentNonrootCount component) =
      componentNonrootCount none +
        ∑ root, componentNonrootCount (some root) := by
  exact Fintype.sum_option componentNonrootCount

/-- Paper-shaped residual/single specialization of the exact multinomial
cancellation.  The `none` entry is the retained molecule and the `some`
entries are the discarded single components; no quotient identification is
made here. -/
theorem proposition516Equation567_residual_single_multinomial_cancel
    {SingleRoot : Type*} [Fintype SingleRoot]
    (componentNonrootCount : Option SingleRoot → ℕ) :
    (1 /
        (Nat.factorial (componentNonrootCount none +
          ∑ root, componentNonrootCount (some root)) : ℝ)) *
        ((Nat.multinomial Finset.univ componentNonrootCount : ℝ) *
          ∏ component,
            (Nat.factorial (componentNonrootCount component) : ℝ)) =
      1 := by
  rw [← proposition516Equation567_option_component_count
    componentNonrootCount]
  exact proposition516Equation567_multinomial_factorial_cancel
    componentNonrootCount

/-! ## The finite size-sum factorization used in equation (5.68) -/

/-- Once the multinomial factors have cancelled and the remaining summand
is componentwise, a finite sum over all component-size choices factors into
the product of the separate size sums.  This is the finite form of the
reordering in (5.68); no convergence claim for the paper's infinite size
sums is hidden in the statement. -/
theorem proposition516Equation568_finite_componentSizeSum_factorization
    {Component : Type*} [Fintype Component]
    {ComponentSize : Component → Type*}
    [∀ component, Fintype (ComponentSize component)]
    (componentTerm : ∀ component, ComponentSize component → ℝ) :
    (∑ size : ∀ component, ComponentSize component,
        ∏ component, componentTerm component (size component)) =
      ∏ component, ∑ size, componentTerm component size := by
  exact (Fintype.prod_sum componentTerm).symm

/-- Residual/single specialization of the finite size-sum factorization.
The retained contribution is indexed by `none`, while each discarded
single component is indexed by `some root`, exactly as in Definition 5.14. -/
theorem proposition516Equation568_finite_residualSingleSizeSum_factorization
    {SingleRoot : Type*} [Fintype SingleRoot]
    {ComponentSize : Option SingleRoot → Type*}
    [∀ component, Fintype (ComponentSize component)]
    (componentTerm : ∀ component, ComponentSize component → ℝ) :
    (∑ size : ∀ component, ComponentSize component,
        ∏ component, componentTerm component (size component)) =
      (∑ size, componentTerm none size) *
        ∏ root, ∑ size, componentTerm (some root) size := by
  have h := (Fintype.prod_sum componentTerm).symm
  rw [Fintype.prod_option] at h
  exact h

/-- A finite sum may be grouped by the total size and then flattened again.
Every assignment occurs in exactly the fiber of its own total, so this is a
genuine reindexing theorem rather than an aggregate-to-termwise inference. -/
theorem proposition516Equation568_finite_totalFiber_reindex
    {Assignment : Type*} (assignments : Finset Assignment)
    (totalSize : Assignment → ℕ) (term : Assignment → ℝ) :
    (∑ total ∈ assignments.image totalSize,
        ∑ assignment ∈ assignments with totalSize assignment = total,
          term assignment) =
      ∑ assignment ∈ assignments, term assignment := by
  exact Finset.sum_fiberwise_of_maps_to
    (fun assignment hassignment ↦
      Finset.mem_image.mpr ⟨assignment, hassignment, rfl⟩)
    term

/-- Complete finite counterpart of the reordering in (5.68).  The left side
first sums component-size assignments at fixed ambient total size; the right
side independently sums each component size.  This combines an exact fiber
partition with finite product-of-sums distributivity. -/
theorem proposition516Equation568_finite_totalSize_componentFactorization
    {Component : Type*} [Fintype Component]
    {ComponentSize : Component → Type*}
    [∀ component, Fintype (ComponentSize component)]
    (sizeValue : ∀ component, ComponentSize component → ℕ)
    (componentTerm : ∀ component, ComponentSize component → ℝ) :
    (∑ total ∈
        (Finset.univ :
          Finset (∀ component, ComponentSize component)).image
            (fun size ↦ ∑ component, sizeValue component (size component)),
      ∑ size ∈ (Finset.univ :
          Finset (∀ component, ComponentSize component)) with
          (∑ component, sizeValue component (size component)) = total,
        ∏ component, componentTerm component (size component)) =
      ∏ component, ∑ size, componentTerm component size := by
  calc
    (∑ total ∈
        (Finset.univ :
          Finset (∀ component, ComponentSize component)).image
            (fun size ↦ ∑ component, sizeValue component (size component)),
      ∑ size ∈ (Finset.univ :
          Finset (∀ component, ComponentSize component)) with
          (∑ component, sizeValue component (size component)) = total,
        ∏ component, componentTerm component (size component)) =
      ∑ size : ∀ component, ComponentSize component,
        ∏ component, componentTerm component (size component) := by
          simpa using proposition516Equation568_finite_totalFiber_reindex
            (assignments := (Finset.univ :
              Finset (∀ component, ComponentSize component)))
            (totalSize := fun size ↦
              ∑ component, sizeValue component (size component))
            (term := fun size ↦
              ∏ component, componentTerm component (size component))
    _ = ∏ component, ∑ size, componentTerm component size :=
      proposition516Equation568_finite_componentSizeSum_factorization
        componentTerm

/-- Exact finite algebra of equations (5.67)--(5.68).  At each fixed total
size the multinomial allocation count, the component orbit factorials, and
the ambient inverse factorial cancel pointwise; only then are the finite
total-size fibers flattened and the independent component sums factored. -/
theorem proposition516Equations567To568_finite_exactFactorization
    {Component : Type*} [Fintype Component]
    {ComponentSize : Component → Type*}
    [∀ component, Fintype (ComponentSize component)]
    (sizeValue : ∀ component, ComponentSize component → ℕ)
    (componentTerm : ∀ component, ComponentSize component → ℝ) :
    (∑ total ∈
        (Finset.univ :
          Finset (∀ component, ComponentSize component)).image
            (fun size ↦ ∑ component, sizeValue component (size component)),
      ∑ size ∈ (Finset.univ :
          Finset (∀ component, ComponentSize component)) with
          (∑ component, sizeValue component (size component)) = total,
        ((1 / (Nat.factorial total : ℝ)) *
          ((Nat.multinomial Finset.univ
              (fun component ↦ sizeValue component (size component)) : ℝ) *
            ∏ component,
              (Nat.factorial (sizeValue component (size component)) : ℝ))) *
          ∏ component, componentTerm component (size component)) =
      ∏ component, ∑ size, componentTerm component size := by
  calc
    (∑ total ∈
        (Finset.univ :
          Finset (∀ component, ComponentSize component)).image
            (fun size ↦ ∑ component, sizeValue component (size component)),
      ∑ size ∈ (Finset.univ :
          Finset (∀ component, ComponentSize component)) with
          (∑ component, sizeValue component (size component)) = total,
        ((1 / (Nat.factorial total : ℝ)) *
          ((Nat.multinomial Finset.univ
              (fun component ↦ sizeValue component (size component)) : ℝ) *
            ∏ component,
              (Nat.factorial (sizeValue component (size component)) : ℝ))) *
          ∏ component, componentTerm component (size component)) =
      ∑ total ∈
        (Finset.univ :
          Finset (∀ component, ComponentSize component)).image
            (fun size ↦ ∑ component, sizeValue component (size component)),
        ∑ size ∈ (Finset.univ :
            Finset (∀ component, ComponentSize component)) with
            (∑ component, sizeValue component (size component)) = total,
          ∏ component, componentTerm component (size component) := by
            apply Finset.sum_congr rfl
            intro total _
            apply Finset.sum_congr rfl
            intro size hsize
            have htotal :
                (∑ component, sizeValue component (size component)) = total :=
              (Finset.mem_filter.mp hsize).2
            rw [← htotal]
            rw [proposition516Equation567_multinomial_factorial_cancel]
            exact one_mul _
    _ = ∏ component, ∑ size, componentTerm component size :=
      proposition516Equation568_finite_totalSize_componentFactorization
        sizeValue componentTerm

end

end Boltzmann.HardSphere
