module

public import Boltzmann.HardSphere.Proposition516Equation568InfiniteSumReordering

/-!
# Conditional allocation-count factorization template for (5.67)--(5.68)

This file combines the genuine ordered label-allocation carrier with the
absolute-summability theorem for an abstract finite family of component
series.  The outer total-size index is represented by its exact fiber; an
explicit equivalence shows that these fibers partition all component-size
choices.  It does not construct the paper's Definition-5.7 molecule
decomposition, identify that decomposition with allocations and component
classes, prove covariance of its summand, or establish the required
class-series absolute summability.  Thus it is not equation (5.68) or (5.61).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical
open scoped BigOperators Topology

noncomputable section

universe u v w

/-- Assignments grouped by their natural-valued total are explicitly
equivalent to the ungrouped assignment carrier. -/
def proposition516Equation568TotalFiberEquiv
    (Assignment : Type u) (totalSize : Assignment → ℕ) :
    (Σ total : ℕ, {assignment : Assignment // totalSize assignment = total}) ≃
      Assignment where
  toFun entry := entry.2.1
  invFun assignment :=
    ⟨totalSize assignment, ⟨assignment, rfl⟩⟩
  left_inv entry := by
    rcases entry with ⟨total, ⟨assignment, htotal⟩⟩
    subst total
    rfl
  right_inv _ := rfl

/-- Infinite-sum version of grouping assignments by total size.  This is a
pure equivalence reindexing, so it does not smuggle in a convergence claim. -/
theorem proposition516Equation568_tsum_totalFiber_reindex
    {Assignment : Type u} (totalSize : Assignment → ℕ)
    (term : Assignment → ℝ) :
    (∑' entry : Σ total : ℕ,
        {assignment : Assignment // totalSize assignment = total},
      term entry.2.1) =
      ∑' assignment, term assignment := by
  exact (proposition516Equation568TotalFiberEquiv
    Assignment totalSize).tsum_eq term

/-- The literal fixed-total summand after expanding the genuine allocation
carrier and all component orbit factorials. -/
def proposition516Equation568ActualFiberTerm
    {Label Component : Type*} [DecidableEq Label] [Fintype Component]
    {ComponentSize : Component → Type*}
    (labelsAtTotal : ℕ → Finset Label)
    (sizeValue : ∀ component, ComponentSize component → ℕ)
    (componentTerm : ∀ component, ComponentSize component → ℝ)
    (entry : Σ total : ℕ,
      {sizes : ∀ component, ComponentSize component //
        (∑ component, sizeValue component (sizes component)) = total}) : ℝ :=
  ((1 / (Nat.factorial entry.1 : ℝ)) *
      ((Fintype.card
          (Proposition516OrderedLabelAllocation (labelsAtTotal entry.1)
            ((Finset.univ : Finset Component).toList.map
              (fun component ↦
                sizeValue component (entry.2.1 component)))) : ℝ) *
        ∏ component,
          (Nat.factorial
            (sizeValue component (entry.2.1 component)) : ℝ))) *
    ∏ component, componentTerm component (entry.2.1 component)

/-- On every genuine total-size fiber, the actual allocation cardinality and
the factorial orbit factors cancel before any infinite sums are exchanged. -/
theorem proposition516Equation568ActualFiberTerm_eq_componentProduct
    {Label Component : Type*} [DecidableEq Label] [Fintype Component]
    {ComponentSize : Component → Type*}
    (labelsAtTotal : ℕ → Finset Label)
    (sizeValue : ∀ component, ComponentSize component → ℕ)
    (componentTerm : ∀ component, ComponentSize component → ℝ)
    (hlabelCard : ∀ total, (labelsAtTotal total).card = total)
    (entry : Σ total : ℕ,
      {sizes : ∀ component, ComponentSize component //
        (∑ component, sizeValue component (sizes component)) = total}) :
    proposition516Equation568ActualFiberTerm labelsAtTotal sizeValue
        componentTerm entry =
      ∏ component, componentTerm component (entry.2.1 component) := by
  have hallocationTotal :
      (labelsAtTotal entry.1).card =
        ∑ component, sizeValue component (entry.2.1 component) :=
    (hlabelCard entry.1).trans entry.2.2.symm
  have hcancel :=
    proposition516Equation567_actualLabelAllocation_factorial_cancel_mul
      (labelsAtTotal entry.1)
      (fun component ↦ sizeValue component (entry.2.1 component))
      hallocationTotal
      (fun component ↦ componentTerm component (entry.2.1 component))
  rw [hlabelCard entry.1] at hcancel
  exact hcancel

/-- Conditional infinite algebraic template for the passage
(5.67)--(5.68).  The left side retains outer total-size fibers and the
cardinality of the real disjoint/exhaustive label-allocation carrier, while
the component size carriers and terms remain explicit inputs.  Componentwise
absolute summability proves both absolute summability of this supplied family
and its factorization.  Instantiating it with the paper's molecule classes and
summand still requires the missing carrier and covariance bridges. -/
theorem proposition516Equations567To568_actualInfiniteFactorization
    {Label : Type u} {Component : Type v}
    [DecidableEq Label] [Fintype Component]
    {ComponentSize : Component → Type w}
    (labelsAtTotal : ℕ → Finset Label)
    (sizeValue : ∀ component, ComponentSize component → ℕ)
    (componentTerm : ∀ component, ComponentSize component → ℝ)
    (hlabelCard : ∀ total, (labelsAtTotal total).card = total)
    (hcomponent : ∀ component,
      Summable (fun size ↦ ‖componentTerm component size‖)) :
    Summable (fun entry : Σ total : ℕ,
        {sizes : ∀ component, ComponentSize component //
          (∑ component, sizeValue component (sizes component)) = total} ↦
      ‖proposition516Equation568ActualFiberTerm labelsAtTotal sizeValue
        componentTerm entry‖) ∧
      (∑' entry : Σ total : ℕ,
          {sizes : ∀ component, ComponentSize component //
            (∑ component, sizeValue component (sizes component)) = total},
        proposition516Equation568ActualFiberTerm labelsAtTotal sizeValue
          componentTerm entry) =
        ∏ component, ∑' size, componentTerm component size := by
  let totalSize : (∀ component, ComponentSize component) → ℕ :=
    fun sizes ↦ ∑ component, sizeValue component (sizes component)
  let rawTerm : (∀ component, ComponentSize component) → ℝ :=
    fun sizes ↦ ∏ component, componentTerm component (sizes component)
  obtain ⟨hrawNorm, hrawFactor⟩ :=
    proposition516Equation568_finiteComponent_tsum_product_of_summable_norm
      componentTerm hcomponent
  let fiberEquiv := proposition516Equation568TotalFiberEquiv
    (∀ component, ComponentSize component) totalSize
  have hreindexedNorm : Summable (fun entry ↦ ‖rawTerm (fiberEquiv entry)‖) :=
    (fiberEquiv.summable_iff).2 hrawNorm
  constructor
  · apply hreindexedNorm.congr
    intro entry
    rw [proposition516Equation568ActualFiberTerm_eq_componentProduct
      labelsAtTotal sizeValue componentTerm hlabelCard entry]
    rfl
  · calc
      (∑' entry : Σ total : ℕ,
          {sizes : ∀ component, ComponentSize component //
            (∑ component, sizeValue component (sizes component)) = total},
        proposition516Equation568ActualFiberTerm labelsAtTotal sizeValue
          componentTerm entry) =
          ∑' entry : Σ total : ℕ,
            {sizes : ∀ component, ComponentSize component //
              (∑ component, sizeValue component (sizes component)) = total},
            rawTerm entry.2.1 := by
              apply tsum_congr
              intro entry
              exact proposition516Equation568ActualFiberTerm_eq_componentProduct
                labelsAtTotal sizeValue componentTerm hlabelCard entry
      _ = ∑' sizes : ∀ component, ComponentSize component,
            rawTerm sizes :=
        proposition516Equation568_tsum_totalFiber_reindex totalSize rawTerm
      _ = ∏ component, ∑' size, componentTerm component size := hrawFactor

end

end Boltzmann.HardSphere
