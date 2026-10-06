module

public import Boltzmann.HardSphere.Proposition516Equation567LabelAllocationCount
public import Boltzmann.HardSphere.Proposition516Equation567MultinomialCancellation

/-!
# Actual label-allocation cancellation in equation (5.67)

The coefficient in equation (5.67) is not merely an abstract multinomial:
it counts disjoint allocations of the ambient non-root labels to the displayed
component list.  `Proposition516OrderedLabelAllocation` is that allocation
carrier, and its blocks have the prescribed sizes, are pairwise disjoint, and
exhaust the ambient label set.

This file inserts its proved cardinality into the factorial cancellation.
The result is still the finite, fixed-size combinatorial step of (5.67).  It
does not identify allocations with decompositions of Definition-5.7
molecules, prove the relabeling covariance in (5.65)--(5.66), or exchange the
paper's infinite sums.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical
open scoped BigOperators

noncomputable section

/-- At a fixed size vector, the actual allocation-cardinality factor, all
component orbit factorials, and the ambient inverse factorial cancel. -/
theorem proposition516Equation567_actualLabelAllocation_factorial_cancel
    {Label Component : Type*} [DecidableEq Label]
    [Fintype Component]
    (labels : Finset Label) (componentNonrootCount : Component → ℕ)
    (htotal : labels.card = ∑ component, componentNonrootCount component) :
    (1 / (Nat.factorial labels.card : ℝ)) *
        ((Fintype.card
            (Proposition516OrderedLabelAllocation labels
              ((Finset.univ : Finset Component).toList.map
                componentNonrootCount)) : ℝ) *
          ∏ component,
            (Nat.factorial (componentNonrootCount component) : ℝ)) =
      1 := by
  rw [proposition516Equation567_labelAllocation_card_eq_multinomial
    labels componentNonrootCount htotal, htotal]
  exact proposition516Equation567_multinomial_factorial_cancel
    componentNonrootCount

/-- Weighted form used on each fixed-size summand of (5.67).  Cancellation
occurs before any regrouping or change in the order of summation. -/
theorem proposition516Equation567_actualLabelAllocation_factorial_cancel_mul
    {Label Component : Type*} [DecidableEq Label]
    [Fintype Component]
    (labels : Finset Label) (componentNonrootCount : Component → ℕ)
    (htotal : labels.card = ∑ component, componentNonrootCount component)
    (componentTerm : Component → ℝ) :
    ((1 / (Nat.factorial labels.card : ℝ)) *
        ((Fintype.card
            (Proposition516OrderedLabelAllocation labels
              ((Finset.univ : Finset Component).toList.map
                componentNonrootCount)) : ℝ) *
          ∏ component,
            (Nat.factorial (componentNonrootCount component) : ℝ))) *
        (∏ component, componentTerm component) =
      ∏ component, componentTerm component := by
  rw [proposition516Equation567_actualLabelAllocation_factorial_cancel
    labels componentNonrootCount htotal]
  exact one_mul _

/-- Exact finite algebra of (5.67)--(5.68) with the combinatorial coefficient
realized as the cardinality of the genuine label-allocation carrier.  The
ambient label set is allowed to depend on the fixed total size, as it does in
the paper's outer `n_ell` sum. -/
theorem proposition516Equations567To568_finite_actualLabelAllocationFactorization
    {Label Component : Type*} [DecidableEq Label]
    [Fintype Component]
    {ComponentSize : Component → Type*}
    [∀ component, Fintype (ComponentSize component)]
    (labelsAtTotal : ℕ → Finset Label)
    (sizeValue : ∀ component, ComponentSize component → ℕ)
    (componentTerm : ∀ component, ComponentSize component → ℝ)
    (hlabelCard : ∀ total ∈
      (Finset.univ :
        Finset (∀ component, ComponentSize component)).image
          (fun size ↦ ∑ component, sizeValue component (size component)),
        (labelsAtTotal total).card = total) :
    (∑ total ∈
        (Finset.univ :
          Finset (∀ component, ComponentSize component)).image
            (fun size ↦ ∑ component, sizeValue component (size component)),
      ∑ size ∈ (Finset.univ :
          Finset (∀ component, ComponentSize component)) with
          (∑ component, sizeValue component (size component)) = total,
        ((1 / (Nat.factorial total : ℝ)) *
          ((Fintype.card
              (Proposition516OrderedLabelAllocation (labelsAtTotal total)
                ((Finset.univ : Finset Component).toList.map
                  (fun component ↦
                    sizeValue component (size component)))) : ℝ) *
            ∏ component,
              (Nat.factorial
                (sizeValue component (size component)) : ℝ))) *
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
          ((Fintype.card
              (Proposition516OrderedLabelAllocation (labelsAtTotal total)
                ((Finset.univ : Finset Component).toList.map
                  (fun component ↦
                    sizeValue component (size component)))) : ℝ) *
            ∏ component,
              (Nat.factorial
                (sizeValue component (size component)) : ℝ))) *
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
            intro total htotalMem
            apply Finset.sum_congr rfl
            intro size hsizeMem
            have hsize :
                (∑ component,
                  sizeValue component (size component)) = total :=
              (Finset.mem_filter.mp hsizeMem).2
            have hallocationTotal :
                (labelsAtTotal total).card =
                  ∑ component,
                    sizeValue component (size component) :=
              (hlabelCard total htotalMem).trans hsize.symm
            have hcancel :=
              proposition516Equation567_actualLabelAllocation_factorial_cancel_mul
                (labelsAtTotal total)
                (fun component ↦ sizeValue component (size component))
                hallocationTotal
                (fun component ↦ componentTerm component (size component))
            rw [hlabelCard total htotalMem] at hcancel
            exact hcancel
    _ = ∏ component, ∑ size, componentTerm component size :=
      proposition516Equation568_finite_totalSize_componentFactorization
        sizeValue componentTerm

end

end Boltzmann.HardSphere
