module

public import Boltzmann.HardSphere.Definition514MarkedOrbitProductReindexing

/-!
# Literal ambient-root restriction for the actual independent components

In (5.58)--(5.61), printed pp. 52--53, the retained component is evaluated
at the retained ambient roots and each single component at its displayed
discarded root. The existing independent realization stores the retained
root-set equality, while each normalized single uses the literal root
carrier `[1]`. This file constructs that exact coordinate family from one
ambient configuration. It does not assume unrelated component coordinates
or identify an operator with a product.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

noncomputable section

variable {parameters : Definition57Parameters} {ell d : ℕ} {Q : Finset ℕ}

/-- Restrict the ambient roots to the actual retained root set, and send
the normalized single root to its original displayed discarded root. -/
def definition514Equation561RealizedComponentRootRestriction
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (z : Definition514RootLabelConfiguration d Q) :
    Definition514Equation561RealizedComponentRootConfigurations d realization
  | none => fun label => z ⟨label.1, rhs.classChoice.retainedRootLabels_subset (by
      rw [← realization.retainedRootLabels_eq]
      exact label.2)⟩
  | some root => fun _ => z ⟨root.1, (Finset.mem_sdiff.mp root.2).1⟩

/-- The retained coordinate uses the identical physical root label. -/
theorem definition514Equation561RealizedComponentRootRestriction_none
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (z : Definition514RootLabelConfiguration d Q)
    (label : {label : ℕ // label ∈ realization.retainedRepresentative.rootLabels}) :
    definition514Equation561RealizedComponentRootRestriction realization z none label =
      z ⟨label.1, rhs.classChoice.retainedRootLabels_subset (by
        rw [← realization.retainedRootLabels_eq]
        exact label.2)⟩ := rfl

/-- Every coordinate in the normalized singleton carrier is evaluated at
the same original discarded root, not at the ambient label `1`. -/
theorem definition514Equation561RealizedComponentRootRestriction_some
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (z : Definition514RootLabelConfiguration d Q)
    (root : Definition514Equation561DiscardedRoot rhs.classChoice)
    (label : {label : ℕ // label ∈ Finset.Icc 1 1}) :
    definition514Equation561RealizedComponentRootRestriction realization z (some root) label =
      z ⟨root.1, (Finset.mem_sdiff.mp root.2).1⟩ := rfl

end

end Boltzmann.HardSphere
