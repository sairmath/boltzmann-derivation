module

public import Boltzmann.HardSphere.Definition514AssembledRetainedMarkedRecovery
public import Boltzmann.HardSphere.Definition514AssembledNormalizedSingleRecovery
public import Boltzmann.HardSphere.Definition514AssembledCanonicalAllocationRecovery
public import Boltzmann.HardSphere.Definition514PermutationRobustReconstruction

/-!
# Constructed permutation-robust decoder of the actual finite assembly

Proposition 5.16, printed pp. 52--53, (5.61)--(5.64), requires its
independently assembled component data to be recovered by the canonical
retained/single decomposition. Here every field of the existing
permutation-robust decoder is constructed for that actual assembly:
retained marked and normalized-single isomorphisms, the literal
discarded-root equivalence and its label reader, and each allocation block.

The structural certificate is the already proved actual closure.
Neither structural membership nor a decoder is an added premise.
Arbitrary displayed orders remain permitted; no equality with the
canonical display order is asserted. This reconstructs actual component
data, not the outer quotient bijection, pointwise Penrose factorization,
analytic integrals, or all conclusions of Proposition 5.16.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
variable {rhs : Definition514Equation561IndependentRHS parameters ell Q}

/-- Every canonical decoder field is supplied by the actual finite
assembly and its proved structural membership, without extra premises. -/
def definition514Equation561FiniteAssembly_permutationRobustDecoderClosure
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    Definition514Equation561FiniteAssemblyPermutationRobustDecoderClosure
      realization
      (definition514Equation561FiniteAssembly_structuralClosure realization) where
  retainedIso := definition514Equation561AssembledRetainedMarkedIso realization
  discardedRootEquiv := definition514Equation561AssembledDiscardedRootEquiv realization
  discardedRootEquiv_label :=
    definition514Equation561AssembledDiscardedRootEquiv_apply_val realization
  singleIso := definition514Equation561AssembledNormalizedSingleComponentIso realization
  componentBlock_eq := definition514Equation561Assembled_componentBlock_eq realization

/-- The original independent-RHS realization has an actual complete
component-reconstruction certificate with only permutation-level order
recovery. No supplied structural or decoder certificate remains. -/
def definition514Equation561ActualPermutationRobustReconstruction
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    Definition514Equation561PermutationRobustExactFComponentReconstruction realization :=
  definition514Equation561PermutationRobustReconstruction_of_finiteAssembly
    realization (definition514Equation561FiniteAssembly_structuralClosure realization)
    (definition514Equation561FiniteAssembly_permutationRobustDecoderClosure realization)

end

end Boltzmann.HardSphere
