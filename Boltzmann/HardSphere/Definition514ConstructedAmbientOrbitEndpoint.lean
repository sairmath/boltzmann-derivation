module

public import Boltzmann.HardSphere.Definition514AmbientAllocationPermutationEquiv

/-!
# Constructed ambient-orbit endpoint for equation (5.61)

The permutation-robust component reconstruction already constructs the exact
ambient root-fixing permutation/allocation carrier equivalence.  This module
specializes the conditional finite-orbit endpoints to that constructed
equivalence, so their only remaining semantic input is the pointwise Penrose
product law.

No pointwise law is inferred from an equality of finite sums, and no carrier
equivalence is selected from a cardinality identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Definition57Parameters} {ell d : ℕ} {Q : Finset ℕ}

/-- The exact remaining pointwise Penrose obligation after substituting the
constructed ambient permutation/allocation equivalence. -/
def Definition514Equation561ConstructedAmbientPenroseCompatibility
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d Q)
    (roots : Definition514Equation561RealizedComponentRootConfigurations d
      realization) : Prop :=
  Definition514Equation561ReconstructedAmbientPenroseCompatibility penrose
    (definition514Equation561ConstructedAmbientAllocatedPermutationCertificate
      reconstruction)
    epsilon fA cumulant z roots

/-- The identity permutation already forces the scalar factorization at the
stored allocation and identity component permutations.  This is a necessary
consequence of the pointwise law, not a replacement for its nonidentity
instances. -/
theorem Definition514Equation561ConstructedAmbientPenroseCompatibility.identity
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d Q)
    (roots : Definition514Equation561RealizedComponentRootConfigurations d
      realization)
    (compatible :
      Definition514Equation561ConstructedAmbientPenroseCompatibility penrose
        reconstruction epsilon fA cumulant z roots) :
    definition514Equation561ReconstructedAmbientMarkedOrbitTerm penrose
        reconstruction epsilon fA cumulant z 1 =
      ∏ part,
        definition514Equation561ActualMarkedComponentOrbitTerm penrose
          realization epsilon fA cumulant roots part 1 := by
  have identity := compatible
    (1 : NonrootLinePermutation reconstruction.ambient.molecule.1)
  change definition514Equation561ReconstructedAmbientMarkedOrbitTerm penrose
      reconstruction epsilon fA cumulant z 1 =
    ∏ part,
      definition514Equation561ActualMarkedAllocationOrbitTerm penrose
        realization epsilon fA cumulant roots
        (definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
          reconstruction 1).1 part
        ((definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
          reconstruction 1).2 part) at identity
  rw [definition514Equation561ConstructedAmbientAllocatedPermutationEquiv_one]
    at identity
  exact identity

/-- The constructed carrier equivalence reindexes any pointwise-compatible
ambient term into the allocation sum of products of component-orbit sums. -/
theorem definition514Equation561ConstructedAmbientOrbitSum_eq_sum_allocation_prod_sums
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    {reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization}
    (ambientTerm :
      NonrootLinePermutation reconstruction.ambient.molecule.1 → ℝ)
    (componentTerm : Definition514Equation561AllocationCarrier rhs →
      ∀ part : Definition514Equation561Component rhs.classChoice,
        Definition514Equation561RealizedComponentPermutation realization part →
          ℝ)
    (compatible :
      Definition514Equation561AmbientAllocatedOrbitTermCompatibility
        (definition514Equation561ConstructedAmbientAllocatedPermutationCertificate
          reconstruction)
        ambientTerm componentTerm) :
    (∑ permutation :
        NonrootLinePermutation reconstruction.ambient.molecule.1,
        ambientTerm permutation) =
      ∑ allocation : Definition514Equation561AllocationCarrier rhs,
        ∏ part, ∑ permutation, componentTerm allocation part permutation := by
  exact definition514Equation561AmbientOrbitSum_eq_sum_allocation_prod_sums
    (definition514Equation561ConstructedAmbientAllocatedPermutationCertificate
      reconstruction)
    ambientTerm componentTerm compatible

/-- With the constructed carrier equivalence, the genuine reconstructed
ambient marked orbit average is the product of the genuine component orbit
averages under precisely the remaining pointwise compatibility law. -/
theorem definition514Equation561ConstructedAmbientMarkedOrbitAverage_eq
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    {reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization}
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d Q)
    (roots : Definition514Equation561RealizedComponentRootConfigurations d
      realization)
    (compatible :
      Definition514Equation561ConstructedAmbientPenroseCompatibility penrose
        reconstruction epsilon fA cumulant z roots) :
    definition514MarkedEquation542OrbitAverage penrose
        reconstruction.ambient epsilon fA cumulant z =
      ∏ part, definition514MarkedEquation542OrbitAverage penrose
        (definition514Equation561RealizedMarkedComponent realization part)
        epsilon fA cumulant (roots part) := by
  exact definition514Equation561ReconstructedAmbientMarkedOrbitAverage_eq
    penrose
    (definition514Equation561ConstructedAmbientAllocatedPermutationCertificate
      reconstruction)
    epsilon fA cumulant z roots compatible

/-!
This module removes only the already-constructed carrier premise.  It does
not prove the pointwise Penrose compatibility, the outer quotient/class-size
sums, equation (5.61), Proposition 5.16, or Theorem 1.
-/

end

end Boltzmann.HardSphere
