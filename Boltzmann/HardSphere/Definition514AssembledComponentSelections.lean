module

public import Boltzmann.HardSphere.Definition514AssembledResidualSelection
public import Boltzmann.HardSphere.Definition514AssembledSingleComponentFiber
public import Boltzmann.HardSphere.Definition514ComponentRestrictionTransport

/-!
# Exact canonical component selections of the actual finite assembly

The component correspondence preceding (5.58) and used in (5.61), printed
pp. 52--53, selects the complete residual and the components of actual
discarded roots. These finite sets are exactly the images of the allocated
component line carriers under the actual assembled line embeddings.

The residual equality is the proved whole retained owner-image theorem.
For a single component, its exact original root-owner fiber gives both
inclusions, including a genuine line preimage of the actual root. No
nonemptiness is assumed for the residual, no cardinality is substituted
for a carrier equality, and no initial-link coverage is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Classical

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
variable {rhs : Definition514Equation561IndependentRHS parameters ell Q}

/-- Every actual canonical selection is exactly the complete owner image
of its allocated component, under the genuine discarded-root decoder. -/
theorem definition514Equation561Assembled_canonicalComponentSet_eq_componentImage
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (part : Option (Definition514SingleRoot
      (definition514Equation561AssembledExactFAtRoot realization
        (definition514Equation561FiniteAssembly_structuralClosure realization))
      (definition514Equation561AssembledPreviousLabels realization))) :
    definition514ActualComponentSet
        (definition514Equation561AssembledExactFAtRoot realization
          (definition514Equation561FiniteAssembly_structuralClosure realization))
        (definition514Equation561AssembledPreviousLabels realization) part =
      (definition514Equation561AllocatedComponent realization
        ((Equiv.optionCongr
          (definition514Equation561AssembledDiscardedRootEquiv realization)) part)
        ).data.incidence.lineFinset.image
        (fun line => definition57ExactComponentOfLine
          (definition514Equation561AssembledMolecule realization)
          (definition514Equation561AssembledComponentLineEmbedding realization
            ((Equiv.optionCongr
              (definition514Equation561AssembledDiscardedRootEquiv realization)) part)
            line)) := by
  cases part with
  | none =>
      exact definition514Equation561Assembled_canonicalResidual_eq_retainedComponentImage
        realization
  | some root =>
      let assembled := definition514Equation561AssembledMolecule realization
      let allocatedRoot := definition514Equation561AssembledDiscardedRootEquiv realization root
      change {definition57ExactComponentOfLine assembled root.1} =
        (definition514Equation561AllocatedSingleMolecule realization allocatedRoot
          ).data.incidence.lineFinset.image
          (fun line => definition57ExactComponentOfLine assembled
            (definition514Equation561AssembledComponentLineEmbedding
              realization (some allocatedRoot) line))
      symm
      ext component
      constructor
      · intro member
        obtain ⟨line, _lineMember, rfl⟩ := Finset.mem_image.mp member
        apply Finset.mem_singleton.mpr
        exact (definition514Equation561AssembledSingleRoot_componentOwner_eq_iff
          realization root _).mpr ⟨line, rfl⟩
      · intro member
        have equal := Finset.mem_singleton.mp member
        obtain ⟨sourceRoot, rootImage⟩ :=
          (definition514Equation561AssembledSingleRoot_componentOwner_eq_iff
            realization root root.1).mp rfl
        exact Finset.mem_image.mpr ⟨sourceRoot, Finset.mem_univ sourceRoot,
          (congrArg (definition57ExactComponentOfLine assembled) rootImage).trans equal.symm⟩

end

end Boltzmann.HardSphere
