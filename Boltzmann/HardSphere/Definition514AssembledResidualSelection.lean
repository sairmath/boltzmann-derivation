module

public import Boltzmann.HardSphere.Definition514AllocatedRetainedResidual
public import Boltzmann.HardSphere.Definition514AssembledSingleRootTransport

/-!
# Exact retained-component selection in the actual finite assembly

Source: locked `2408.07818v3`, Definition 5.14 and Proposition 5.16,
printed pp. 49--54, especially the retained/single component decomposition
and inverse assembly in (5.58)--(5.64), printed pp. 52--53.

The canonical residual selects the complete-component owner of an arbitrary
allocated line exactly when the line belongs to the retained slot.  The
line need not itself be a root: an actual root in its same original complete
component is supplied by the allocated exact-F certificate.  Exact owner
transport and the already proved root classification then determine the
selection.  Consequently the entire residual component finset is literally
the owner image of all original retained lines, including atom-free lines.

No new qualification, component alignment, or structural-closure premise is
introduced.  Empty retained slots and arbitrary component orders are kept.
This identifies the selector only; it does not yet construct the five
carrier equivalences of a standalone restriction realization.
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

/-- Every allocated line, whether or not a root, has canonically retained
complete-component owner exactly in the actual retained slot. -/
theorem definition514Equation561AssembledComponentLineEmbedding_mem_canonicalResidual_iff
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (part : Definition514Equation561Component rhs.classChoice)
    (line : (definition514Equation561AllocatedComponent realization part
      ).data.incidence.Line) :
    definition57ExactComponentOfLine
        (definition514Equation561AssembledMolecule realization)
        (definition514Equation561AssembledComponentLineEmbedding
          realization part line) ∈
      definition514CanonicalResidualComponents
        (definition514Equation561AssembledMolecule realization)
        (definition514Equation561AssembledPreviousLabels realization) ↔
      part = none := by
  let source := definition514Equation561AllocatedComponent realization part
  let assembled := definition514Equation561AssembledMolecule realization
  have sourceExact := definition514Equation561AllocatedComponent_exact realization part
  obtain ⟨root, rootStatus, rootOwner⟩ := sourceExact.1.2.2.2.1
    (definition57ExactComponentOfLine source line)
  have partMember : part ∈ rhs.componentOrder := by
    apply List.mem_toFinset.mp
    rw [rhs.componentOrder_toFinset]
    exact Finset.mem_univ part
  have sameOwner : definition57ExactComponentOfLine assembled
        (definition514Equation561AssembledComponentLineEmbedding
          realization part root) =
      definition57ExactComponentOfLine assembled
        (definition514Equation561AssembledComponentLineEmbedding
          realization part line) :=
    (definition514Equation561FiniteAssembly_componentOwner_eq_iff
      realization rhs.componentOrder
      (definition514Equation561ComponentOrder_nonempty rhs)
      rhs.componentOrder_nodup part partMember root line).mpr rootOwner
  have targetRoot :=
    (definition514Equation561AssembledComponentLineEmbedding_isRootLine_iff
      realization part root).mpr rootStatus
  rw [← sameOwner]
  cases part with
  | none =>
      constructor
      · intro _
        rfl
      · intro _
        by_contra notSelected
        have sourceSingle :=
          (definition514Equation561AssembledComponentLineEmbedding_singleRoot_iff
            realization none root).mp ⟨targetRoot, notSelected⟩
        exact sourceSingle.2
          (definition514Equation561AllocatedRetained_root_mem_canonicalResidual
            realization root rootStatus)
  | some part =>
      constructor
      · intro selected
        have sourceNot :=
          definition514Equation561AllocatedSingle_singleRoot_of_isRootLine
            realization part root rootStatus
        have targetSingle :=
          (definition514Equation561AssembledComponentLineEmbedding_singleRoot_iff
            realization (some part) root).mpr ⟨rootStatus, sourceNot⟩
        exact False.elim (targetSingle.2 selected)
      · intro impossible
        cases impossible

/-- The complete canonical residual finset is the literal component-owner
image of the original allocated retained line carrier. -/
theorem definition514Equation561Assembled_canonicalResidual_eq_retainedComponentImage
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    definition514CanonicalResidualComponents
        (definition514Equation561AssembledMolecule realization)
        (definition514Equation561AssembledPreviousLabels realization) =
      (definition514Equation561AllocatedRetainedMolecule realization
        ).data.incidence.lineFinset.image (fun line =>
          definition57ExactComponentOfLine
            (definition514Equation561AssembledMolecule realization)
            (definition514Equation561AssembledComponentLineEmbedding
              realization none line)) := by
  let assembled := definition514Equation561AssembledMolecule realization
  apply Finset.ext
  intro component
  constructor
  · intro selected
    have selectedFilter := selected
    unfold definition514CanonicalResidualComponents at selectedFilter
    obtain ⟨line, _lineMember, owner⟩ :=
      Finset.mem_image.mp (Finset.mem_filter.mp selectedFilter).1
    obtain ⟨part, original, image⟩ :=
      definition514Equation561AssembledComponentLineEmbedding_jointly_surjective
        realization line
    have imageOwner : definition57ExactComponentOfLine assembled
        (definition514Equation561AssembledComponentLineEmbedding
          realization part original) = component :=
      (congrArg (definition57ExactComponentOfLine assembled) image).trans owner
    have partEq : part = none :=
      (definition514Equation561AssembledComponentLineEmbedding_mem_canonicalResidual_iff
        realization part original).mp (imageOwner.symm ▸ selected)
    subst part
    exact Finset.mem_image.mpr ⟨original,
      (definition514Equation561AllocatedRetainedMolecule realization
        ).data.incidence.mem_lineFinset original, imageOwner⟩
  · intro member
    obtain ⟨line, _lineMember, rfl⟩ := Finset.mem_image.mp member
    exact (definition514Equation561AssembledComponentLineEmbedding_mem_canonicalResidual_iff
      realization none line).mpr rfl

end

end Boltzmann.HardSphere
