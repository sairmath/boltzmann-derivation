module

public import Boltzmann.HardSphere.Definition514AssembledDiscardedRootEquiv

/-!
# Actual single-component fibers in the independent finite assembly

Source: locked `2408.07818v3`, Definition 5.14 and Proposition 5.16,
printed pp. 49--54, especially the single-component decomposition and
inverse assembly in (5.58)--(5.64), printed pp. 52--53.

Every complete component of an actually allocated one-root representative
contains a root.  Its literal singleton root-label set and label injectivity
force all those roots to coincide, so all its lines have one component
owner.  The original discarded-root label then identifies that source root
with the actual decoded assembled root.  Complete line coverage and the
separation of distinct allocated components give the exact assembled fiber.

No connectedness, qualification, root-preimage, fiber, or line-count premise
is supplied.  Atom-free lines, empty retained slots and arbitrary component
orders are preserved.  This proves the line fiber, not a standalone
five-carrier restriction isomorphism or component-class recovery.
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

/-- Every two lines of the actual allocated single representative have the
same complete-component owner, derived from its exact root coverage. -/
theorem definition514Equation561AllocatedSingle_componentOwner_eq
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (part : Definition514Equation561DiscardedRoot rhs.classChoice)
    (first second : (definition514Equation561AllocatedSingleMolecule
      realization part).data.incidence.Line) :
    definition57ExactComponentOfLine
        (definition514Equation561AllocatedSingleMolecule realization part) first =
      definition57ExactComponentOfLine
        (definition514Equation561AllocatedSingleMolecule realization part) second := by
  let source := definition514Equation561AllocatedSingleMolecule realization part
  have exactSource := definition514Equation561AllocatedSingleMolecule_exact
    realization part
  have rootLabel (root : source.data.incidence.Line)
      (isRoot : source.data.layers.IsRootLine root) : source.labels root = part.1 := by
    have member := (source.labels.mem_rootLabelSet source.data.layers
      (source.labels root)).mpr ⟨root, isRoot, rfl⟩
    rw [definition514Equation561AllocatedSingleMolecule_rootLabelSet] at member
    exact Finset.mem_singleton.mp member
  obtain ⟨firstRoot, firstIsRoot, firstOwner⟩ := exactSource.1.2.2.2.1
    (definition57ExactComponentOfLine source first)
  obtain ⟨secondRoot, secondIsRoot, secondOwner⟩ := exactSource.1.2.2.2.1
    (definition57ExactComponentOfLine source second)
  have rootsEq : firstRoot = secondRoot := source.labels.injective
    ((rootLabel firstRoot firstIsRoot).trans (rootLabel secondRoot secondIsRoot).symm)
  exact firstOwner.symm.trans
    ((congrArg (definition57ExactComponentOfLine source) rootsEq).trans secondOwner)

/-- The complete-component fiber of an actual assembled single root is
exactly the recorded image of its original allocated single representative. -/
theorem definition514Equation561AssembledSingleRoot_componentOwner_eq_iff
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (root : Definition514SingleRoot
      (definition514Equation561AssembledExactFAtRoot realization
        (definition514Equation561FiniteAssembly_structuralClosure realization))
      (definition514Equation561AssembledPreviousLabels realization))
    (line : (definition514Equation561AssembledMolecule realization
      ).data.incidence.Line) :
    let part := definition514Equation561AssembledDiscardedRootEquiv realization root
    definition57ExactComponentOfLine
        (definition514Equation561AssembledMolecule realization) line =
      definition57ExactComponentOfLine
        (definition514Equation561AssembledMolecule realization) root.1 ↔
      ∃ original : (definition514Equation561AllocatedSingleMolecule
          realization part).data.incidence.Line,
        definition514Equation561AssembledComponentLineEmbedding
          realization (some part) original = line := by
  let assembled := definition514Equation561AssembledMolecule realization
  let part := definition514Equation561AssembledDiscardedRootEquiv realization root
  let source := definition514Equation561AllocatedSingleMolecule realization part
  have labelMember : part.1 ∈ source.labels.rootLabelSet source.data.layers := by
    rw [definition514Equation561AllocatedSingleMolecule_rootLabelSet]
    exact Finset.mem_singleton_self _
  obtain ⟨sourceRoot, _sourceIsRoot, sourceLabel⟩ :=
    (source.labels.mem_rootLabelSet source.data.layers part.1).mp labelMember
  have rootImage : definition514Equation561AssembledComponentLineEmbedding
      realization (some part) sourceRoot = root.1 := by
    apply assembled.labels.injective
    exact (definition514Equation561AssembledComponentLineEmbedding_label
      realization (some part) sourceRoot).trans
      (sourceLabel.trans
        (definition514Equation561AssembledDiscardedRootEquiv_apply_val realization root))
  have allMembers (current : Definition514Equation561Component rhs.classChoice) :
      current ∈ rhs.componentOrder := by
    apply List.mem_toFinset.mp
    rw [rhs.componentOrder_toFinset]
    exact Finset.mem_univ current
  constructor
  · intro owners
    obtain ⟨otherPart, original, image⟩ :=
      definition514Equation561AssembledComponentLineEmbedding_jointly_surjective
        realization line
    have samePart : otherPart = some part := by
      by_contra different
      have separate := definition514Equation561FiniteAssembly_componentOwner_ne
        realization rhs.componentOrder
        (definition514Equation561ComponentOrder_nonempty rhs)
        rhs.componentOrder_nodup otherPart (some part)
        (allMembers otherPart) (allMembers (some part)) different original sourceRoot
      apply separate
      exact (congrArg (definition57ExactComponentOfLine assembled) image).trans
        (owners.trans (congrArg (definition57ExactComponentOfLine assembled) rootImage).symm)
    subst otherPart
    exact ⟨original, image⟩
  · rintro ⟨original, rfl⟩
    have sameOwner : definition57ExactComponentOfLine assembled
          (definition514Equation561AssembledComponentLineEmbedding
            realization (some part) original) =
        definition57ExactComponentOfLine assembled
          (definition514Equation561AssembledComponentLineEmbedding
            realization (some part) sourceRoot) :=
      (definition514Equation561FiniteAssembly_componentOwner_eq_iff
        realization rhs.componentOrder
        (definition514Equation561ComponentOrder_nonempty rhs)
        rhs.componentOrder_nodup (some part) (allMembers (some part))
        original sourceRoot).mpr
        (definition514Equation561AllocatedSingle_componentOwner_eq
          realization part original sourceRoot)
    exact sameOwner.trans
      (congrArg (definition57ExactComponentOfLine assembled) rootImage)

end

end Boltzmann.HardSphere
