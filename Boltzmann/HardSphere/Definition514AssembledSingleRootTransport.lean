module

public import Boltzmann.HardSphere.Definition514DisjointUnionSingleRoot
public import Boltzmann.HardSphere.Definition514FiniteAssemblyComponentOwnership
public import Boltzmann.HardSphere.Definition514FiniteAssemblyLineCoverage

/-!
# Literal single-root transport into the actual complete assembly

Source: locked `2408.07818v3`, Definition 5.14 and Proposition 5.16,
printed pp. 49--54, especially the single-component decomposition and
inverse assembly in (5.58)--(5.64), pp. 52--53.

Every recorded component embedding of the actual finite assembly preserves
and reflects the literal single-root predicate.  Root status and component
ownership come from the actual list recursion.  Joint line coverage and
separation of different summands give the entire selected component fiber.
The previous marking is the allocated retained marking in the `none` slot
and is empty in each `some` slot; no target classification or alignment is
assumed.  Empty retained summands and atom-free lines are unchanged.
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

/-- The original single-root predicate of each allocated component is
exactly its predicate at the recorded image in the actual assembly.  All
component-fiber and marking transport data are derived, not supplied. -/
theorem definition514Equation561AssembledComponentLineEmbedding_singleRoot_iff
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (part : Definition514Equation561Component rhs.classChoice)
    (line : (definition514Equation561AllocatedComponent realization part
      ).data.incidence.Line) :
    let assembled := definition514Equation561AssembledMolecule realization
    let source := definition514Equation561AllocatedComponent realization part
    let previous : Finset ℕ := match part with
      | none => definition514Equation561AllocatedPreviousLabels realization
      | some _ => ∅
    let image := definition514Equation561AssembledComponentLineEmbedding
      realization part line
    (assembled.data.layers.IsRootLine image ∧
      definition57ExactComponentOfLine assembled image ∉
        definition514CanonicalResidualComponents assembled
          (definition514Equation561AssembledPreviousLabels realization)) ↔
    (source.data.layers.IsRootLine line ∧
      definition57ExactComponentOfLine source line ∉
        definition514CanonicalResidualComponents source previous) := by
  let assembled := definition514Equation561AssembledMolecule realization
  let source := definition514Equation561AllocatedComponent realization part
  let previous : Finset ℕ := match part with
    | none => definition514Equation561AllocatedPreviousLabels realization
    | some _ => ∅
  let embedding := definition514Equation561AssembledComponentLineEmbedding
    realization part
  have allMembers (current : Definition514Equation561Component rhs.classChoice) :
      current ∈ rhs.componentOrder := by
    apply List.mem_toFinset.mp
    rw [rhs.componentOrder_toFinset]
    exact Finset.mem_univ current
  refine definition514SingleRootPredicate_iff_of_componentFiberEmbedding
    source assembled previous
    (definition514Equation561AssembledPreviousLabels realization)
    embedding line ?_ ?_ ?_ ?_
  · intro current
    exact definition514Equation561AssembledComponentLineEmbedding_isRootLine_iff
      realization part current
  · intro current
    exact definition514Equation561FiniteAssembly_componentOwner_eq_iff
      realization rhs.componentOrder
      (definition514Equation561ComponentOrder_nonempty rhs)
      rhs.componentOrder_nodup part (allMembers part) current line
  · intro target owner
    obtain ⟨otherPart, original, image⟩ :=
      definition514Equation561AssembledComponentLineEmbedding_jointly_surjective
        realization target
    have samePart : otherPart = part := by
      by_contra different
      have separate := definition514Equation561FiniteAssembly_componentOwner_ne
        realization rhs.componentOrder
        (definition514Equation561ComponentOrder_nonempty rhs)
        rhs.componentOrder_nodup otherPart part
        (allMembers otherPart) (allMembers part) different original line
      apply separate
      exact (congrArg (definition57ExactComponentOfLine assembled) image).trans owner
    subst otherPart
    exact ⟨original, image⟩
  · intro current
    dsimp only [assembled, source, embedding, previous]
    rw [definition514Equation561AssembledComponentLineEmbedding_label]
    cases part with
    | none => rfl
    | some single =>
        constructor
        · intro marked
          have inSingle :=
            ((definition514Equation561AllocatedComponent realization (some single)
              ).labels.mem_labelSet _).mpr ⟨current, rfl⟩
          have inRetained :=
            definition514Equation561AllocatedPreviousLabels_subset realization marked
          have disjoint := definition514Equation561AllocatedComponent_labelSet_disjoint
            realization (first := some single) (second := none) (by simp)
          exact False.elim ((Finset.disjoint_left.mp disjoint) inSingle inRetained)
        · intro impossible
          exact False.elim (Finset.notMem_empty _ impossible)

end

end Boltzmann.HardSphere
