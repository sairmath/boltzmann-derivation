module

public import Boltzmann.HardSphere.Definition514FiniteComponentAssembly

/-!
# Literal retained and single-root qualification after allocation

For the actual inverse assembly of Proposition 5.16, (5.61)--(5.64),
the allocated retained molecule must still satisfy Definition 5.14, and
each allocated one-root molecule must be single relative to its empty
previous marking. These are proved on the existing literal relabelings:
no component recovery, label alignment or additional qualification
hypothesis is supplied. Empty retained molecules are included.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
variable {rhs : Definition514Equation561IndependentRHS parameters ell Q}

/-- The actual allocated retained representative still has all roots
descending into its exact linewise-transported previous-label set. -/
theorem definition514Equation561AllocatedRetained_rootDescends
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    Definition514RootDescendsIntoLabels
      (definition514Equation561AllocatedRetainedMolecule realization)
      (definition514Equation561AllocatedPreviousLabels realization) := by
  let allocated := definition514Equation561AllocatedRetainedMolecule realization
  have previousLines :
      allocated.labels.linesLabeledBy
          (definition514Equation561AllocatedPreviousLabels realization) =
        realization.retainedRepresentative.marked.molecule.1.labels.linesLabeledBy
          realization.retainedPreviousLabels := by
    ext line
    exact (allocated.labels.mem_linesLabeledBy
      (definition514Equation561AllocatedPreviousLabels realization) line).trans
      ((definition514Equation561AllocatedPreviousLabels_mem_iff realization line).trans
        (realization.retainedRepresentative.marked.molecule.1.labels.mem_linesLabeledBy
          realization.retainedPreviousLabels line).symm)
  refine ⟨definition514Equation561AllocatedPreviousLabels_subset realization, ?_⟩
  change Definition514RootDescendsInto allocated.data
    (allocated.labels.linesLabeledBy
      (definition514Equation561AllocatedPreviousLabels realization))
  rw [previousLines]
  exact realization.retainedQualified.2

/-- Every root of the actual allocated one-root representative is a
literal single root relative to the empty previous marking. The uniqueness
uses the original singleton root-label set and injective physical labels,
not a root-count replacement. -/
theorem definition514Equation561AllocatedSingle_singleRoot_of_isRootLine
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (part : Definition514Equation561DiscardedRoot rhs.classChoice)
    (root : (definition514Equation561AllocatedSingleMolecule realization part
      ).data.incidence.Line)
    (isRoot : (definition514Equation561AllocatedSingleMolecule realization part
      ).data.layers.IsRootLine root) :
    definition57ExactComponentOfLine
        (definition514Equation561AllocatedSingleMolecule realization part) root ∉
      definition514CanonicalResidualComponents
        (definition514Equation561AllocatedSingleMolecule realization part) ∅ := by
  let M := definition514Equation561AllocatedSingleMolecule realization part
  let exactM : Definition57ExactFAtRoot parameters ell {part.1} :=
    ⟨M, definition514Equation561AllocatedSingleMolecule_exact realization part⟩
  apply (definition514CanonicalResidual_discarded_iff_single exactM ∅
    (definition57ExactComponentOfLine M root)).mpr
  refine ⟨?_, root, ⟨isRoot, rfl⟩, ?_⟩
  · intro line _
    exact Finset.notMem_empty (M.labels line)
  · intro other otherRoot
    apply M.labels.injective
    have label (line : M.data.incidence.Line)
        (hroot : M.data.layers.IsRootLine line) : M.labels line = part.1 := by
      have member := (M.labels.mem_rootLabelSet M.data.layers (M.labels line)).mpr
        ⟨line, hroot, rfl⟩
      rw [definition514Equation561AllocatedSingleMolecule_rootLabelSet] at member
      exact Finset.mem_singleton.mp member
    exact (label other otherRoot.1).trans (label root isRoot).symm

end

end Boltzmann.HardSphere
