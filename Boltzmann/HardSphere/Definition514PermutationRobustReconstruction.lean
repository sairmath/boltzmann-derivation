module

public import Boltzmann.HardSphere.Definition514FiniteComponentAssembly

/-!
# Permutation-robust component reconstruction for equation (5.61)

The independent carrier for equation (5.61) stores an arbitrary nodup
`componentOrder`, while the canonical Definition-5.14 decoder uses the
implementation order supplied by `Finset.univ.toList`.  Those lists enumerate
the same component family, but they need not be literally equal: in
particular, `Equiv.optionCongr` fixes the retained slot `none` and therefore
cannot move it to a different list position.

This module replaces the legacy list-equality boundary by the exact invariant
that the paper uses: a permutation of the complete component family.  It also
proves two stronger implementation bridges.

* every decoded component has a unique position in the independently stored
  component order, and its allocation block at that position is recovered
  literally;
* the complete canonical block list and the independently stored block list
  are `List.Perm`, preserving multiplicities (including repeated empty
  blocks), rather than merely having equal unions or equal cardinalities.

No exact-`F` structural closure or canonical restriction isomorphism is
constructed here.  They remain precisely the named hypotheses inherited from
the finite assembly frontier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Classical
open Definition514MarkedExactFAtRootIso

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}

/-! ## A generic order-independent reconstruction certificate -/

/-- Exact component reconstruction data with no artificial equality between
two implementation lists.  The `componentBlock_eq` field is indexed by the
actual decoded component and hence already gives the paper-level family
identification pointwise. -/
structure Definition514Equation561PermutationRobustExactFComponentReconstruction
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) where
  ambient : Definition514MarkedExactFAtRoot parameters ell Q
  retainedIso : Definition514AnyRootMarkedExactFIso
    (canonicalRetainedAnyRootMarkedExactF ambient)
    realization.retainedRepresentative
  discardedRootEquiv :
    Definition514SingleRoot ambient.molecule ambient.previousLabels ≃
      Definition514Equation561DiscardedRoot rhs.classChoice
  discardedRootEquiv_label : ∀ root,
    (discardedRootEquiv root).1 = ambient.molecule.1.labels root.1
  singleIso : ∀ root,
    LabeledMoleculeIso
      (definition514NormalizedSingleComponent ambient.molecule
        ambient.previousLabels root)
      (realization.singleRepresentatives (discardedRootEquiv root)).1
  ambientNonrootLabels_eq :
    ambient.molecule.1.labels.nonrootLabelSet
        ambient.molecule.1.data.layers = rhs.ambientNonrootLabels
  componentBlock_eq : ∀ part,
    definition514ActualComponentNonrootLabelSet ambient.molecule
        ambient.previousLabels part =
      realization.componentBlocks
        ((Equiv.optionCongr discardedRootEquiv) part)

namespace Definition514Equation561PermutationRobustExactFComponentReconstruction

variable {rhs : Definition514Equation561IndependentRHS parameters ell Q}
variable {realization : Definition514Equation561IndependentRHSRealization rhs}

/-- Explicit equivalence from intrinsic decoder components to the independent
literal-root component carrier. -/
def componentEquiv
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization) :
    Option (Definition514SingleRoot reconstruction.ambient.molecule
      reconstruction.ambient.previousLabels) ≃
      Definition514Equation561Component rhs.classChoice :=
  Equiv.optionCongr reconstruction.discardedRootEquiv

@[simp]
theorem componentEquiv_none
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization) :
    reconstruction.componentEquiv none = none :=
  rfl

@[simp]
theorem componentEquiv_some
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization)
    (root : Definition514SingleRoot reconstruction.ambient.molecule
      reconstruction.ambient.previousLabels) :
    reconstruction.componentEquiv (some root) =
      some (reconstruction.discardedRootEquiv root) :=
  rfl

/-- The independent displayed order and the canonical decoder order enumerate
exactly the same components.  Literal equality is neither needed nor true for
an arbitrary stored order. -/
theorem componentOrder_perm
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization) :
    rhs.componentOrder.Perm
      ((Finset.univ : Finset (Option
        (Definition514SingleRoot reconstruction.ambient.molecule
          reconstruction.ambient.previousLabels))).toList.map
        reconstruction.componentEquiv) := by
  apply (List.perm_ext_iff_of_nodup rhs.componentOrder_nodup ?_).2
  · intro part
    constructor
    · intro _
      exact List.mem_map.mpr
        ⟨reconstruction.componentEquiv.symm part,
          Finset.mem_toList.mpr (Finset.mem_univ _),
          reconstruction.componentEquiv.apply_symm_apply part⟩
    · intro _
      apply List.mem_toFinset.mp
      rw [rhs.componentOrder_toFinset]
      exact Finset.mem_univ part
  · apply List.Nodup.map reconstruction.componentEquiv.injective
    exact Finset.nodup_toList _

/-- Every realization field `componentBlocks` is forced pointwise by its
stored exact allocation-list equation.  This proof uses the component's
actual occurrence in the nodup display list; it does not infer a termwise
identity from an aggregate cardinality. -/
theorem realization_componentBlock_eq_independentComponentBlock
    (part : Definition514Equation561Component rhs.classChoice) :
    realization.componentBlocks part =
      definition514Equation561IndependentComponentBlock rhs part := by
  have hmap :
      rhs.componentOrder.map realization.componentBlocks =
        rhs.componentOrder.map
          (definition514Equation561IndependentComponentBlock rhs) := by
    rw [← realization.allocation_blocks,
      ← definition514Equation561AllocationBlocks_eq_componentMap rhs]
  have hmem : part ∈ rhs.componentOrder := by
    apply List.mem_toFinset.mp
    rw [rhs.componentOrder_toFinset]
    exact Finset.mem_univ part
  exact List.map_inj_left.mp hmap part hmem

/-- The independently stored position of a decoded component.  It is a
literal index into `rhs.allocation.blocks`, with the exact length cast already
encapsulated by the independent carrier's position map. -/
def decodedAllocationPosition
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization)
    (part : Option (Definition514SingleRoot reconstruction.ambient.molecule
      reconstruction.ambient.previousLabels)) :
    Fin rhs.allocation.blocks.length :=
  definition514Equation561ComponentBlockPosition rhs
    (reconstruction.componentEquiv part)

/-- Exact recognition of the component occupying a decoded component's
independently stored position. -/
theorem componentOrder_get_decodedPosition
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization)
    (part : Option (Definition514SingleRoot reconstruction.ambient.molecule
      reconstruction.ambient.previousLabels)) :
    rhs.componentOrder.get
        (definition514Equation561ComponentPositionEquiv rhs
          (reconstruction.componentEquiv part)) =
      reconstruction.componentEquiv part :=
  definition514Equation561ComponentPositionEquiv_get rhs
    (reconstruction.componentEquiv part)

/-- Strongest pointwise block recovery: at the unique independent allocation
position of an intrinsic decoded component, the literal stored block is
exactly that component's actual ambient nonroot-label set. -/
theorem allocationBlock_get_decodedPosition
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization)
    (part : Option (Definition514SingleRoot reconstruction.ambient.molecule
      reconstruction.ambient.previousLabels)) :
    rhs.allocation.blocks.get
        (reconstruction.decodedAllocationPosition part) =
      definition514ActualComponentNonrootLabelSet
        reconstruction.ambient.molecule
        reconstruction.ambient.previousLabels part := by
  calc
    rhs.allocation.blocks.get
        (reconstruction.decodedAllocationPosition part) =
        definition514Equation561IndependentComponentBlock rhs
          (reconstruction.componentEquiv part) := rfl
    _ = realization.componentBlocks
          (reconstruction.componentEquiv part) :=
      (realization_componentBlock_eq_independentComponentBlock
        (realization := realization) (reconstruction.componentEquiv part)).symm
    _ = definition514ActualComponentNonrootLabelSet
          reconstruction.ambient.molecule
          reconstruction.ambient.previousLabels part :=
      (reconstruction.componentBlock_eq part).symm

/-- Exact complete block-family recovery up to the unavoidable display-order
permutation.  `List.Perm` preserves all block multiplicities, so this remains
correct when several components have the empty nonroot block. -/
theorem allocationBlocks_perm_recovered
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization) :
    (definition514CanonicalOrderedNonrootLabelAllocation
      reconstruction.ambient.molecule
      reconstruction.ambient.previousLabels).blocks.Perm
        rhs.allocation.blocks := by
  rw [definition514CanonicalOrderedNonrootLabelAllocation_blocks,
    realization.allocation_blocks]
  have hpointwise :
      (Finset.univ : Finset (Option
        (Definition514SingleRoot reconstruction.ambient.molecule
          reconstruction.ambient.previousLabels))).toList.map
          (definition514ActualComponentNonrootLabelSet
            reconstruction.ambient.molecule
            reconstruction.ambient.previousLabels) =
        (((Finset.univ : Finset (Option
          (Definition514SingleRoot reconstruction.ambient.molecule
            reconstruction.ambient.previousLabels))).toList.map
            reconstruction.componentEquiv).map
              realization.componentBlocks) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro part _
    exact reconstruction.componentBlock_eq part
  rw [hpointwise]
  exact (reconstruction.componentOrder_perm.map
    realization.componentBlocks).symm

/-- Equivalent reverse orientation, useful when rewriting from the
independent recursive allocation toward the canonical decoder. -/
theorem allocationBlocks_perm_canonical
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization) :
    rhs.allocation.blocks.Perm
      (definition514CanonicalOrderedNonrootLabelAllocation
        reconstruction.ambient.molecule
        reconstruction.ambient.previousLabels).blocks :=
  reconstruction.allocationBlocks_perm_recovered.symm

/-! ## Semantic recovery, independent of display order -/

/-- The actual retained restriction recovers the independently selected
literal root set. -/
theorem retainedRootLabels_recovered
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization) :
    definition514CanonicalRetainedRootLabels reconstruction.ambient =
      rhs.classChoice.retainedRootLabels := by
  calc
    definition514CanonicalRetainedRootLabels reconstruction.ambient =
        (canonicalRetainedAnyRootMarkedExactF
          reconstruction.ambient).rootLabels := rfl
    _ = realization.retainedRepresentative.rootLabels :=
      reconstruction.retainedIso.rootLabels_eq
    _ = rhs.classChoice.retainedRootLabels :=
      realization.retainedRootLabels_eq

/-- The actual retained restriction recovers the independently selected
marked quotient class, including the linewise marking relation. -/
theorem retainedClass_recovered
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization) :
    definition514AnyRootMarkedExactFClass parameters ell
        (canonicalRetainedAnyRootMarkedExactF reconstruction.ambient) =
      rhs.classChoice.retainedClass := by
  calc
    definition514AnyRootMarkedExactFClass parameters ell
        (canonicalRetainedAnyRootMarkedExactF reconstruction.ambient) =
      definition514AnyRootMarkedExactFClass parameters ell
        realization.retainedRepresentative :=
          Quotient.sound ⟨reconstruction.retainedIso⟩
    _ = rhs.classChoice.retainedClass := realization.retainedClass_eq

/-- The retained previous-label marking is recovered linewise; it is not
replaced by an equality of marking cardinalities. -/
theorem retainedPrevious_mem_recovered
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization)
    (line :
      (canonicalRetainedAnyRootMarkedExactF
        reconstruction.ambient).marked.molecule.1.data.incidence.Line) :
    realization.retainedRepresentative.marked.molecule.1.labels
          (reconstruction.retainedIso.moleculeIso.dataIso.incidenceIso.lineEquiv
            line) ∈ realization.retainedPreviousLabels ↔
      (canonicalRetainedAnyRootMarkedExactF
        reconstruction.ambient).marked.molecule.1.labels line ∈
        (canonicalRetainedAnyRootMarkedExactF
          reconstruction.ambient).marked.previousLabels :=
  reconstruction.retainedIso.previous_mem_map line

/-- Every actual normalized one-root restriction recovers the independently
selected Definition-5.11 quotient class at the corresponding literal root. -/
theorem singleClass_recovered
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization)
    (root : Definition514SingleRoot reconstruction.ambient.molecule
      reconstruction.ambient.previousLabels) :
    definition514CanonicalSingleDefinition511TClass
        reconstruction.ambient root =
      rhs.classChoice.singleClasses
        (reconstruction.discardedRootEquiv root) := by
  calc
    definition514CanonicalSingleDefinition511TClass
        reconstruction.ambient root =
      definition511FClass parameters ell 1
        (definition514NormalizedSingleComponentExactT
          reconstruction.ambient.molecule
          reconstruction.ambient.previousLabels root) := rfl
    _ = definition511FClass parameters ell 1
        (realization.singleRepresentatives
          (reconstruction.discardedRootEquiv root)) := by
      apply (definition511FClass_eq_iff parameters ell 1
        (definition514NormalizedSingleComponentExactT
          reconstruction.ambient.molecule
          reconstruction.ambient.previousLabels root)
        (realization.singleRepresentatives
          (reconstruction.discardedRootEquiv root))).mpr
      exact ⟨reconstruction.singleIso root⟩
    _ = rhs.classChoice.singleClasses
        (reconstruction.discardedRootEquiv root) :=
      realization.singleClass_eq _

/-- Order-independent analogue of the old recovery conjunction.  All
paper-facing classes and literal carriers are recovered exactly; only the
recursive implementation block list is compared by its exact permutation
class. -/
theorem forward_componentData_recovered
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization) :
    definition514CanonicalRetainedRootLabels reconstruction.ambient =
        rhs.classChoice.retainedRootLabels ∧
      definition514AnyRootMarkedExactFClass parameters ell
          (canonicalRetainedAnyRootMarkedExactF reconstruction.ambient) =
        rhs.classChoice.retainedClass ∧
      (∀ root,
        definition514CanonicalSingleDefinition511TClass
            reconstruction.ambient root =
          rhs.classChoice.singleClasses
            (reconstruction.discardedRootEquiv root)) ∧
      reconstruction.ambient.molecule.1.labels.nonrootLabelSet
          reconstruction.ambient.molecule.1.data.layers =
        rhs.ambientNonrootLabels ∧
      (definition514CanonicalOrderedNonrootLabelAllocation
        reconstruction.ambient.molecule
        reconstruction.ambient.previousLabels).blocks.Perm
          rhs.allocation.blocks := by
  exact ⟨reconstruction.retainedRootLabels_recovered,
    reconstruction.retainedClass_recovered,
    reconstruction.singleClass_recovered,
    reconstruction.ambientNonrootLabels_eq,
    reconstruction.allocationBlocks_perm_recovered⟩

end Definition514Equation561PermutationRobustExactFComponentReconstruction

/-! ## Specialization to the C627 finite assembly -/

/-- Canonical decoder identifications still required after the C627 exact-F
structural closure, with the spurious component-list equality removed. -/
structure Definition514Equation561FiniteAssemblyPermutationRobustDecoderClosure
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (structural :
      Definition514Equation561FiniteAssemblyStructuralClosure realization) where
  retainedIso : Definition514AnyRootMarkedExactFIso
    (canonicalRetainedAnyRootMarkedExactF
      (definition514Equation561AssembledMarkedExactFAtRoot
        realization structural))
    realization.retainedRepresentative
  discardedRootEquiv :
    Definition514SingleRoot
        (definition514Equation561AssembledMarkedExactFAtRoot
          realization structural).molecule
        (definition514Equation561AssembledMarkedExactFAtRoot
          realization structural).previousLabels ≃
      Definition514Equation561DiscardedRoot rhs.classChoice
  discardedRootEquiv_label : ∀ root,
    (discardedRootEquiv root).1 =
      (definition514Equation561AssembledMarkedExactFAtRoot
        realization structural).molecule.1.labels root.1
  singleIso : ∀ root,
    LabeledMoleculeIso
      (definition514NormalizedSingleComponent
        (definition514Equation561AssembledMarkedExactFAtRoot
          realization structural).molecule
        (definition514Equation561AssembledMarkedExactFAtRoot
          realization structural).previousLabels root)
      (realization.singleRepresentatives (discardedRootEquiv root)).1
  componentBlock_eq : ∀ part,
    definition514ActualComponentNonrootLabelSet
        (definition514Equation561AssembledMarkedExactFAtRoot
          realization structural).molecule
        (definition514Equation561AssembledMarkedExactFAtRoot
          realization structural).previousLabels part =
      realization.componentBlocks
        ((Equiv.optionCongr discardedRootEquiv) part)

/-- The C627 assembly plus the permutation-robust decoder certificate yields
the generic order-independent reconstruction package. -/
def definition514Equation561PermutationRobustReconstruction_of_finiteAssembly
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (structural :
      Definition514Equation561FiniteAssemblyStructuralClosure realization)
    (decoder :
      Definition514Equation561FiniteAssemblyPermutationRobustDecoderClosure
        realization structural) :
    Definition514Equation561PermutationRobustExactFComponentReconstruction
      realization where
  ambient := definition514Equation561AssembledMarkedExactFAtRoot
    realization structural
  retainedIso := decoder.retainedIso
  discardedRootEquiv := decoder.discardedRootEquiv
  discardedRootEquiv_label := decoder.discardedRootEquiv_label
  singleIso := decoder.singleIso
  ambientNonrootLabels_eq :=
    definition514Equation561AssembledMolecule_nonrootLabelSet realization
  componentBlock_eq := decoder.componentBlock_eq

/-! ## Compatibility with the legacy equality-based certificate -/

/-- Every legacy reconstruction is permutation-robust after forgetting its
unnecessary exact list equality. -/
def Definition514Equation561ExactFComponentReconstruction.toPermutationRobust
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561ExactFComponentReconstruction realization) :
    Definition514Equation561PermutationRobustExactFComponentReconstruction
      realization where
  ambient := reconstruction.ambient
  retainedIso := reconstruction.retainedIso
  discardedRootEquiv := reconstruction.discardedRootEquiv
  discardedRootEquiv_label := reconstruction.discardedRootEquiv_label
  singleIso := reconstruction.singleIso
  ambientNonrootLabels_eq := reconstruction.ambientNonrootLabels_eq
  componentBlock_eq := reconstruction.componentBlock_eq

/-- A permutation-robust reconstruction upgrades to the legacy interface only
under the additional literal order equality.  This theorem isolates exactly
the stronger, generally unavailable implementation premise. -/
def Definition514Equation561PermutationRobustExactFComponentReconstruction.toLegacy
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization)
    (componentOrder_eq : rhs.componentOrder =
      (Finset.univ : Finset (Option
        (Definition514SingleRoot reconstruction.ambient.molecule
          reconstruction.ambient.previousLabels))).toList.map
        reconstruction.componentEquiv) :
    Definition514Equation561ExactFComponentReconstruction realization where
  ambient := reconstruction.ambient
  retainedIso := reconstruction.retainedIso
  discardedRootEquiv := reconstruction.discardedRootEquiv
  discardedRootEquiv_label := reconstruction.discardedRootEquiv_label
  singleIso := reconstruction.singleIso
  ambientNonrootLabels_eq := reconstruction.ambientNonrootLabels_eq
  componentBlock_eq := reconstruction.componentBlock_eq
  componentOrder_eq := componentOrder_eq

end

end Boltzmann.HardSphere
