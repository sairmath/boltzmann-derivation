module

public import Boltzmann.HardSphere.Definition514FiniteAssemblyStructuralClosure
public import Boltzmann.HardSphere.Definition514AllocatedRetainedResidual
public import Boltzmann.HardSphere.Definition514AssembledSingleRootTransport

/-!
# Literal discarded-root labels of the actual finite assembly

Source: locked `2408.07818v3`, Definition 5.14 and Proposition 5.16,
printed pp. 49--54, especially the actual single-component decomposition
and inverse assembly in (5.58)--(5.64), printed pp. 52--53.

Every single root of the actual independently assembled representative has
exactly one of the original discarded-root labels, and every such label
occurs.  The proof uses actual component coverage and single-root transport:
the retained slot has no single roots, while every root of a single slot
has that slot's literal label.  The resulting equivalence uses the already
proved structural closure, not a new qualification hypothesis or a count
surrogate.  Empty root sets, empty retained slots and arbitrary recorded
component orders remain included.  Component-class and marked residual
recovery are separate conclusions, not asserted by this label equivalence.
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

/-- The actual assembled single-root predicate is exactly membership of
its literal label in the original discarded-root label set. -/
theorem definition514Equation561Assembled_singleRoot_iff_label_mem
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (line : (definition514Equation561AssembledMolecule realization
      ).data.incidence.Line) :
    ((definition514Equation561AssembledMolecule realization
        ).data.layers.IsRootLine line ∧
      definition57ExactComponentOfLine
          (definition514Equation561AssembledMolecule realization) line ∉
        definition514CanonicalResidualComponents
          (definition514Equation561AssembledMolecule realization)
          (definition514Equation561AssembledPreviousLabels realization)) ↔
      (definition514Equation561AssembledMolecule realization).labels line ∈
        Q \ rhs.classChoice.retainedRootLabels := by
  constructor
  · intro single
    obtain ⟨part, original, rfl⟩ :=
      definition514Equation561AssembledComponentLineEmbedding_jointly_surjective
        realization line
    have sourceSingle :=
      (definition514Equation561AssembledComponentLineEmbedding_singleRoot_iff
        realization part original).mp single
    cases part with
    | none =>
        exact False.elim (sourceSingle.2
          (definition514Equation561AllocatedRetained_root_mem_canonicalResidual
            realization original sourceSingle.1))
    | some part =>
        let source := definition514Equation561AllocatedSingleMolecule realization part
        have member := (source.labels.mem_rootLabelSet source.data.layers
          (source.labels original)).mpr ⟨original, sourceSingle.1, rfl⟩
        rw [definition514Equation561AllocatedSingleMolecule_rootLabelSet] at member
        have labelEq : source.labels original = part.1 := Finset.mem_singleton.mp member
        rw [definition514Equation561AssembledComponentLineEmbedding_label]
        change source.labels original ∈ Q \ rhs.classChoice.retainedRootLabels
        rw [labelEq]
        exact part.2
  · intro discarded
    let assembled := definition514Equation561AssembledMolecule realization
    have rootLabel : assembled.labels line ∈
        assembled.labels.rootLabelSet assembled.data.layers := by
      rw [definition514Equation561AssembledMolecule_rootLabelSet]
      exact (Finset.mem_sdiff.mp discarded).1
    obtain ⟨root, rootStatus, labelEq⟩ :=
      (assembled.labels.mem_rootLabelSet assembled.data.layers
        (assembled.labels line)).mp rootLabel
    have rootEq : root = line := assembled.labels.injective labelEq
    have isRoot : assembled.data.layers.IsRootLine line := rootEq ▸ rootStatus
    obtain ⟨part, original, rfl⟩ :=
      definition514Equation561AssembledComponentLineEmbedding_jointly_surjective
        realization line
    have sourceRoot :=
      (definition514Equation561AssembledComponentLineEmbedding_isRootLine_iff
        realization part original).mp isRoot
    apply (definition514Equation561AssembledComponentLineEmbedding_singleRoot_iff
      realization part original).mpr
    refine ⟨sourceRoot, ?_⟩
    cases part with
    | none =>
        let source := definition514Equation561AllocatedRetainedMolecule realization
        have member := (source.labels.mem_rootLabelSet source.data.layers
          (source.labels original)).mpr ⟨original, sourceRoot, rfl⟩
        rw [definition514Equation561AllocatedRetainedMolecule_rootLabelSet] at member
        have targetMember : assembled.labels
            (definition514Equation561AssembledComponentLineEmbedding
              realization none original) ∈ rhs.classChoice.retainedRootLabels := by
          rw [definition514Equation561AssembledComponentLineEmbedding_label]
          exact member
        exact False.elim ((Finset.mem_sdiff.mp discarded).2 targetMember)
    | some part =>
        exact definition514Equation561AllocatedSingle_singleRoot_of_isRootLine
          realization part original sourceRoot

/-- Actual single-root line identities of the proved exact assembly are
equivalent to the independent RHS's original discarded-root labels. -/
def definition514Equation561AssembledDiscardedRootEquiv
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    Definition514SingleRoot
        (definition514Equation561AssembledExactFAtRoot realization
          (definition514Equation561FiniteAssembly_structuralClosure realization))
        (definition514Equation561AssembledPreviousLabels realization) ≃
      Definition514Equation561DiscardedRoot rhs.classChoice :=
  Equiv.ofBijective
    (fun root => ⟨(definition514Equation561AssembledMolecule realization).labels root.1,
      (definition514Equation561Assembled_singleRoot_iff_label_mem
        realization root.1).mp root.2⟩)
    ⟨by
      intro first second equal
      apply Subtype.ext
      exact (definition514Equation561AssembledMolecule realization
        ).labels.injective (congrArg Subtype.val equal),
     by
      intro label
      let assembled := definition514Equation561AssembledMolecule realization
      have member : label.1 ∈ assembled.labels.rootLabelSet assembled.data.layers := by
        rw [definition514Equation561AssembledMolecule_rootLabelSet]
        exact (Finset.mem_sdiff.mp label.2).1
      obtain ⟨root, isRoot, labelEq⟩ :=
        (assembled.labels.mem_rootLabelSet assembled.data.layers label.1).mp member
      have discarded : assembled.labels root ∈ Q \ rhs.classChoice.retainedRootLabels :=
        labelEq.symm ▸ label.2
      have single := (definition514Equation561Assembled_singleRoot_iff_label_mem
        realization root).mpr discarded
      exact ⟨⟨root, isRoot, single.2⟩, Subtype.ext labelEq⟩⟩

/-- The constructed equivalence returns the actual original physical
label of the assembled root, without any relabeling or enumeration. -/
@[simp]
theorem definition514Equation561AssembledDiscardedRootEquiv_apply_val
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (root : Definition514SingleRoot
      (definition514Equation561AssembledExactFAtRoot realization
        (definition514Equation561FiniteAssembly_structuralClosure realization))
      (definition514Equation561AssembledPreviousLabels realization)) :
    (definition514Equation561AssembledDiscardedRootEquiv realization root).1 =
      (definition514Equation561AssembledMolecule realization).labels root.1 :=
  rfl

end

end Boltzmann.HardSphere
