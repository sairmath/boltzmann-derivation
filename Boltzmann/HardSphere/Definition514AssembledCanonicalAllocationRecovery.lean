module

public import Boltzmann.HardSphere.Definition514AssembledResidualSelection
public import Boltzmann.HardSphere.Definition514AssembledSingleComponentFiber
public import Boltzmann.HardSphere.Definition514ComponentRestrictionTransport

/-!
# Exact canonical allocation blocks of the actual finite assembly

Source: locked `2408.07818v3`, Proposition 5.16, printed pp. 49--54,
especially the literal component decomposition and allocation in
(5.58)--(5.64), printed pp. 52--53.

The existing canonical nonroot-label block is read through its actual
ambient line support.  The proved residual selector and single-component
fiber identify this support with the recorded allocated component image.
Actual root-status and label transport then recover each original allocated
nonroot block, including empty blocks and the retained slot.

The single restrictions retain their inherited labels throughout this
argument; no normalization swap is inserted.  No support, alignment,
cardinality, structural-closure or molecule-isomorphism premise is supplied.
This proves the decoder's component-block field, not the remaining retained
and normalized-single molecule isomorphisms or an equation-(5.61) sum identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Classical

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}

private theorem actualComponentNonrootLabel_mem_iff
    (M : Definition57ExactFAtRoot parameters ell Q) (previous : Finset ℕ)
    (part : Option (Definition514SingleRoot M previous)) (label : ℕ) :
    label ∈ definition514ActualComponentNonrootLabelSet M previous part ↔
      ∃ line : M.1.data.incidence.Line,
        line ∈ definition514ComponentLineSupport M previous part ∧
        ¬M.1.data.layers.IsRootLine line ∧ M.1.labels line = label := by
  have rootIff (line : (definition514ComponentPart M previous part
      ).data.incidence.Line) :
      M.1.data.layers.IsRootLine
          (definition514ComponentLineEmbedding M previous part line) ↔
        (definition514ComponentPart M previous part).data.layers.IsRootLine line := by
    cases part with
    | none =>
        exact definition514LineEquivResidualAndSingleComponents_symm_isRootLine
          M previous (Sum.inl line)
    | some root =>
        exact definition514LineEquivResidualAndSingleComponents_symm_isRootLine
          M previous (Sum.inr ⟨root, line⟩)
  change label ∈ (definition514ComponentPart M previous part
      ).labels.nonrootLabelSet (definition514ComponentPart M previous part).data.layers ↔ _
  rw [(definition514ComponentPart M previous part).labels.mem_nonrootLabelSet]
  constructor
  · rintro ⟨localLine, nonroot, labelEq⟩
    refine ⟨definition514ComponentLineEmbedding M previous part localLine,
      ⟨localLine, rfl⟩, ?_, ?_⟩
    · exact fun isRoot => nonroot ((rootIff localLine).mp isRoot)
    · exact (definition514ComponentLineEmbedding_label
        M previous part localLine).trans labelEq
  · rintro ⟨line, ⟨localLine, image⟩, nonroot, labelEq⟩
    refine ⟨localLine, ?_, ?_⟩
    · intro isRoot
      exact nonroot (image ▸ (rootIff localLine).mpr isRoot)
    · exact (definition514ComponentLineEmbedding_label
        M previous part localLine).symm.trans
        ((congrArg M.1.labels image).trans labelEq)

variable {rhs : Definition514Equation561IndependentRHS parameters ell Q}

/-- Every canonical component of the proved exact assembly has exactly its
independently allocated nonroot-label block, indexed by the actual
discarded-root equivalence.  No component-support premise is supplied. -/
theorem definition514Equation561Assembled_componentBlock_eq
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (part : Option (Definition514SingleRoot
      (definition514Equation561AssembledExactFAtRoot realization
        (definition514Equation561FiniteAssembly_structuralClosure realization))
      (definition514Equation561AssembledPreviousLabels realization))) :
    definition514ActualComponentNonrootLabelSet
        (definition514Equation561AssembledExactFAtRoot realization
          (definition514Equation561FiniteAssembly_structuralClosure realization))
        (definition514Equation561AssembledPreviousLabels realization) part =
      realization.componentBlocks
        ((Equiv.optionCongr
          (definition514Equation561AssembledDiscardedRootEquiv realization)) part) := by
  let M := definition514Equation561AssembledExactFAtRoot realization
    (definition514Equation561FiniteAssembly_structuralClosure realization)
  let previous := definition514Equation561AssembledPreviousLabels realization
  let allocated := (Equiv.optionCongr
    (definition514Equation561AssembledDiscardedRootEquiv realization)) part
  have supportIff (line : M.1.data.incidence.Line) :
      line ∈ definition514ComponentLineSupport M previous part ↔
        ∃ original : (definition514Equation561AllocatedComponent
            realization allocated).data.incidence.Line,
          definition514Equation561AssembledComponentLineEmbedding
            realization allocated original = line := by
    rw [definition514ComponentLine_mem_support_iff_retained,
      M.1.data.mem_linesInMoleculeComponents_iff]
    cases part with
    | none =>
        change definition57ExactComponentOfLine
            (definition514Equation561AssembledMolecule realization) line ∈
              definition514CanonicalResidualComponents
                (definition514Equation561AssembledMolecule realization) previous ↔
          ∃ original : (definition514Equation561AllocatedRetainedMolecule
              realization).data.incidence.Line,
            definition514Equation561AssembledComponentLineEmbedding
              realization none original = line
        constructor
        · intro selected
          obtain ⟨sourcePart, original, image⟩ :=
            definition514Equation561AssembledComponentLineEmbedding_jointly_surjective
              realization line
          have ownerEq := congrArg
            (definition57ExactComponentOfLine
              (definition514Equation561AssembledMolecule realization)) image
          have partEq :=
            (definition514Equation561AssembledComponentLineEmbedding_mem_canonicalResidual_iff
              realization sourcePart original).mp (ownerEq.symm ▸ selected)
          subst sourcePart
          exact ⟨original, image⟩
        · rintro ⟨original, rfl⟩
          exact
            (definition514Equation561AssembledComponentLineEmbedding_mem_canonicalResidual_iff
              realization none original).mpr rfl
    | some root =>
        change definition57ExactComponentOfLine
            (definition514Equation561AssembledMolecule realization) line ∈
              {definition57ExactComponentOfLine
                (definition514Equation561AssembledMolecule realization) root.1} ↔ _
        exact (Finset.mem_singleton :
          definition57ExactComponentOfLine M.1 line ∈
              {definition57ExactComponentOfLine M.1 root.1} ↔
            definition57ExactComponentOfLine M.1 line =
              definition57ExactComponentOfLine M.1 root.1).trans
          (definition514Equation561AssembledSingleRoot_componentOwner_eq_iff
            realization root line)
  change definition514ActualComponentNonrootLabelSet M previous part =
    realization.componentBlocks allocated
  rw [← definition514Equation561AllocatedComponent_nonrootLabelSet realization allocated]
  apply Finset.ext
  intro label
  rw [actualComponentNonrootLabel_mem_iff M previous part label]
  constructor
  · rintro ⟨line, supported, nonroot, labelEq⟩
    obtain ⟨original, image⟩ := (supportIff line).mp supported
    apply ((definition514Equation561AllocatedComponent realization allocated
      ).labels.mem_nonrootLabelSet _ label).mpr
    refine ⟨original, ?_, ?_⟩
    · intro isRoot
      exact nonroot (image ▸
        (definition514Equation561AssembledComponentLineEmbedding_isRootLine_iff
          realization allocated original).mpr isRoot)
    · exact (definition514Equation561AssembledComponentLineEmbedding_label
        realization allocated original).symm.trans
        ((congrArg M.1.labels image).trans labelEq)
  · intro member
    obtain ⟨original, nonroot, labelEq⟩ :=
      ((definition514Equation561AllocatedComponent realization allocated
        ).labels.mem_nonrootLabelSet _ label).mp member
    refine ⟨definition514Equation561AssembledComponentLineEmbedding
      realization allocated original, (supportIff _).mpr ⟨original, rfl⟩, ?_, ?_⟩
    · exact fun isRoot => nonroot
        ((definition514Equation561AssembledComponentLineEmbedding_isRootLine_iff
          realization allocated original).mp isRoot)
    · exact (definition514Equation561AssembledComponentLineEmbedding_label
        realization allocated original).trans labelEq

end

end Boltzmann.HardSphere
