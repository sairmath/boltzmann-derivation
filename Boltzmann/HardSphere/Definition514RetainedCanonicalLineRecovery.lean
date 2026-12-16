module

public import Boltzmann.HardSphere.Definition514AssembledResidualSelection
public import Boltzmann.HardSphere.Definition514ComponentRestrictionTransport

/-!
# Actual retained-line recovery through canonical restriction names

For Proposition 5.16, printed pp. 52--53, equations (5.58)--(5.64),
the canonical residual of the actual independent-RHS assembly must recover
the retained summand, including empty and atom-free line carriers.  The
proved every-line selector and genuine joint embedding coverage construct
the entire retained-line equivalence.  Its decoded source identity, literal
physical label and previous-label membership are exact.

This is a line-carrier recovery, not a complete molecule isomorphism.
Atoms, edges, ports, initial links and their primitive data still require
their own genuine transport; no such transport is inferred from labels.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction
open Classical

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
variable {rhs : Definition514Equation561IndependentRHS parameters ell Q}

private def retainedLineEquivSelectedSource
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    (definition514Equation561AllocatedRetainedMolecule realization
      ).data.incidence.Line ≃
      ComponentRestrictionLine
        (definition514Equation561AssembledMolecule realization).data
        (definition514Equation561AssembledMolecule realization
          ).wellFormed.lineEndWellFormed
        (definition514CanonicalResidualComponents
          (definition514Equation561AssembledMolecule realization)
          (definition514Equation561AssembledPreviousLabels realization)) := by
  let assembled := definition514Equation561AssembledMolecule realization
  let selected := definition514CanonicalResidualComponents assembled
    (definition514Equation561AssembledPreviousLabels realization)
  let embedding := definition514Equation561AssembledComponentLineEmbedding
    realization none
  let toSelected (line : (definition514Equation561AllocatedRetainedMolecule
      realization).data.incidence.Line) :
      ComponentRestrictionLine assembled.data
        assembled.wellFormed.lineEndWellFormed selected :=
    ⟨embedding line,
      (assembled.data.mem_linesInMoleculeComponents_iff
        assembled.wellFormed.lineEndWellFormed selected _).mpr
        ((definition514Equation561AssembledComponentLineEmbedding_mem_canonicalResidual_iff
          realization none line).mpr rfl)⟩
  refine Equiv.ofBijective toSelected ⟨?_, ?_⟩
  · intro first second equal
    exact embedding.injective (congrArg Subtype.val equal)
  · intro target
    have selectedOwner := (assembled.data.mem_linesInMoleculeComponents_iff
      assembled.wellFormed.lineEndWellFormed selected target.1).mp target.2
    obtain ⟨part, original, image⟩ :=
      definition514Equation561AssembledComponentLineEmbedding_jointly_surjective
        realization target.1
    have sourceSelected :
        definition57ExactComponentOfLine assembled
          (definition514Equation561AssembledComponentLineEmbedding
            realization part original) ∈ selected :=
      (congrArg (definition57ExactComponentOfLine assembled) image).symm ▸ selectedOwner
    have partEq :=
      (definition514Equation561AssembledComponentLineEmbedding_mem_canonicalResidual_iff
        realization part original).mp sourceSelected
    subst part
    exact ⟨original, Subtype.ext image⟩

/-- Every original retained line has exactly its canonical residual name,
using its actual assembled embedding rather than a cardinality bijection. -/
def definition514Equation561RetainedCanonicalLineEquiv
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    (definition514Equation561AllocatedRetainedMolecule realization
      ).data.incidence.Line ≃
      (canonicalComponentRestrictionLabeledMolecule
        (definition514Equation561AssembledMolecule realization)
        (definition514CanonicalResidualComponents
          (definition514Equation561AssembledMolecule realization)
          (definition514Equation561AssembledPreviousLabels realization))
        ).data.incidence.Line :=
  (retainedLineEquivSelectedSource realization).trans
    (componentRestrictionLineNaming
      (definition514Equation561AssembledMolecule realization).data
      (definition514Equation561AssembledMolecule realization).wellFormed
      (definition514CanonicalResidualComponents
        (definition514Equation561AssembledMolecule realization)
        (definition514Equation561AssembledPreviousLabels realization)))

/-- Decoding the canonical name returns the actual assembled retained line. -/
theorem definition514Equation561RetainedCanonicalLineEquiv_source
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (line : (definition514Equation561AllocatedRetainedMolecule realization
      ).data.incidence.Line) :
    ((componentRestrictionLineNaming
      (definition514Equation561AssembledMolecule realization).data
      (definition514Equation561AssembledMolecule realization).wellFormed
      (definition514CanonicalResidualComponents
        (definition514Equation561AssembledMolecule realization)
        (definition514Equation561AssembledPreviousLabels realization))).symm
      (definition514Equation561RetainedCanonicalLineEquiv realization line)).1 =
      definition514Equation561AssembledComponentLineEmbedding
        realization none line := by
  exact (congrArg Subtype.val
    ((componentRestrictionLineNaming
      (definition514Equation561AssembledMolecule realization).data
      (definition514Equation561AssembledMolecule realization).wellFormed
      (definition514CanonicalResidualComponents
        (definition514Equation561AssembledMolecule realization)
        (definition514Equation561AssembledPreviousLabels realization))).symm_apply_apply
      (retainedLineEquivSelectedSource realization line))).trans (by rfl)

/-- Canonical retained-line recovery preserves the literal allocated label. -/
theorem definition514Equation561RetainedCanonicalLineEquiv_label
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (line : (definition514Equation561AllocatedRetainedMolecule realization
      ).data.incidence.Line) :
    (canonicalComponentRestrictionLabeledMolecule
      (definition514Equation561AssembledMolecule realization)
      (definition514CanonicalResidualComponents
        (definition514Equation561AssembledMolecule realization)
        (definition514Equation561AssembledPreviousLabels realization))).labels
      (definition514Equation561RetainedCanonicalLineEquiv realization line) =
      (definition514Equation561AllocatedRetainedMolecule realization).labels line := by
  change (definition514Equation561AssembledMolecule realization).labels
      ((componentRestrictionLineNaming _ _ _).symm
        (definition514Equation561RetainedCanonicalLineEquiv realization line)).1 = _
  rw [definition514Equation561RetainedCanonicalLineEquiv_source]
  exact definition514Equation561AssembledComponentLineEmbedding_label
    realization none line

/-- The recovered canonical line has the original retained previous marking,
read on the original independently chosen representative. -/
theorem definition514Equation561RetainedCanonicalLineEquiv_previous_iff
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (line : (definition514Equation561AllocatedRetainedMolecule realization
      ).data.incidence.Line) :
    (canonicalComponentRestrictionLabeledMolecule
      (definition514Equation561AssembledMolecule realization)
      (definition514CanonicalResidualComponents
        (definition514Equation561AssembledMolecule realization)
        (definition514Equation561AssembledPreviousLabels realization))).labels
      (definition514Equation561RetainedCanonicalLineEquiv realization line) ∈
        definition514Equation561AssembledPreviousLabels realization ↔
      realization.retainedRepresentative.marked.molecule.1.labels line ∈
        realization.retainedPreviousLabels := by
  rw [definition514Equation561RetainedCanonicalLineEquiv_label]
  exact definition514Equation561AllocatedPreviousLabels_mem_iff realization line

end

end Boltzmann.HardSphere
