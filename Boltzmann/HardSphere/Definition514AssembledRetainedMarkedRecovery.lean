module

public import Boltzmann.HardSphere.Definition514FiniteAssemblyComponentPhysicalRecovery
public import Boltzmann.HardSphere.Definition514AssembledResidualSelection
public import Boltzmann.HardSphere.Definition514FiniteAssemblyStructuralClosure

/-!
# Actual retained marked recovery in the independent finite assembly

Proposition 5.16, printed pp. 52--53, equations (5.58)--(5.64), retains
the independently chosen non-single representative together with its
previous marking. The actual finite-fold physical recovery and the proved
residual component selection identify that complete molecule, not just
its line labels. Allocation changes only nonroot labels; its original
root labels and exact linewise marking are transported back explicitly.

No structural closure, component recovery, marking alignment or target
isomorphism is supplied as an additional hypothesis. This fills the
retained-isomorphism field of the actual permutation-robust decoder, not
the remaining physical Penrose factorization or equation-(5.61) sum.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction
open Definition514MarkedExactFAtRootIso

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
variable {rhs : Definition514Equation561IndependentRHS parameters ell Q}

/-- The actual canonical residual physically recovers the entire allocated
retained summand, with all five carriers and every physical label. -/
def definition514Equation561AssembledRetainedPhysicalIso
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    PhysicalLabeledMoleculeIso
      (definition514Equation561AllocatedRetainedMolecule realization)
      (canonicalComponentRestrictionLabeledMolecule
        (definition514Equation561AssembledMolecule realization)
        (definition514CanonicalResidualComponents
          (definition514Equation561AssembledMolecule realization)
          (definition514Equation561AssembledPreviousLabels realization))) := by
  have full := definition514Equation561AssembledComponentPhysicalIso realization none
  have selectedEq :=
    (definition514Equation561Assembled_canonicalResidual_eq_retainedComponentImage
      realization).symm
  exact (congrArg (fun components => PhysicalLabeledMoleculeIso
    (definition514Equation561AllocatedRetainedMolecule realization)
    (canonicalComponentRestrictionLabeledMolecule
      (definition514Equation561AssembledMolecule realization) components))
    selectedEq).mp full

private def allocatedRetainedOriginalIso
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    LabeledMoleculeIso
      (definition514Equation561AllocatedRetainedMolecule realization)
      realization.retainedRepresentative.marked.molecule.1 where
  dataIso := MoleculeDataIso.refl
    realization.retainedRepresentative.marked.molecule.1.data
  rootLabel_map line root := by
    change realization.retainedRepresentative.marked.molecule.1.labels line =
      definition514Equation561RetainedAllocatedLabel realization line
    exact (definition514Equation561RetainedAllocatedLabel_root
      realization line root).symm

/-- The actual canonical retained marked object recovers the original
independently chosen representative with its original linewise marking.
Only nonroot-label preservation is forgotten in this final relabeling. -/
def definition514Equation561AssembledRetainedMarkedIso
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    Definition514AnyRootMarkedExactFIso
      (canonicalRetainedAnyRootMarkedExactF
        (definition514Equation561AssembledMarkedExactFAtRoot realization
          (definition514Equation561FiniteAssembly_structuralClosure realization)))
      realization.retainedRepresentative where
  moleculeIso :=
    ((definition514Equation561AssembledRetainedPhysicalIso realization).symm.toLabeledMoleculeIso
      ).trans (allocatedRetainedOriginalIso realization)
  previous_mem_map line := by
    let physical := definition514Equation561AssembledRetainedPhysicalIso realization
    let original := physical.dataIso.incidenceIso.lineEquiv.symm line
    change realization.retainedRepresentative.marked.molecule.1.labels original ∈
        realization.retainedPreviousLabels ↔
      (canonicalComponentRestrictionLabeledMolecule
        (definition514Equation561AssembledMolecule realization)
        (definition514CanonicalResidualComponents
          (definition514Equation561AssembledMolecule realization)
          (definition514Equation561AssembledPreviousLabels realization))).labels line ∈
        definition514Equation561AssembledPreviousLabels realization
    constructor
    · intro marked
      have allocated := (definition514Equation561AllocatedPreviousLabels_mem_iff
        realization original).mpr marked
      exact (physical.symm.label_map line) ▸ allocated
    · intro marked
      apply (definition514Equation561AllocatedPreviousLabels_mem_iff
        realization original).mp
      exact (physical.symm.label_map line).symm ▸ marked

end

end Boltzmann.HardSphere
