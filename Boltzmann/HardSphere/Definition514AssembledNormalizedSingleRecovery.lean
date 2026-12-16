module

public import Boltzmann.HardSphere.Definition514FiniteAssemblyComponentPhysicalRecovery
public import Boltzmann.HardSphere.Definition514AssembledSingleComponentFiber
public import Boltzmann.HardSphere.Definition514SingleComponentExactT

/-!
# Actual normalized single-component recovery in the finite assembly

Proposition 5.16, (5.58)--(5.64), printed pp. 52--53 of the locked paper,
decomposes the molecule into its retained part and the components indexed
by single roots.  Here the actual finite-fold physical recovery is applied
to the allocated component indexed by the proved discarded-root decoder.
Its complete-component selection is the literal singleton owner of that
assembled root, using the exact line fiber and a genuine root preimage.

The subsequent normalization changes labels, not molecule data.  Reversing
the full data isomorphism gives the existing Definition-3.3 isomorphism to
the independently selected normalized representative: each root has label
`1` on both sides.  Preservation of allocated nonroot labels is neither
assumed nor claimed after normalization.  No structural-closure, component
fiber, recovery-isomorphism or component-order compatibility premise is
added.  This supplies the actual single decoder field, not the entire
reconstruction or equation (5.61).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open ComponentRestrictionConstruction
open Classical

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
variable {rhs : Definition514Equation561IndependentRHS parameters ell Q}

/-- The actual allocated single representative physically recovers the
canonical component of its decoded assembled root, before normalization. -/
def definition514Equation561AssembledSingleComponentPhysicalIso
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (root : Definition514SingleRoot
      (definition514Equation561AssembledExactFAtRoot realization
        (definition514Equation561FiniteAssembly_structuralClosure realization))
      (definition514Equation561AssembledPreviousLabels realization)) :
    PhysicalLabeledMoleculeIso
      (definition514Equation561AllocatedSingleMolecule realization
        (definition514Equation561AssembledDiscardedRootEquiv realization root))
      (definition514SingleComponent
        (definition514Equation561AssembledExactFAtRoot realization
          (definition514Equation561FiniteAssembly_structuralClosure realization))
        (definition514Equation561AssembledPreviousLabels realization) root) := by
  let assembled := definition514Equation561AssembledMolecule realization
  let part := definition514Equation561AssembledDiscardedRootEquiv realization root
  let allocated := definition514Equation561AllocatedSingleMolecule realization part
  have selection : allocated.data.incidence.lineFinset.image
        (fun line => definition57ExactComponentOfLine assembled
          (definition514Equation561AssembledComponentLineEmbedding
            realization (some part) line)) =
      {definition57ExactComponentOfLine assembled root.1} := by
    ext component
    constructor
    · rintro member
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
  have recovery := definition514Equation561AssembledComponentPhysicalIso
    realization (some part)
  change PhysicalLabeledMoleculeIso allocated
    (canonicalComponentRestrictionLabeledMolecule assembled
      (allocated.data.incidence.lineFinset.image
        (fun line => definition57ExactComponentOfLine assembled
          (definition514Equation561AssembledComponentLineEmbedding
            realization (some part) line)))) at recovery
  rw [selection] at recovery
  exact recovery

/-- The actual normalized canonical single component is isomorphic, in
the original root-label sense, to its independently chosen representative. -/
def definition514Equation561AssembledNormalizedSingleComponentIso
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (root : Definition514SingleRoot
      (definition514Equation561AssembledExactFAtRoot realization
        (definition514Equation561FiniteAssembly_structuralClosure realization))
      (definition514Equation561AssembledPreviousLabels realization)) :
    LabeledMoleculeIso
      (definition514NormalizedSingleComponent
        (definition514Equation561AssembledExactFAtRoot realization
          (definition514Equation561FiniteAssembly_structuralClosure realization))
        (definition514Equation561AssembledPreviousLabels realization) root)
      (realization.singleRepresentatives
        (definition514Equation561AssembledDiscardedRootEquiv realization root)).1 := by
  let exactM := definition514Equation561AssembledExactFAtRoot realization
    (definition514Equation561FiniteAssembly_structuralClosure realization)
  let previous := definition514Equation561AssembledPreviousLabels realization
  let part := definition514Equation561AssembledDiscardedRootEquiv realization root
  let normalized := definition514NormalizedSingleComponent exactM previous root
  let recovery := definition514Equation561AssembledSingleComponentPhysicalIso realization root
  let dataIso : MoleculeDataIso normalized.data
      (realization.singleRepresentatives part).1.data := recovery.dataIso.symm
  refine { dataIso := dataIso, rootLabel_map := ?_ }
  intro line isRoot
  have targetRoot : (realization.singleRepresentatives part).1.data.layers.IsRootLine
      (dataIso.incidenceIso.lineEquiv line) := (dataIso.isRootLine_iff line).mpr isRoot
  have targetOne := definition514Equation561SingleRepresentative_rootLabel_eq_one
    realization part (dataIso.incidenceIso.lineEquiv line) targetRoot
  have member : normalized.labels line ∈
      normalized.labels.rootLabelSet normalized.data.layers :=
    (normalized.labels.mem_rootLabelSet normalized.data.layers
      (normalized.labels line)).mpr ⟨line, isRoot, rfl⟩
  have roots : normalized.labels.rootLabelSet normalized.data.layers = {1} :=
    definition514NormalizedSingleComponent_rootLabelSet exactM previous root
  rw [roots] at member
  exact targetOne.trans (Finset.mem_singleton.mp member).symm

end

end Boltzmann.HardSphere
