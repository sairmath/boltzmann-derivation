module

public import Boltzmann.HardSphere.Section5Equation561CompleteFiberOrder
public import Boltzmann.HardSphere.Definition514MarkedComponentDecoderNaturality
public import Boltzmann.HardSphere.Definition514AssembledRetainedMarkedRecovery

/-!
# The genuine order-preserving retained orbit isomorphism for (5.61)

This uses the actual finite assembly's full retained physical isomorphism,
the actual ambient relabeling and canonical component-restriction transport.
The source retains its encoded component permutation. The complete-line
order theorem upgrades this particular isomorphism to the printed (5.15)
relabeling class; it does not assert arbitrary-data covariance.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Definition514MarkedExactFAtRootIso

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
variable {rhs : Definition514Equation561IndependentRHS parameters ell Q}

/-- The existing retained physical isomorphism has exactly the original
finite assembly's recorded line embedding after decoding canonical names. -/
theorem section5Equation561RetainedPhysicalIso_ambientLine
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (line : realization.retainedRepresentative.marked.molecule.1.data.incidence.Line) :
    restrictionAmbientLine (definition514Equation561AssembledMolecule realization)
      (definition514CanonicalResidualComponents
        (definition514Equation561AssembledMolecule realization)
        (definition514Equation561AssembledPreviousLabels realization))
      ((definition514Equation561AssembledRetainedPhysicalIso realization
        ).dataIso.incidenceIso.lineEquiv line) =
      definition514Equation561AssembledComponentLineEmbedding realization none line := by
  apply (definition514Equation561AssembledMolecule realization).labels.injective
  exact ((definition514Equation561AssembledRetainedPhysicalIso realization).label_map line).trans
    (definition514Equation561AssembledComponentLineEmbedding_label realization none line).symm

/-- The actual relabeled retained source isomorphism, using all original
molecule carriers. Order is established separately below. -/
def section5Equation561RetainedOrbitIso
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (permutation : NonrootLinePermutation
      (definition514Equation561ActualPermutationRobustReconstruction realization).ambient.molecule.1) :
    let reconstructed := definition514Equation561ActualPermutationRobustReconstruction realization
    LabeledMoleculeIso
      (definition514MarkedRelabelByNonrootPermutation realization.retainedRepresentative.marked
        ((definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
          reconstructed permutation).2 none)).molecule.1
      (canonicalRetainedAnyRootMarkedExactF
        (definition514MarkedRelabelByNonrootPermutation reconstructed.ambient permutation)).marked.molecule.1 := by
  let reconstructed := definition514Equation561ActualPermutationRobustReconstruction realization
  let componentPermutation :=
    (definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
      reconstructed permutation).2 none
  let source := definition514MarkedRelabelByNonrootPermutation
    realization.retainedRepresentative.marked componentPermutation
  let toAllocated : LabeledMoleculeIso source.molecule.1
      (definition514Equation561AllocatedRetainedMolecule realization) := {
    dataIso := MoleculeDataIso.refl realization.retainedRepresentative.marked.molecule.1.data
    rootLabel_map := fun line root => by
      change definition514Equation561RetainedAllocatedLabel realization line =
        realization.retainedRepresentative.marked.molecule.1.labels (componentPermutation.val line)
      exact (definition514Equation561RetainedAllocatedLabel_root realization line root).trans
        (congrArg realization.retainedRepresentative.marked.molecule.1.labels
          (componentPermutation.2 line root)).symm }
  exact (toAllocated.trans
    (definition514Equation561AssembledRetainedPhysicalIso realization).toLabeledMoleculeIso).trans
    (definition514MarkedRelabelByNonrootPermutationIso reconstructed.ambient
      permutation).canonicalResidualRestrictionIso

/-- Exact label reader of the genuine retained orbit isomorphism: the target
is the actual canonical restriction of the relabeled assembled molecule. -/
theorem section5Equation561RetainedOrbitIso_label
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (permutation : NonrootLinePermutation
      (definition514Equation561ActualPermutationRobustReconstruction realization).ambient.molecule.1)
    (line : realization.retainedRepresentative.marked.molecule.1.data.incidence.Line) :
    let reconstructed := definition514Equation561ActualPermutationRobustReconstruction realization
    (canonicalRetainedAnyRootMarkedExactF
      (definition514MarkedRelabelByNonrootPermutation reconstructed.ambient permutation)).marked.molecule.1.labels
      ((section5Equation561RetainedOrbitIso realization permutation).dataIso.incidenceIso.lineEquiv line) =
    (definition514MarkedRelabelByNonrootPermutation reconstructed.ambient permutation).molecule.1.labels
      (definition514Equation561AssembledComponentLineEmbedding realization none line) := by
  let reconstructed := definition514Equation561ActualPermutationRobustReconstruction realization
  let target := definition514MarkedRelabelByNonrootPermutation reconstructed.ambient permutation
  let ambientIso := definition514MarkedRelabelByNonrootPermutationIso reconstructed.ambient permutation
  let physical := definition514Equation561AssembledRetainedPhysicalIso realization
  have natural := ambientIso.canonicalRestrictionIsoOfMapEq_ambientLine
    (definition514CanonicalResidualComponents reconstructed.ambient.molecule.1
      reconstructed.ambient.previousLabels)
    (definition514CanonicalResidualComponents target.molecule.1 target.previousLabels)
    ambientIso.canonicalResidualComponents_map
    (physical.dataIso.incidenceIso.lineEquiv line)
  have reader :
      restrictionAmbientLine target.molecule.1
        (definition514CanonicalResidualComponents target.molecule.1 target.previousLabels)
        ((section5Equation561RetainedOrbitIso realization permutation).dataIso.incidenceIso.lineEquiv line) =
      definition514Equation561AssembledComponentLineEmbedding realization none line := by
    exact natural.trans (section5Equation561RetainedPhysicalIso_ambientLine realization line)
  exact congrArg target.molecule.1.labels reader

/-- The actual retained orbit isomorphism satisfies the original printed
(5.15) hypothesis, with its encoded component permutation left intact. -/
def section5Equation561RetainedOrbitOrderPreservingRelabeling
    (choice : Definition514Equation561IndependentClassChoice parameters ell Q)
    (realization : Definition514Equation561IndependentRHSRealization
      (definition514Equation561IndependentRHSOfClassChoice choice)) :
    let ordered := definition514Equation561OrderPreservingIndependentRHSRealization realization
    let reconstructed := definition514Equation561ActualPermutationRobustReconstruction ordered
    ∀ (permutation : NonrootLinePermutation reconstructed.ambient.molecule.1),
      Definition57OrderPreservingNonrootRelabeling
        (definition514MarkedRelabelByNonrootPermutation ordered.retainedRepresentative.marked
          ((definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
            reconstructed permutation).2 none)).molecule.1
        (canonicalRetainedAnyRootMarkedExactF
          (definition514MarkedRelabelByNonrootPermutation reconstructed.ambient permutation)).marked.molecule.1 := by
  let ordered := definition514Equation561OrderPreservingIndependentRHSRealization realization
  dsimp only
  intro permutation
  let iso := section5Equation561RetainedOrbitIso ordered permutation
  refine {
    dataIso := iso.dataIso
    rootLabel_map := iso.rootLabel_map
    order_within_component := ?_ }
  intro first second _ orderedLabels
  rw [section5Equation561RetainedOrbitIso_label, section5Equation561RetainedOrbitIso_label]
  exact (section5Equation561ActualRetainedRelabeledEmbedding_lt_iff
    choice realization permutation second first).mpr orderedLabels

end

end Boltzmann.HardSphere
