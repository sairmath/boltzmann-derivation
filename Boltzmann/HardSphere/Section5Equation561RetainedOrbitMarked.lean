module

public import Boltzmann.HardSphere.Section5Equation561RetainedOrbitOrder
public import Boltzmann.HardSphere.Definition514MarkedDataIsoWeight

/-!
# The original (5.15) instance on the actual retained orbit

The exact marking transports through the already constructed retained
isomorphism. Its particular operator covariance follows from the PRINTED
fixed-root, order-preserving equation (5.15), not the stronger arbitrary-data
interface. The component permutation is retained. Equation (5.15) itself
remains an explicit physical input until constructed for the actual Penrose
operator; neither this file nor its naming claims that construction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Definition514MarkedExactFAtRootIso

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
variable {rhs : Definition514Equation561IndependentRHS parameters ell Q}

/-- The checked complete retained orbit isomorphism transports the actual
marked lines; the external root finsets need not be definitionally equal. -/
def section5Equation561RetainedOrbitMarkedDataIso
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (permutation : NonrootLinePermutation
      (definition514Equation561ActualPermutationRobustReconstruction realization).ambient.molecule.1) :
    let reconstructed := definition514Equation561ActualPermutationRobustReconstruction realization
    Definition514MarkedDataIso
      (definition514MarkedRelabelByNonrootPermutation realization.retainedRepresentative.marked
        ((definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
          reconstructed permutation).2 none))
      (canonicalRetainedAnyRootMarkedExactF
        (definition514MarkedRelabelByNonrootPermutation reconstructed.ambient permutation)).marked := by
  let reconstructed := definition514Equation561ActualPermutationRobustReconstruction realization
  let componentPermutation :=
    (definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
      reconstructed permutation).2 none
  let ambientIso := definition514MarkedRelabelByNonrootPermutationIso reconstructed.ambient permutation
  refine {
    dataIso := (section5Equation561RetainedOrbitIso realization permutation).dataIso
    previous_mem_map := ?_ }
  intro line
  have original := reconstructed.retainedIso.symm.previous_mem_map line
  have moved := (canonicalRetainedAnyRootMarkedExactFIso ambientIso).previous_mem_map
    (reconstructed.retainedIso.symm.moleculeIso.dataIso.incidenceIso.lineEquiv line)
  exact moved.trans (original.trans
    (definition514MarkedRelabelByNonrootPermutation_previous_mem_iff
      realization.retainedRepresentative.marked componentPermutation line).symm)

set_option maxHeartbeats 1000000 in
/-- The particular data-isomorphism covariance consumed by the retained
weight transport is DERIVED from the original printed (5.15). It is not an
assumption of arbitrary-data or arbitrary-permutation covariance. -/
theorem section5Equation561RetainedOrbitEquation515OfPrinted
    (choice : Definition514Equation561IndependentClassChoice parameters ell Q)
    (realization : Definition514Equation561IndependentRHSRealization
      (definition514Equation561IndependentRHSOfClassChoice choice))
    {d : ℕ} (penrose : Definition57CarrierExactPenroseFamily d ell)
    (equation515 : Definition57Equation515CarrierExact d ell penrose) :
    let ordered := definition514Equation561OrderPreservingIndependentRHSRealization realization
    let reconstructed := definition514Equation561ActualPermutationRobustReconstruction ordered
    ∀ permutation : NonrootLinePermutation reconstructed.ambient.molecule.1,
      Definition57Equation515DataAtPair penrose
        (source := definition514MarkedOneLayerMolecule
          (definition514MarkedRelabelByNonrootPermutation ordered.retainedRepresentative.marked
            ((definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
              reconstructed permutation).2 none)))
        (target := definition514MarkedOneLayerMolecule
          (canonicalRetainedAnyRootMarkedExactF
            (definition514MarkedRelabelByNonrootPermutation reconstructed.ambient permutation)).marked)
        (section5Equation561RetainedOrbitMarkedDataIso ordered permutation).dataIso := by
  let ordered := definition514Equation561OrderPreservingIndependentRHSRealization realization
  let reconstructed := definition514Equation561ActualPermutationRobustReconstruction ordered
  dsimp only
  intro permutation
  let source := definition514MarkedOneLayerMolecule
    (definition514MarkedRelabelByNonrootPermutation ordered.retainedRepresentative.marked
      ((definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
        reconstructed permutation).2 none))
  let target := definition514MarkedOneLayerMolecule
    (canonicalRetainedAnyRootMarkedExactF
      (definition514MarkedRelabelByNonrootPermutation reconstructed.ambient permutation)).marked
  let relabeling : Definition57OrderPreservingNonrootRelabeling source.molecule target.molecule :=
    section5Equation561RetainedOrbitOrderPreservingRelabeling choice realization permutation
  have exactInstance := equation515 source target relabeling
  exact exactInstance

end

end Boltzmann.HardSphere
