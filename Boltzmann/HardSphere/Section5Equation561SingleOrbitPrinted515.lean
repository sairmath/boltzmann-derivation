module

public import Boltzmann.HardSphere.Section5Equation561SingleRootNormalization
public import Boltzmann.HardSphere.Definition514MarkedDataIsoWeight

/-!
# The printed fixed-root (5.15) instance for the actual single orbit

This file keeps the encoded component permutation, normalizes only the
actual discarded root, and proves the ORIGINAL fixed-root within-component
order certificate. The physical root is required to be positive; the prior
module derives that fact from actual creation targets. Operator covariance
then follows only at this particular pair from the printed (5.15) input.
It is not inferred for arbitrary data isomorphisms.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Definition514MarkedExactFAtRootIso

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}

private theorem singletonRootLabel
    (molecule : LabeledMolecule)
    (roots : molecule.labels.rootLabelSet molecule.data.layers = {1})
    (line : molecule.data.incidence.Line)
    (isRoot : molecule.data.layers.IsRootLine line) :
    molecule.labels line = 1 := by
  have member := (molecule.labels.mem_rootLabelSet molecule.data.layers
    (molecule.labels line)).mpr ⟨line, isRoot, rfl⟩
  rw [roots] at member
  exact Finset.mem_singleton.mp member

set_option maxHeartbeats 5000000 in
/-- The encoded single orbit and the actual normalized single restriction
satisfy the precise fixed-root order hypothesis printed in (5.15). -/
def section5Equation561NormalizedSingleOrbitOrderPreservingRelabeling
    (choice : Definition514Equation561IndependentClassChoice parameters ell Q)
    (realization : Definition514Equation561IndependentRHSRealization
      (definition514Equation561IndependentRHSOfClassChoice choice)) :
    let ordered := definition514Equation561OrderPreservingIndependentRHSRealization realization
    let reconstructed := definition514Equation561ActualPermutationRobustReconstruction ordered
    ∀ (permutation : NonrootLinePermutation reconstructed.ambient.molecule.1)
      (root : Definition514SingleRoot reconstructed.ambient.molecule
        reconstructed.ambient.previousLabels),
      1 ≤ (reconstructed.discardedRootEquiv root).1 →
      Definition57OrderPreservingNonrootRelabeling
        (definition514MarkedRelabelByNonrootPermutation
          (definition514Equation561RealizedMarkedComponent ordered
            (some (reconstructed.discardedRootEquiv root)))
          ((definition514Equation561ConstructedAmbientAllocatedPermutationEquiv reconstructed
            permutation).2 (some (reconstructed.discardedRootEquiv root)))).molecule.1
        (definition514CanonicalSingleEmptyMarkedComponent
          (definition514MarkedRelabelByNonrootPermutation reconstructed.ambient permutation)
          ((definition514MarkedRelabelByNonrootPermutationIso reconstructed.ambient
            permutation).singleRootEquiv root)).molecule.1 := by
  let ordered := definition514Equation561OrderPreservingIndependentRHSRealization realization
  let reconstructed := definition514Equation561ActualPermutationRobustReconstruction ordered
  dsimp only
  intro permutation root positive
  let source := definition514MarkedRelabelByNonrootPermutation
    (definition514Equation561RealizedMarkedComponent ordered
      (some (reconstructed.discardedRootEquiv root)))
    ((definition514Equation561ConstructedAmbientAllocatedPermutationEquiv reconstructed
      permutation).2 (some (reconstructed.discardedRootEquiv root)))
  let target := definition514CanonicalSingleEmptyMarkedComponent
    (definition514MarkedRelabelByNonrootPermutation reconstructed.ambient permutation)
    ((definition514MarkedRelabelByNonrootPermutationIso reconstructed.ambient
      permutation).singleRootEquiv root)
  let dataIso : MoleculeDataIso source.molecule.1.data target.molecule.1.data :=
    section5Equation561NormalizedSingleOrbitDataIso ordered permutation root
  refine {
    dataIso := dataIso
    rootLabel_map := ?_
    order_within_component := ?_ }
  · intro line isRoot
    have sourceRoots : source.molecule.1.labels.rootLabelSet source.molecule.1.data.layers = {1} := by
      exact (definition57ExactFAtRoot_rootLabelSet_eq source.molecule).trans (Finset.Icc_self 1)
    have targetRoots : target.molecule.1.labels.rootLabelSet target.molecule.1.data.layers = {1} :=
      definition57ExactFAtRoot_rootLabelSet_eq target.molecule
    exact (singletonRootLabel target.molecule.1 targetRoots
      (dataIso.incidenceIso.lineEquiv line) ((dataIso.isRootLine_iff line).mpr isRoot)).trans
        (singletonRootLabel source.molecule.1 sourceRoots line isRoot).symm
  · intro first second _ labelOrder
    exact (section5Equation561NormalizedSingleOrbitDataIso_lt_iff
      choice realization permutation root positive second first).mpr labelOrder

/-- The same actual single map transports the literal empty previous
marking, even though its external root finsets use different spellings. -/
def section5Equation561NormalizedSingleOrbitMarkedDataIso
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    let reconstructed := definition514Equation561ActualPermutationRobustReconstruction realization
    ∀ (permutation : NonrootLinePermutation reconstructed.ambient.molecule.1)
      (root : Definition514SingleRoot reconstructed.ambient.molecule
        reconstructed.ambient.previousLabels),
      Definition514MarkedDataIso
        (definition514MarkedRelabelByNonrootPermutation
          (definition514Equation561RealizedMarkedComponent realization
            (some (reconstructed.discardedRootEquiv root)))
          ((definition514Equation561ConstructedAmbientAllocatedPermutationEquiv reconstructed
            permutation).2 (some (reconstructed.discardedRootEquiv root))))
        (definition514CanonicalSingleEmptyMarkedComponent
          (definition514MarkedRelabelByNonrootPermutation reconstructed.ambient permutation)
          ((definition514MarkedRelabelByNonrootPermutationIso reconstructed.ambient
            permutation).singleRootEquiv root)) := by
  let reconstructed := definition514Equation561ActualPermutationRobustReconstruction realization
  dsimp only
  intro permutation root
  refine {
    dataIso := section5Equation561NormalizedSingleOrbitDataIso realization permutation root
    previous_mem_map := ?_ }
  intro line
  rw [definition514MarkedRelabelByNonrootPermutation_previous_mem_iff]
  simp only [definition514CanonicalSingleEmptyMarkedComponent,
    definition514Equation561RealizedMarkedComponent, Subtype.coe_eta, Finset.notMem_empty]

set_option maxHeartbeats 5000000 in
/-- The particular normalized single transport consumed by the original
nonconstant (5.61) sum follows from PRINTED (5.15), with no arbitrary-data
covariance premise or orbit collapse. -/
theorem section5Equation561NormalizedSingleOrbitEquation515OfPrinted
    (choice : Definition514Equation561IndependentClassChoice parameters ell Q)
    (realization : Definition514Equation561IndependentRHSRealization
      (definition514Equation561IndependentRHSOfClassChoice choice))
    {d : ℕ} (penrose : Definition57CarrierExactPenroseFamily d ell)
    (equation515 : Definition57Equation515CarrierExact d ell penrose) :
    let ordered := definition514Equation561OrderPreservingIndependentRHSRealization realization
    let reconstructed := definition514Equation561ActualPermutationRobustReconstruction ordered
    ∀ (permutation : NonrootLinePermutation reconstructed.ambient.molecule.1)
      (root : Definition514SingleRoot reconstructed.ambient.molecule
        reconstructed.ambient.previousLabels),
      1 ≤ (reconstructed.discardedRootEquiv root).1 →
      Definition57Equation515DataAtPair penrose
        (source := definition514MarkedOneLayerMolecule
          (definition514MarkedRelabelByNonrootPermutation
            (definition514Equation561RealizedMarkedComponent ordered
              (some (reconstructed.discardedRootEquiv root)))
            ((definition514Equation561ConstructedAmbientAllocatedPermutationEquiv reconstructed
              permutation).2 (some (reconstructed.discardedRootEquiv root)))))
        (target := definition514MarkedOneLayerMolecule
          (definition514CanonicalSingleEmptyMarkedComponent
            (definition514MarkedRelabelByNonrootPermutation reconstructed.ambient permutation)
            ((definition514MarkedRelabelByNonrootPermutationIso reconstructed.ambient
              permutation).singleRootEquiv root)))
        (section5Equation561NormalizedSingleOrbitDataIso ordered permutation root) := by
  let ordered := definition514Equation561OrderPreservingIndependentRHSRealization realization
  let reconstructed := definition514Equation561ActualPermutationRobustReconstruction ordered
  dsimp only
  intro permutation root positive
  let source := definition514MarkedOneLayerMolecule
    (definition514MarkedRelabelByNonrootPermutation
      (definition514Equation561RealizedMarkedComponent ordered
        (some (reconstructed.discardedRootEquiv root)))
      ((definition514Equation561ConstructedAmbientAllocatedPermutationEquiv reconstructed
        permutation).2 (some (reconstructed.discardedRootEquiv root))))
  let target := definition514MarkedOneLayerMolecule
    (definition514CanonicalSingleEmptyMarkedComponent
      (definition514MarkedRelabelByNonrootPermutation reconstructed.ambient permutation)
      ((definition514MarkedRelabelByNonrootPermutationIso reconstructed.ambient
        permutation).singleRootEquiv root))
  let relabeling : Definition57OrderPreservingNonrootRelabeling source.molecule target.molecule :=
    section5Equation561NormalizedSingleOrbitOrderPreservingRelabeling
      choice realization permutation root positive
  exact equation515 source target relabeling

end

end Boltzmann.HardSphere
