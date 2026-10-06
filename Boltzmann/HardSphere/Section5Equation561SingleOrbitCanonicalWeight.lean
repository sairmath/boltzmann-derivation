module

public import Boltzmann.HardSphere.Section5Equation561SingleOrbitWeight
public import Boltzmann.HardSphere.Section5Equation561SingleRootPhase

/-!
# The single-orbit factor at the literal ambient phase z_r

The ambient root permutation fixes the external root labels. Consequently
its actual normalized single factor is evaluated at z_r for the discarded
root r, exactly as in (5.61). The original printed (5.15) remains an explicit
operator input; encoded component orbit permutations are never discarded.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Definition514MarkedExactFAtRootIso

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}

/-- The actual moved root has the literal discarded external label r. -/
theorem section5Equation561PermutedSingleRootExternalLabel_eq_discarded
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    let reconstructed := definition514Equation561ActualPermutationRobustReconstruction realization
    ∀ (permutation : NonrootLinePermutation reconstructed.ambient.molecule.1)
      (root : Definition514SingleRoot reconstructed.ambient.molecule
        reconstructed.ambient.previousLabels),
      section5Equation561SingleRootExternalLabel
        (definition514MarkedRelabelByNonrootPermutation reconstructed.ambient permutation)
        ((definition514MarkedRelabelByNonrootPermutationIso reconstructed.ambient
          permutation).singleRootEquiv root) =
        ⟨(reconstructed.discardedRootEquiv root).1,
          (Finset.mem_sdiff.mp (reconstructed.discardedRootEquiv root).2).1⟩ := by
  let reconstructed := definition514Equation561ActualPermutationRobustReconstruction realization
  dsimp only
  intro permutation root
  apply Subtype.ext
  exact ((definition514MarkedRelabelByNonrootPermutationIso reconstructed.ambient
    permutation).moleculeIso.rootLabel_map root.1 root.2.1).trans
      (reconstructed.discardedRootEquiv_label root).symm

set_option maxHeartbeats 5000000 in
/-- The normalized single's actual canonical factor is the encoded
single-orbit weight at z_r. This keeps both the original printed covariance
input and positivity, and asserts no constant-orbit simplification. -/
theorem section5Equation561NormalizedSingleOrbitCanonicalWeightOfPrinted
    (choice : Definition514Equation561IndependentClassChoice parameters ell Q)
    (realization : Definition514Equation561IndependentRHSRealization
      (definition514Equation561IndependentRHSOfClassChoice choice))
    {d : ℕ} (penrose : Definition57CarrierExactPenroseFamily d ell)
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d Q) :
    let ordered := definition514Equation561OrderPreservingIndependentRHSRealization realization
    let reconstructed := definition514Equation561ActualPermutationRobustReconstruction ordered
    ∀ (permutation : NonrootLinePermutation reconstructed.ambient.molecule.1)
      (root : Definition514SingleRoot reconstructed.ambient.molecule
        reconstructed.ambient.previousLabels),
      1 ≤ (reconstructed.discardedRootEquiv root).1 →
      let ambient := definition514MarkedRelabelByNonrootPermutation reconstructed.ambient permutation
      let movedRoot := (definition514MarkedRelabelByNonrootPermutationIso
        reconstructed.ambient permutation).singleRootEquiv root
      let source := definition514MarkedRelabelByNonrootPermutation
        (definition514Equation561RealizedMarkedComponent ordered
          (some (reconstructed.discardedRootEquiv root)))
        ((definition514Equation561ConstructedAmbientAllocatedPermutationEquiv reconstructed
          permutation).2 (some (reconstructed.discardedRootEquiv root)))
      let target := definition514CanonicalSingleEmptyMarkedComponent ambient movedRoot
      definition514MarkedEquation542UncheckedPenroseWeight penrose target epsilon fA
          (cumulant.value target.previousLabels)
          (definition514CanonicalSingleRootLabelConfiguration d ambient z movedRoot) =
        definition514MarkedEquation542UncheckedPenroseWeight penrose source epsilon fA
          (cumulant.value source.previousLabels)
          (fun _ => z ⟨(reconstructed.discardedRootEquiv root).1,
            (Finset.mem_sdiff.mp (reconstructed.discardedRootEquiv root).2).1⟩) := by
  let ordered := definition514Equation561OrderPreservingIndependentRHSRealization realization
  let reconstructed := definition514Equation561ActualPermutationRobustReconstruction ordered
  dsimp only
  intro permutation root positive
  rw [section5Equation561CanonicalSingleRootLabels_eq_constant,
    section5Equation561PermutedSingleRootExternalLabel_eq_discarded]
  exact section5Equation561NormalizedSingleOrbitWeightOfPrinted
    choice realization penrose equation515 epsilon fA cumulant
    (z ⟨(reconstructed.discardedRootEquiv root).1,
      (Finset.mem_sdiff.mp (reconstructed.discardedRootEquiv root).2).1⟩)
    permutation root positive

end

end Boltzmann.HardSphere
