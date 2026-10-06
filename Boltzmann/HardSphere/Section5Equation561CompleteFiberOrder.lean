module

public import Boltzmann.HardSphere.Section5Equation561OrderedFiberAction
public import Boltzmann.HardSphere.Definition514NormalizedAssemblyOrbitAverage
public import Boltzmann.HardSphere.Definition514FiniteAssemblyLineCoverage

/-!
# Complete label order of the nonconstant component orbit

The canonical nonroot interval lies strictly above all roots. Together with
the actual nonroot fiber theorem this supplies every root/nonroot comparison
needed in (5.64)--(5.67). Component permutations are retained throughout.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}

private theorem literalRelabeledLabel
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (permutation : NonrootLinePermutation marked.molecule.1)
    (line : marked.molecule.1.data.incidence.Line) :
    (definition514MarkedRelabelByNonrootPermutation marked permutation).molecule.1.labels line =
      marked.molecule.1.labels (permutation.val line) := rfl

private theorem normalizedRootBeforeNonroot
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (normalized : Definition514QNormalizedLabelSet marked)
    (root nonroot : marked.molecule.1.data.incidence.Line)
    (rootStatus : marked.molecule.1.data.layers.IsRootLine root)
    (nonrootStatus : ¬ marked.molecule.1.data.layers.IsRootLine nonroot) :
    marked.molecule.1.labels root < marked.molecule.1.labels nonroot := by
  have rootMem : marked.molecule.1.labels root ∈ Q := by
    exact (congrArg (fun labels : Finset ℕ => marked.molecule.1.labels root ∈ labels)
      (definition57ExactFAtRoot_rootLabelSet_eq marked.molecule)).mp
        ((marked.molecule.1.labels.mem_rootLabelSet _ _).mpr ⟨root, rootStatus, rfl⟩)
  have nonrootMem := (marked.molecule.1.labels.mem_nonrootLabelSet _ _).mpr
    ⟨nonroot, nonrootStatus, rfl⟩
  have notRootLabel : marked.molecule.1.labels nonroot ∉ Q := by
    intro rootMember
    have rootMember' := (congrArg
      (fun labels : Finset ℕ => marked.molecule.1.labels nonroot ∈ labels)
      (definition57ExactFAtRoot_rootLabelSet_eq marked.molecule)).mpr rootMember
    exact (Finset.disjoint_left.mp
      (marked.molecule.1.labels.disjoint_rootLabelSet_nonrootLabelSet _))
      rootMember' nonrootMem
  have member := (marked.molecule.1.labels.mem_labelSet _).mpr ⟨nonroot, rfl⟩
  rw [normalized] at member
  have lower := (Finset.mem_Icc.mp
    ((Finset.mem_union.mp member).resolve_left notRootLabel)).1
  have upper : marked.molecule.1.labels root ≤ Q.sup id :=
    Finset.le_sup (f := id) rootMem
  omega

private theorem relabeledRootBeforeNonroot
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (normalized : Definition514QNormalizedLabelSet marked)
    (permutation : NonrootLinePermutation marked.molecule.1)
    (root nonroot : marked.molecule.1.data.incidence.Line)
    (rootStatus : marked.molecule.1.data.layers.IsRootLine root)
    (nonrootStatus : ¬ marked.molecule.1.data.layers.IsRootLine nonroot) :
    (definition514MarkedRelabelByNonrootPermutation marked permutation).molecule.1.labels root <
      (definition514MarkedRelabelByNonrootPermutation marked permutation).molecule.1.labels nonroot := by
  rw [literalRelabeledLabel, literalRelabeledLabel, permutation.2 root rootStatus]
  exact normalizedRootBeforeNonroot marked normalized root (permutation.val nonroot)
    rootStatus ((NonrootLinePermutation.nonroot_iff _ _ _).mpr nonrootStatus)

/-- All comparisons, including mixed root/nonroot pairs, agree between the
actual ambient relabeling and its encoded nonconstant retained-component
permutation. No arbitrary molecule-data covariance is used. -/
theorem section5Equation561ActualRetainedRelabeledEmbedding_lt_iff
    (choice : Definition514Equation561IndependentClassChoice parameters ell Q)
    (realization : Definition514Equation561IndependentRHSRealization
      (definition514Equation561IndependentRHSOfClassChoice choice)) :
    let ordered := definition514Equation561OrderPreservingIndependentRHSRealization realization
    let reconstructed := definition514Equation561ActualPermutationRobustReconstruction ordered
    ∀ (permutation : NonrootLinePermutation reconstructed.ambient.molecule.1)
      (first second : ordered.retainedRepresentative.marked.molecule.1.data.incidence.Line),
      (definition514MarkedRelabelByNonrootPermutation reconstructed.ambient permutation).molecule.1.labels
          (definition514Equation561AssembledComponentLineEmbedding ordered none first) <
        (definition514MarkedRelabelByNonrootPermutation reconstructed.ambient permutation).molecule.1.labels
          (definition514Equation561AssembledComponentLineEmbedding ordered none second) ↔
        (definition514MarkedRelabelByNonrootPermutation ordered.retainedRepresentative.marked
          ((definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
            reconstructed permutation).2 none)).molecule.1.labels first <
        (definition514MarkedRelabelByNonrootPermutation ordered.retainedRepresentative.marked
          ((definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
            reconstructed permutation).2 none)).molecule.1.labels second := by
  let ordered := definition514Equation561OrderPreservingIndependentRHSRealization realization
  let reconstructed := definition514Equation561ActualPermutationRobustReconstruction ordered
  dsimp only
  intro permutation first second
  let componentPermutation :=
    (definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
      reconstructed permutation).2 none
  let embed := definition514Equation561AssembledComponentLineEmbedding ordered none
  have rootStatus (line : ordered.retainedRepresentative.marked.molecule.1.data.incidence.Line) :
      reconstructed.ambient.molecule.1.data.layers.IsRootLine (embed line) ↔
        ordered.retainedRepresentative.marked.molecule.1.data.layers.IsRootLine line :=
    definition514Equation561AssembledComponentLineEmbedding_isRootLine_iff ordered none line
  have ambientMixed := relabeledRootBeforeNonroot reconstructed.ambient
    (definition514Equation561CanonicalRHSAssembly_ambient_isNormalized choice ordered) permutation
  have sourceMixed := relabeledRootBeforeNonroot ordered.retainedRepresentative.marked
    (definition514Equation561OrderPreservingIndependentRHSRealization_isNormalized
      realization none) componentPermutation
  have rootLabel (line : ordered.retainedRepresentative.marked.molecule.1.data.incidence.Line)
      (isRoot : ordered.retainedRepresentative.marked.molecule.1.data.layers.IsRootLine line) :
      (definition514MarkedRelabelByNonrootPermutation reconstructed.ambient permutation).molecule.1.labels
          (embed line) =
        (definition514MarkedRelabelByNonrootPermutation ordered.retainedRepresentative.marked
          componentPermutation).molecule.1.labels line := by
    rw [literalRelabeledLabel, literalRelabeledLabel,
      permutation.2 (embed line) ((rootStatus line).mpr isRoot)]
    exact (definition514Equation561AssembledComponentLineEmbedding_label ordered none line).trans
      ((definition514Equation561RetainedAllocatedLabel_root ordered line isRoot).trans
        (congrArg ordered.retainedRepresentative.marked.molecule.1.labels
          (componentPermutation.2 line isRoot)).symm)
  by_cases firstRoot : ordered.retainedRepresentative.marked.molecule.1.data.layers.IsRootLine first
  · by_cases secondRoot : ordered.retainedRepresentative.marked.molecule.1.data.layers.IsRootLine second
    · exact iff_of_eq (congrArg₂ (fun a b : ℕ => a < b) (rootLabel first firstRoot)
        (rootLabel second secondRoot))
    · exact ⟨fun _ => sourceMixed first second firstRoot secondRoot,
        fun _ => ambientMixed (embed first) (embed second) ((rootStatus first).mpr firstRoot)
          (fun h => secondRoot ((rootStatus second).mp h))⟩
  · by_cases secondRoot : ordered.retainedRepresentative.marked.molecule.1.data.layers.IsRootLine second
    · exact iff_of_false
        (not_lt_of_gt (ambientMixed (embed second) (embed first) ((rootStatus second).mpr secondRoot)
          (fun h => firstRoot ((rootStatus first).mp h))))
        (not_lt_of_gt (sourceMixed second first secondRoot firstRoot))
    · have comparison := section5Equation561OrderedRelabeledAmbientNonrootLift_lt_iff
        realization reconstructed permutation none ⟨first, firstRoot⟩ ⟨second, secondRoot⟩
      exact (iff_of_eq (congrArg₂
        (fun a b : reconstructed.ambient.molecule.1.data.incidence.Line =>
          (definition514MarkedRelabelByNonrootPermutation reconstructed.ambient
            permutation).molecule.1.labels a <
          (definition514MarkedRelabelByNonrootPermutation reconstructed.ambient
            permutation).molecule.1.labels b)
        (section5Equation561ActualRetainedNonrootLift_eq_embedding
          ordered ⟨first, firstRoot⟩).symm
        (section5Equation561ActualRetainedNonrootLift_eq_embedding
          ordered ⟨second, secondRoot⟩).symm)).trans comparison

/-- The single-root branch preserves every comparison as well. Its unique
root is renamed from 1 to its discarded ambient root, while both labels lie
strictly below every nonroot label in their respective canonical carriers. -/
theorem section5Equation561ActualSingleRelabeledEmbedding_lt_iff
    (choice : Definition514Equation561IndependentClassChoice parameters ell Q)
    (realization : Definition514Equation561IndependentRHSRealization
      (definition514Equation561IndependentRHSOfClassChoice choice)) :
    let ordered := definition514Equation561OrderPreservingIndependentRHSRealization realization
    let reconstructed := definition514Equation561ActualPermutationRobustReconstruction ordered
    ∀ (permutation : NonrootLinePermutation reconstructed.ambient.molecule.1)
      (root : Definition514Equation561DiscardedRoot choice)
      (first second : (ordered.singleRepresentatives root).1.data.incidence.Line),
      (definition514MarkedRelabelByNonrootPermutation reconstructed.ambient permutation).molecule.1.labels
          (definition514Equation561AssembledComponentLineEmbedding ordered (some root) first) <
        (definition514MarkedRelabelByNonrootPermutation reconstructed.ambient permutation).molecule.1.labels
          (definition514Equation561AssembledComponentLineEmbedding ordered (some root) second) ↔
        (definition514MarkedRelabelByNonrootPermutation
          (definition514Equation561RealizedMarkedComponent ordered (some root))
          ((definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
            reconstructed permutation).2 (some root))).molecule.1.labels first <
        (definition514MarkedRelabelByNonrootPermutation
          (definition514Equation561RealizedMarkedComponent ordered (some root))
          ((definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
            reconstructed permutation).2 (some root))).molecule.1.labels second := by
  let ordered := definition514Equation561OrderPreservingIndependentRHSRealization realization
  let reconstructed := definition514Equation561ActualPermutationRobustReconstruction ordered
  dsimp only
  intro permutation root first second
  let component := definition514Equation561RealizedMarkedComponent ordered (some root)
  let componentPermutation :=
    (definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
      reconstructed permutation).2 (some root)
  let embed := definition514Equation561AssembledComponentLineEmbedding ordered (some root)
  have rootStatus (line : (ordered.singleRepresentatives root).1.data.incidence.Line) :
      reconstructed.ambient.molecule.1.data.layers.IsRootLine (embed line) ↔
        component.molecule.1.data.layers.IsRootLine line :=
    definition514Equation561AssembledComponentLineEmbedding_isRootLine_iff ordered (some root) line
  have ambientMixed := relabeledRootBeforeNonroot reconstructed.ambient
    (definition514Equation561CanonicalRHSAssembly_ambient_isNormalized choice ordered) permutation
  have sourceMixed := relabeledRootBeforeNonroot component
    (definition514Equation561OrderPreservingIndependentRHSRealization_isNormalized
      realization (some root)) componentPermutation
  have ambientRootLabel (line : (ordered.singleRepresentatives root).1.data.incidence.Line)
      (isRoot : component.molecule.1.data.layers.IsRootLine line) :
      (definition514MarkedRelabelByNonrootPermutation reconstructed.ambient permutation).molecule.1.labels
        (embed line) = root.1 := by
    rw [literalRelabeledLabel, permutation.2 (embed line) ((rootStatus line).mpr isRoot)]
    exact (definition514Equation561AssembledComponentLineEmbedding_label ordered (some root) line).trans
      (definition514Equation561SingleAllocatedLabel_root ordered root line isRoot)
  have sourceRootLabel (line : (ordered.singleRepresentatives root).1.data.incidence.Line)
      (isRoot : component.molecule.1.data.layers.IsRootLine line) :
      (definition514MarkedRelabelByNonrootPermutation component componentPermutation).molecule.1.labels
        line = 1 := by
    rw [literalRelabeledLabel, componentPermutation.2 line isRoot]
    exact definition514Equation561SingleRepresentative_rootLabel_eq_one ordered root line isRoot
  by_cases firstRoot : component.molecule.1.data.layers.IsRootLine first
  · by_cases secondRoot : component.molecule.1.data.layers.IsRootLine second
    · have targetEqual := (ambientRootLabel first firstRoot).trans
        (ambientRootLabel second secondRoot).symm
      have sourceEqual := (sourceRootLabel first firstRoot).trans
        (sourceRootLabel second secondRoot).symm
      exact iff_of_false (not_lt_of_ge (le_of_eq targetEqual.symm))
        (not_lt_of_ge (le_of_eq sourceEqual.symm))
    · exact ⟨fun _ => sourceMixed first second firstRoot secondRoot,
        fun _ => ambientMixed (embed first) (embed second) ((rootStatus first).mpr firstRoot)
          (fun h => secondRoot ((rootStatus second).mp h))⟩
  · by_cases secondRoot : component.molecule.1.data.layers.IsRootLine second
    · exact iff_of_false
        (not_lt_of_gt (ambientMixed (embed second) (embed first) ((rootStatus second).mpr secondRoot)
          (fun h => firstRoot ((rootStatus first).mp h))))
        (not_lt_of_gt (sourceMixed second first secondRoot firstRoot))
    · have comparison := section5Equation561OrderedRelabeledAmbientNonrootLift_lt_iff
        realization reconstructed permutation (some root) ⟨first, firstRoot⟩ ⟨second, secondRoot⟩
      exact (iff_of_eq (congrArg₂
        (fun a b : reconstructed.ambient.molecule.1.data.incidence.Line =>
          (definition514MarkedRelabelByNonrootPermutation reconstructed.ambient
            permutation).molecule.1.labels a <
          (definition514MarkedRelabelByNonrootPermutation reconstructed.ambient
            permutation).molecule.1.labels b)
        (section5Equation561ActualSingleNonrootLift_eq_embedding
          ordered root ⟨first, firstRoot⟩).symm
        (section5Equation561ActualSingleNonrootLift_eq_embedding
          ordered root ⟨second, secondRoot⟩).symm)).trans comparison

end

end Boltzmann.HardSphere
