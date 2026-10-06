module

public import Boltzmann.HardSphere.Section5Equation561SingleOrbitOrder
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525SourceOperator

/-!
# Positive-root normalization of the actual single-component orbit

The paper's root labels are positive. This matters: the repository permits
arbitrary natural root finsets, and the literal swap r↔1 is not increasing
on a component with root0 and nonroot1. Here positivity is explicit and is
proved for genuine physical creation targets. With that exact condition,
the ACTUAL single-component transport, followed by the existing root swap,
satisfies the original fixed-root order-preserving (5.15) hypothesis.
The root-moving covariance needed to identify normalized component
composition with the physical disconnected-union law is still separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Definition514MarkedExactFAtRootIso

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}

/-- Positivity of every actual physical root follows from the creation
trace's complete physical label set [N], not a new target assumption. -/
theorem section5Equation561PhysicalCreated_rootLabel_pos
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    {N s : ℕ} {s_le_N : s ≤ N}
    (created : Definition510Equation525PhysicalCreatedPredicate
      N ell s parameters s_le_N marked.molecule.1)
    (label : ℕ) (member : label ∈ Q) : 1 ≤ label := by
  have rootMember := (congrArg (fun labels : Finset ℕ => label ∈ labels)
    (definition57ExactFAtRoot_rootLabelSet_eq marked.molecule)).mpr member
  obtain ⟨line, _root, labelEq⟩ :=
    (marked.molecule.1.labels.mem_rootLabelSet _ _).mp rootMember
  have labelMember := (marked.molecule.1.labels.mem_labelSet label).mpr ⟨line, labelEq⟩
  have full := definition510Equation525PhysicalCreatedTarget_labelSet_eq_full
    (⟨marked.molecule.1, created⟩ :
      Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N)
  rw [full] at labelMember
  exact (Finset.mem_Icc.mp labelMember).1

private theorem normalizedNonrootAboveSup
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (normalized : Definition514QNormalizedLabelSet marked)
    (line : marked.molecule.1.data.incidence.Line)
    (nonroot : ¬ marked.molecule.1.data.layers.IsRootLine line) :
    Q.sup id < marked.molecule.1.labels line := by
  have nonrootMember := (marked.molecule.1.labels.mem_nonrootLabelSet _ _).mpr
    ⟨line, nonroot, rfl⟩
  have notRootLabel : marked.molecule.1.labels line ∉ Q := by
    intro member
    have rootMember := (congrArg (fun labels : Finset ℕ =>
      marked.molecule.1.labels line ∈ labels)
      (definition57ExactFAtRoot_rootLabelSet_eq marked.molecule)).mpr member
    exact (Finset.disjoint_left.mp
      (marked.molecule.1.labels.disjoint_rootLabelSet_nonrootLabelSet _))
      rootMember nonrootMember
  have member := (marked.molecule.1.labels.mem_labelSet _).mpr ⟨line, rfl⟩
  rw [normalized] at member
  have lower := (Finset.mem_Icc.mp
    ((Finset.mem_union.mp member).resolve_left notRootLabel)).1
  omega

private theorem positiveRootSwap_lt_iff
    (root first second : ℕ) (positive : 1 ≤ root)
    (firstRange : first = root ∨ root < first)
    (secondRange : second = root ∨ root < second) :
    Equiv.swap root 1 first < Equiv.swap root 1 second ↔ first < second := by
  rcases firstRange with rfl | firstAbove
  · rcases secondRange with rfl | secondAbove
    · simp
    · have secondNotOne : second ≠ 1 := by omega
      rw [Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne (ne_of_gt secondAbove) secondNotOne]
      exact iff_of_true (by omega) secondAbove
  · have firstNotOne : first ≠ 1 := by omega
    rcases secondRange with rfl | secondAbove
    · rw [Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne (ne_of_gt firstAbove) firstNotOne]
      exact iff_of_false (by omega) (by omega)
    · have secondNotOne : second ≠ 1 := by omega
      rw [Equiv.swap_apply_of_ne_of_ne (ne_of_gt firstAbove) firstNotOne,
        Equiv.swap_apply_of_ne_of_ne (ne_of_gt secondAbove) secondNotOne]

private theorem postcomposedRootOrder
    (source target : LabeledMolecule)
    (iso : MoleculeDataIso source.data target.data)
    (rootLabel : ℕ) (positive : 1 ≤ rootLabel)
    (lower : ∀ line : source.data.incidence.Line,
      rootLabel ≤ target.labels (iso.incidenceIso.lineEquiv line))
    (order : ∀ first second : source.data.incidence.Line,
      target.labels (iso.incidenceIso.lineEquiv first) <
          target.labels (iso.incidenceIso.lineEquiv second) ↔
        source.labels first < source.labels second)
    (first second : source.data.incidence.Line) :
    (target.postcomposeLabels (Equiv.swap rootLabel 1)).labels
        (iso.incidenceIso.lineEquiv first) <
      (target.postcomposeLabels (Equiv.swap rootLabel 1)).labels
        (iso.incidenceIso.lineEquiv second) ↔
    source.labels first < source.labels second :=
  (positiveRootSwap_lt_iff rootLabel _ _ positive
    ((eq_or_lt_of_le (lower first)).imp Eq.symm id)
    ((eq_or_lt_of_le (lower second)).imp Eq.symm id)).trans (order first second)

private theorem actualSingleRootLabel
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    let reconstructed := definition514Equation561ActualPermutationRobustReconstruction realization
    ∀ (permutation : NonrootLinePermutation reconstructed.ambient.molecule.1)
      (root : Definition514SingleRoot reconstructed.ambient.molecule
        reconstructed.ambient.previousLabels),
      (definition514MarkedRelabelByNonrootPermutation reconstructed.ambient permutation).molecule.1.labels
        ((definition514MarkedRelabelByNonrootPermutationIso reconstructed.ambient
          permutation).singleRootEquiv root).1 =
      (reconstructed.discardedRootEquiv root).1 := by
  let reconstructed := definition514Equation561ActualPermutationRobustReconstruction realization
  dsimp only
  intro permutation root
  let iso := definition514MarkedRelabelByNonrootPermutationIso reconstructed.ambient permutation
  exact (iso.moleculeIso.rootLabel_map root.1 root.2.1).trans
    (reconstructed.discardedRootEquiv_label root).symm

set_option maxHeartbeats 1000000 in
/-- Every label in the actual unnormalized single restriction is at least
its actual discarded root label, including after the ambient orbit action. -/
theorem section5Equation561SingleOrbit_root_le_label
    (choice : Definition514Equation561IndependentClassChoice parameters ell Q)
    (realization : Definition514Equation561IndependentRHSRealization
      (definition514Equation561IndependentRHSOfClassChoice choice)) :
    let ordered := definition514Equation561OrderPreservingIndependentRHSRealization realization
    let reconstructed := definition514Equation561ActualPermutationRobustReconstruction ordered
    ∀ (permutation : NonrootLinePermutation reconstructed.ambient.molecule.1)
      (root : Definition514SingleRoot reconstructed.ambient.molecule
        reconstructed.ambient.previousLabels)
      (line : (ordered.singleRepresentatives
        (reconstructed.discardedRootEquiv root)).1.data.incidence.Line),
      (reconstructed.discardedRootEquiv root).1 ≤
        (definition514SingleComponent
          (definition514MarkedRelabelByNonrootPermutation reconstructed.ambient permutation).molecule
          (definition514MarkedRelabelByNonrootPermutation reconstructed.ambient permutation).previousLabels
          ((definition514MarkedRelabelByNonrootPermutationIso reconstructed.ambient
            permutation).singleRootEquiv root)).labels
          ((section5Equation561SingleOrbitDataIso ordered permutation root).incidenceIso.lineEquiv line) := by
  let ordered := definition514Equation561OrderPreservingIndependentRHSRealization realization
  let reconstructed := definition514Equation561ActualPermutationRobustReconstruction ordered
  dsimp only
  intro permutation root line
  let part := reconstructed.discardedRootEquiv root
  let target := definition514MarkedRelabelByNonrootPermutation reconstructed.ambient permutation
  let ambientIso := definition514MarkedRelabelByNonrootPermutationIso reconstructed.ambient permutation
  let movedRoot := ambientIso.singleRootEquiv root
  let raw := definition514SingleComponent target.molecule target.previousLabels movedRoot
  let dataIso := section5Equation561SingleOrbitDataIso ordered permutation root
  let embed := definition514Equation561AssembledComponentLineEmbedding ordered (some part)
  have range (line : (ordered.singleRepresentatives part).1.data.incidence.Line) :
      raw.labels (dataIso.incidenceIso.lineEquiv line) = part.1 ∨
        part.1 < raw.labels (dataIso.incidenceIso.lineEquiv line) := by
    by_cases isRoot : (ordered.singleRepresentatives part).1.data.layers.IsRootLine line
    · apply Or.inl
      have embeddedRoot :=
        (definition514Equation561AssembledComponentLineEmbedding_isRootLine_iff
          ordered (some part) line).mpr isRoot
      have fixed :
          target.molecule.1.labels (embed line) =
            reconstructed.ambient.molecule.1.labels (embed line) :=
        congrArg reconstructed.ambient.molecule.1.labels
          (permutation.2 (embed line) embeddedRoot)
      exact (section5Equation561SingleOrbitDataIso_label ordered permutation root line).trans
        (fixed.trans ((definition514Equation561AssembledComponentLineEmbedding_label
          ordered (some part) line).trans
            (definition514Equation561SingleAllocatedLabel_root ordered part line isRoot)))
    · have embeddedNonroot :
          ¬ reconstructed.ambient.molecule.1.data.layers.IsRootLine (embed line) := by
        intro h
        exact isRoot ((definition514Equation561AssembledComponentLineEmbedding_isRootLine_iff
          ordered (some part) line).mp h)
      have permutedNonroot :=
        (NonrootLinePermutation.nonroot_iff reconstructed.ambient.molecule.1 permutation
          (embed line)).mpr embeddedNonroot
      have high := normalizedNonrootAboveSup reconstructed.ambient
        (definition514Equation561CanonicalRHSAssembly_ambient_isNormalized choice ordered)
        (permutation.val (embed line)) permutedNonroot
      have rootUpper : part.1 ≤ Q.sup id :=
        Finset.le_sup (f := id) (Finset.mem_sdiff.mp part.2).1
      have reader :
          raw.labels (dataIso.incidenceIso.lineEquiv line) =
            reconstructed.ambient.molecule.1.labels (permutation.val (embed line)) :=
        section5Equation561SingleOrbitDataIso_label ordered permutation root line
      exact Or.inr ((congrArg (fun label : ℕ => part.1 < label) reader).mpr
        (lt_of_le_of_lt rootUpper high))
  rcases range line with equal | above
  · exact le_of_eq equal.symm
  · exact le_of_lt above

/-- The same actual single map, with its unchanged data codomain stated
as the normalized single carrier. This exposes the carrier equality without
asking later elaboration to unfold the recursive finite assembly. -/
def section5Equation561NormalizedSingleOrbitDataIso
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    let reconstructed := definition514Equation561ActualPermutationRobustReconstruction realization
    ∀ (permutation : NonrootLinePermutation reconstructed.ambient.molecule.1)
      (root : Definition514SingleRoot reconstructed.ambient.molecule
        reconstructed.ambient.previousLabels),
      MoleculeDataIso
        (definition514MarkedRelabelByNonrootPermutation
          (definition514Equation561RealizedMarkedComponent realization
            (some (reconstructed.discardedRootEquiv root)))
          ((definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
            reconstructed permutation).2 (some (reconstructed.discardedRootEquiv root)))).molecule.1.data
        (definition514NormalizedSingleComponent
          (definition514MarkedRelabelByNonrootPermutation reconstructed.ambient permutation).molecule
          (definition514MarkedRelabelByNonrootPermutation reconstructed.ambient permutation).previousLabels
          ((definition514MarkedRelabelByNonrootPermutationIso reconstructed.ambient
            permutation).singleRootEquiv root)).data := by
  dsimp only
  intro permutation root
  exact section5Equation561SingleOrbitDataIso realization permutation root

set_option maxHeartbeats 1000000 in
private theorem normalizeActualSingleFromOrder
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    let reconstructed := definition514Equation561ActualPermutationRobustReconstruction realization
    ∀ (permutation : NonrootLinePermutation reconstructed.ambient.molecule.1)
      (root : Definition514SingleRoot reconstructed.ambient.molecule reconstructed.ambient.previousLabels),
      let part := reconstructed.discardedRootEquiv root
      let ambient := definition514MarkedRelabelByNonrootPermutation reconstructed.ambient permutation
      let movedRoot := (definition514MarkedRelabelByNonrootPermutationIso
        reconstructed.ambient permutation).singleRootEquiv root
      let source := (definition514MarkedRelabelByNonrootPermutation
        (definition514Equation561RealizedMarkedComponent realization (some part))
        ((definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
          reconstructed permutation).2 (some part))).molecule.1
      let raw := definition514SingleComponent ambient.molecule ambient.previousLabels movedRoot
      let normalized := definition514NormalizedSingleComponent ambient.molecule ambient.previousLabels movedRoot
      let rawIso := section5Equation561SingleOrbitDataIso realization permutation root
      let normalizedIso := section5Equation561NormalizedSingleOrbitDataIso realization permutation root
      1 ≤ part.1 →
      (∀ line : (realization.singleRepresentatives part).1.data.incidence.Line,
        part.1 ≤ raw.labels (rawIso.incidenceIso.lineEquiv line)) →
      (∀ a b : (realization.singleRepresentatives part).1.data.incidence.Line,
        raw.labels (rawIso.incidenceIso.lineEquiv a) < raw.labels (rawIso.incidenceIso.lineEquiv b) ↔
          source.labels a < source.labels b) →
      ∀ a b : (realization.singleRepresentatives part).1.data.incidence.Line,
        normalized.labels (normalizedIso.incidenceIso.lineEquiv a) <
          normalized.labels (normalizedIso.incidenceIso.lineEquiv b) ↔ source.labels a < source.labels b := by
  let reconstructed := definition514Equation561ActualPermutationRobustReconstruction realization
  dsimp only
  intro permutation root positive lowerInput orderInput first second
  let part := reconstructed.discardedRootEquiv root
  let ambient := definition514MarkedRelabelByNonrootPermutation reconstructed.ambient permutation
  let movedRoot := (definition514MarkedRelabelByNonrootPermutationIso
    reconstructed.ambient permutation).singleRootEquiv root
  let source := (definition514MarkedRelabelByNonrootPermutation
    (definition514Equation561RealizedMarkedComponent realization (some part))
    ((definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
      reconstructed permutation).2 (some part))).molecule.1
  let target := definition514SingleComponent ambient.molecule ambient.previousLabels movedRoot
  let iso : MoleculeDataIso source.data target.data :=
    section5Equation561SingleOrbitDataIso realization permutation root
  have rootLabel : ambient.molecule.1.labels movedRoot.1 = part.1 :=
    actualSingleRootLabel realization permutation root
  have targetPositive : 1 ≤ ambient.molecule.1.labels movedRoot.1 :=
    (congrArg (fun label : ℕ => 1 ≤ label) rootLabel).mpr positive
  have lower (line : (realization.singleRepresentatives part).1.data.incidence.Line) :
      ambient.molecule.1.labels movedRoot.1 ≤ target.labels (iso.incidenceIso.lineEquiv line) :=
    (congrArg (fun label : ℕ => label ≤ target.labels (iso.incidenceIso.lineEquiv line))
      rootLabel).mpr (lowerInput line)
  exact postcomposedRootOrder source target iso
    (ambient.molecule.1.labels movedRoot.1) targetPositive lower orderInput first second

set_option maxHeartbeats 5000000 in
/-- The existing root normalization preserves ALL line comparisons for
this actual orbit map, assuming only positivity of its literal ambient root. -/
theorem section5Equation561NormalizedSingleOrbitDataIso_lt_iff
    (choice : Definition514Equation561IndependentClassChoice parameters ell Q)
    (realization : Definition514Equation561IndependentRHSRealization
      (definition514Equation561IndependentRHSOfClassChoice choice)) :
    let ordered := definition514Equation561OrderPreservingIndependentRHSRealization realization
    let reconstructed := definition514Equation561ActualPermutationRobustReconstruction ordered
    ∀ (permutation : NonrootLinePermutation reconstructed.ambient.molecule.1)
      (root : Definition514SingleRoot reconstructed.ambient.molecule
        reconstructed.ambient.previousLabels),
      let source := (definition514MarkedRelabelByNonrootPermutation
        (definition514Equation561RealizedMarkedComponent ordered
          (some (reconstructed.discardedRootEquiv root)))
        ((definition514Equation561ConstructedAmbientAllocatedPermutationEquiv reconstructed
          permutation).2 (some (reconstructed.discardedRootEquiv root)))).molecule.1
      1 ≤ (reconstructed.discardedRootEquiv root).1 →
      ∀ (first second : (ordered.singleRepresentatives
        (reconstructed.discardedRootEquiv root)).1.data.incidence.Line),
      let target := definition514MarkedRelabelByNonrootPermutation reconstructed.ambient permutation
      let movedRoot := (definition514MarkedRelabelByNonrootPermutationIso reconstructed.ambient
        permutation).singleRootEquiv root
      let dataIso := section5Equation561NormalizedSingleOrbitDataIso ordered permutation root
      (definition514NormalizedSingleComponent target.molecule target.previousLabels movedRoot).labels
          (dataIso.incidenceIso.lineEquiv first) <
        (definition514NormalizedSingleComponent target.molecule target.previousLabels movedRoot).labels
          (dataIso.incidenceIso.lineEquiv second) ↔
      source.labels first < source.labels second :=
  let ordered := definition514Equation561OrderPreservingIndependentRHSRealization realization
  let reconstructed := definition514Equation561ActualPermutationRobustReconstruction ordered
  fun (permutation : NonrootLinePermutation reconstructed.ambient.molecule.1)
    (root : Definition514SingleRoot reconstructed.ambient.molecule reconstructed.ambient.previousLabels)
    (positive : 1 ≤ (reconstructed.discardedRootEquiv root).1) =>
    normalizeActualSingleFromOrder
      (parameters := parameters) (ell := ell) (Q := Q)
      (rhs := definition514Equation561IndependentRHSOfClassChoice choice)
      ordered permutation root positive
      (section5Equation561SingleOrbit_root_le_label
        (parameters := parameters) (ell := ell) (Q := Q) choice realization permutation root)
      (section5Equation561SingleOrbitDataIso_lt_iff
        (parameters := parameters) (ell := ell) (Q := Q) choice realization permutation root)


end

end Boltzmann.HardSphere
