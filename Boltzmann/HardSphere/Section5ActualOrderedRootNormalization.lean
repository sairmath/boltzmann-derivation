module

public import Boltzmann.HardSphere.Definition57PostcomposeLabelsCarrierInvariance
public import Boltzmann.Molecule.FiniteTouchRank

/-!
# Increasing normalization of all labels of an actual component

The actual signed component weight can be transported through an isomorphism
that preserves the order of every particle label. The arbitrary finite-set
root normalization used for class eligibility does not provide that order.

Here the complete label set is numbered by its existing increasing rank.
The finite bijection is extended to a permutation, so the existing transport
of previous-label markings and exact representative predicates applies. The
underlying molecule data are unchanged. When every original root precedes
every nonroot, the normalized roots are exactly the initial root interval.
This is the normalization needed for the actual equation-(5.61) class scalar.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule

noncomputable section

private def orderedLabel (M : LabeledMolecule)
    (label : {label : ℕ // label ∈ M.labels.labelSet}) :
    {label : ℕ // label ∈ Finset.Icc 1 M.data.incidence.particleLineNumber} :=
  ⟨(M.labels.labelSet.filter (fun earlier => earlier < label.1)).card + 1, by
    have bound := finiteTouchRank_lt_card M.labels.labelSet label.1 label.2
    rw [LineLabeling.card_labelSet] at bound
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

private def orderedLabelEquiv (M : LabeledMolecule) :
    {label : ℕ // label ∈ M.labels.labelSet} ≃
      {label : ℕ // label ∈ Finset.Icc 1 M.data.incidence.particleLineNumber} :=
  Equiv.ofBijective (orderedLabel M) ⟨by
    intro first second equal
    apply Subtype.ext
    apply (finiteTouchRank_eq_iff M.labels.labelSet first.1 second.1
      first.2 second.2).mp
    exact Nat.add_right_cancel (congrArg Subtype.val equal), by
    intro target
    have bounds := Finset.mem_Icc.mp target.2
    let index : Fin M.labels.labelSet.card := ⟨target.1 - 1, by
      rw [LineLabeling.card_labelSet]
      omega⟩
    obtain ⟨source, ⟨member, rank⟩, _⟩ :=
      existsUnique_finiteTouchRank M.labels.labelSet index
    refine ⟨⟨source, member⟩, Subtype.ext ?_⟩
    change (M.labels.labelSet.filter (fun earlier => earlier < source)).card + 1 =
      target.1
    change (M.labels.labelSet.filter (fun earlier => earlier < source)).card =
      target.1 - 1 at rank
    omega⟩

/-- Extend increasing one-based rank on the complete actual label set to a
permutation. Its values outside that label set play no role. -/
def section5ActualOrderedRootNormalizationPermutation (M : LabeledMolecule) :
    Equiv.Perm ℕ :=
  (orderedLabelEquiv M).extendSubtype

/-- The normalization permutation is literally one plus the number of
original labels preceding this line's label. -/
theorem section5ActualOrderedRootNormalizationPermutation_apply
    (M : LabeledMolecule) (line : M.data.incidence.Line) :
    section5ActualOrderedRootNormalizationPermutation M (M.labels line) =
      (M.labels.labelSet.filter (fun earlier => earlier < M.labels line)).card + 1 := by
  exact Equiv.extendSubtype_apply_of_mem (orderedLabelEquiv M) (M.labels line)
    ((M.labels.mem_labelSet _).mpr ⟨line, rfl⟩)

/-- Normalize all particle labels increasingly, retaining the original
incidence, layers, links, and well-formedness certificate. -/
def section5ActualOrderedRootNormalizedMolecule (M : LabeledMolecule) :
    LabeledMolecule :=
  M.postcomposeLabels (section5ActualOrderedRootNormalizationPermutation M)

/-- The structural data used by the native operator are unchanged. -/
@[simp] theorem section5ActualOrderedRootNormalizedMolecule_data
    (M : LabeledMolecule) :
    (section5ActualOrderedRootNormalizedMolecule M).data = M.data :=
  rfl

private theorem normalized_apply (M : LabeledMolecule)
    (line : M.data.incidence.Line) :
    (section5ActualOrderedRootNormalizedMolecule M).labels line =
      (M.labels.labelSet.filter (fun earlier => earlier < M.labels line)).card + 1 :=
  section5ActualOrderedRootNormalizationPermutation_apply M line

/-- The identity data isomorphism preserves the complete particle-label
order, including root/root and mixed root/nonroot comparisons. -/
theorem section5ActualOrderedRootNormalizedMolecule_lt_iff
    (M : LabeledMolecule) (first second : M.data.incidence.Line) :
    (section5ActualOrderedRootNormalizedMolecule M).labels first <
        (section5ActualOrderedRootNormalizedMolecule M).labels second ↔
      M.labels first < M.labels second := by
  rw [normalized_apply, normalized_apply, Nat.add_lt_add_iff_right]
  exact finiteTouchRank_lt_iff M.labels.labelSet (M.labels first) (M.labels second)
    ((M.labels.mem_labelSet _).mpr ⟨first, rfl⟩)
    ((M.labels.mem_labelSet _).mpr ⟨second, rfl⟩)

/-- Every normalized particle label occurs exactly once in the full paper
interval, including the empty-carrier case. -/
theorem section5ActualOrderedRootNormalizedMolecule_labelSet
    (M : LabeledMolecule) :
    (section5ActualOrderedRootNormalizedMolecule M).labels.labelSet =
      Finset.Icc 1 M.data.incidence.particleLineNumber := by
  apply Finset.eq_of_subset_of_card_le
  · intro label member
    obtain ⟨line, rfl⟩ :=
      ((section5ActualOrderedRootNormalizedMolecule M).labels.mem_labelSet _).mp member
    rw [normalized_apply]
    have bound := finiteTouchRank_lt_card M.labels.labelSet (M.labels line)
      ((M.labels.mem_labelSet _).mpr ⟨line, rfl⟩)
    rw [LineLabeling.card_labelSet] at bound
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · simp only [LineLabeling.card_labelSet, Nat.card_Icc,
      section5ActualOrderedRootNormalizedMolecule_data]
    omega

private theorem earlier_root_labels (M : LabeledMolecule)
    (rootBefore : ∀ root nonroot : M.data.incidence.Line,
      M.data.layers.IsRootLine root → ¬ M.data.layers.IsRootLine nonroot →
        M.labels root < M.labels nonroot)
    (root : M.data.incidence.Line) (isRoot : M.data.layers.IsRootLine root) :
    M.labels.labelSet.filter (fun earlier => earlier < M.labels root) =
      (M.labels.rootLabelSet M.data.layers).filter
        (fun earlier => earlier < M.labels root) := by
  ext label
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨member, before⟩
    obtain ⟨line, rfl⟩ := (M.labels.mem_labelSet _).mp member
    have lineRoot : M.data.layers.IsRootLine line := by
      by_contra nonroot
      exact (not_lt_of_ge (le_of_lt (rootBefore root line isRoot nonroot))) before
    exact ⟨(M.labels.mem_rootLabelSet _ _).mpr ⟨line, lineRoot, rfl⟩, before⟩
  · rintro ⟨member, before⟩
    obtain ⟨line, _lineRoot, rfl⟩ := (M.labels.mem_rootLabelSet _ _).mp member
    exact ⟨(M.labels.mem_labelSet _).mpr ⟨line, rfl⟩, before⟩

/-- On an original root, the normalization depends only on the literal root
label set. This is the root-coordinate reader used for the original AnyRoot
class scalar, independently of its chosen nonroot representative. -/
theorem section5ActualOrderedRootNormalizationPermutation_root_apply
    (M : LabeledMolecule)
    (rootBefore : ∀ root nonroot : M.data.incidence.Line,
      M.data.layers.IsRootLine root → ¬ M.data.layers.IsRootLine nonroot →
        M.labels root < M.labels nonroot)
    (root : M.data.incidence.Line) (isRoot : M.data.layers.IsRootLine root) :
    section5ActualOrderedRootNormalizationPermutation M (M.labels root) =
      ((M.labels.rootLabelSet M.data.layers).filter
        (fun earlier => earlier < M.labels root)).card + 1 := by
  rw [section5ActualOrderedRootNormalizationPermutation_apply,
    earlier_root_labels M rootBefore root isRoot]

/-- If all original roots precede all original nonroots, increasing complete
normalization sends the arbitrary literal root set to the exact paper root
interval. No assumption about the old roots already being consecutive is used. -/
theorem section5ActualOrderedRootNormalizedMolecule_rootLabelSet
    (M : LabeledMolecule)
    (rootBefore : ∀ root nonroot : M.data.incidence.Line,
      M.data.layers.IsRootLine root → ¬ M.data.layers.IsRootLine nonroot →
        M.labels root < M.labels nonroot) :
    (section5ActualOrderedRootNormalizedMolecule M).labels.rootLabelSet
        (section5ActualOrderedRootNormalizedMolecule M).data.layers =
      Finset.Icc 1 M.data.layers.rootLineNumber := by
  apply Finset.eq_of_subset_of_card_le
  · intro label member
    obtain ⟨line, isRoot, rfl⟩ :=
      ((section5ActualOrderedRootNormalizedMolecule M).labels.mem_rootLabelSet _ _).mp member
    rw [normalized_apply, earlier_root_labels M rootBefore line isRoot]
    have bound := finiteTouchRank_lt_card (M.labels.rootLabelSet M.data.layers)
      (M.labels line) ((M.labels.mem_rootLabelSet _ _).mpr ⟨line, isRoot, rfl⟩)
    rw [LineLabeling.card_rootLabelSet] at bound
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · simp only [LineLabeling.card_rootLabelSet, Nat.card_Icc,
      section5ActualOrderedRootNormalizedMolecule_data]
    omega

/-- Fullness and the absence of initial links are exactly the same original
conditions after normalization. -/
theorem section5ActualOrderedRootNormalizedMolecule_full_noLinks
    (M : LabeledMolecule) :
    ((section5ActualOrderedRootNormalizedMolecule M).data.incidence.IsFull ↔
      M.data.incidence.IsFull) ∧
    ((section5ActualOrderedRootNormalizedMolecule M).data.incidence.linkCount = 0 ↔
      M.data.incidence.linkCount = 0) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- On a positive physical label carrier with roots `[s]`, the required
root-before-nonroot condition follows directly from the literal root set. -/
theorem section5ActualRootsBeforeNonroots_of_Icc
    (M : LabeledMolecule) (s : ℕ)
    (positive : ∀ line : M.data.incidence.Line, 1 ≤ M.labels line)
    (roots : M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s)
    (root nonroot : M.data.incidence.Line)
    (isRoot : M.data.layers.IsRootLine root)
    (isNonroot : ¬ M.data.layers.IsRootLine nonroot) :
    M.labels root < M.labels nonroot := by
  have rootMember := (M.labels.mem_rootLabelSet _ _).mpr ⟨root, isRoot, rfl⟩
  rw [roots] at rootMember
  have rootBound := (Finset.mem_Icc.mp rootMember).2
  have nonrootBound : s < M.labels nonroot := by
    by_contra notAbove
    have member : M.labels nonroot ∈ M.labels.rootLabelSet M.data.layers := by
      rw [roots]
      exact Finset.mem_Icc.mpr ⟨positive nonroot, by omega⟩
    obtain ⟨line, lineRoot, sameLabel⟩ := (M.labels.mem_rootLabelSet _ _).mp member
    exact isNonroot ((M.labels.injective sameLabel) ▸ lineRoot)
  omega

end

end Boltzmann.HardSphere
