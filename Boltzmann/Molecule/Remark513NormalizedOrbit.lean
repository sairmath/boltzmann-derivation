module

public import Boltzmann.Molecule.Remark513OrbitAverage

/-!
# The complete fixed-carrier labeling orbit in Remark 5.13

For one fixed molecule structure, Definition 3.3 retains every root label and
forgets the assignment of labels to non-root lines.  This file proves that the
root-fixing line-permutation group parametrizes exactly all injective labelings
on that fixed carrier which have the same full label set and the same root
labels.  In particular, when the full label set is normalized to
`[1, |M|ₚ]`, the factorial group used by the Remark-5.13 average is neither
missing nor duplicating any fixed-carrier labeling assignment.

This is deliberately a fixed-carrier theorem.  It does not identify the
permutation type with a fiber of the global Definition-3.3 quotient, whose
relation also permits renaming the finite molecule-data carriers.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

namespace LineLabeling

variable {incidence : RawIncidence}

/-- The unique permutation of a finite line carrier which matches two
injective labelings with the same finite image.  The orientation is chosen so
that `base (permutation line) = target line`. -/
noncomputable def permutationOfLabelSetEq
    (base target : LineLabeling incidence ℕ)
    (labelSetEq : target.labelSet = base.labelSet) :
    Equiv.Perm incidence.Line := by
  let matchingLine : incidence.Line → incidence.Line := fun line =>
    Classical.choose
      ((base.mem_labelSet (target line)).mp (by
        rw [← labelSetEq]
        exact (target.mem_labelSet (target line)).mpr ⟨line, rfl⟩))
  have matchingLabel : ∀ line,
      base (matchingLine line) = target line := fun line =>
    Classical.choose_spec
      ((base.mem_labelSet (target line)).mp (by
        rw [← labelSetEq]
        exact (target.mem_labelSet (target line)).mpr ⟨line, rfl⟩))
  have matchingLineInjective : Function.Injective matchingLine := by
    intro first second h
    apply target.injective
    rw [← matchingLabel first, ← matchingLabel second, h]
  exact Equiv.ofBijective matchingLine
    ⟨matchingLineInjective,
      Finite.surjective_of_injective matchingLineInjective⟩

/-- The matching permutation has the defining label-transport law. -/
@[simp]
theorem permutationOfLabelSetEq_label
    (base target : LineLabeling incidence ℕ)
    (labelSetEq : target.labelSet = base.labelSet)
    (line : incidence.Line) :
    base (base.permutationOfLabelSetEq target labelSetEq line) =
      target line := by
  unfold permutationOfLabelSetEq
  exact Classical.choose_spec
    ((base.mem_labelSet (target line)).mp (by
      rw [← labelSetEq]
      exact (target.mem_labelSet (target line)).mpr ⟨line, rfl⟩))

end LineLabeling

namespace NonrootLinePermutation

/-- Equal full label sets and equal root labels canonically determine a
root-fixing line permutation. -/
noncomputable def ofLabeling
    (M : LabeledMolecule)
    (target : LineLabeling M.data.incidence ℕ)
    (labelSetEq : target.labelSet = M.labels.labelSet)
    (rootEquivalent : RootEquivalent M.data.layers M.labels target) :
    NonrootLinePermutation M := by
  refine ⟨M.labels.permutationOfLabelSetEq target labelSetEq, ?_⟩
  intro line hroot
  apply M.labels.injective
  rw [M.labels.permutationOfLabelSetEq_label target labelSetEq]
  exact (rootEquivalent line hroot).symm

/-- The canonical root-fixing permutation realizes the supplied target
labeling pointwise. -/
@[simp]
theorem ofLabeling_label
    (M : LabeledMolecule)
    (target : LineLabeling M.data.incidence ℕ)
    (labelSetEq : target.labelSet = M.labels.labelSet)
    (rootEquivalent : RootEquivalent M.data.layers M.labels target)
    (line : M.data.incidence.Line) :
    M.labels ((ofLabeling M target labelSetEq rootEquivalent).val line) =
      target line :=
  M.labels.permutationOfLabelSetEq_label target labelSetEq line

/-- A root-fixing permutation is uniquely determined by the labeling which it
induces from an injective base labeling. -/
theorem ext_of_relabel_eq
    (M : LabeledMolecule)
    (first second : NonrootLinePermutation M)
    (hlabels :
      (M.relabelByNonrootPermutation first).labels =
        (M.relabelByNonrootPermutation second).labels) :
    first = second := by
  apply Subtype.ext
  apply Equiv.ext
  intro line
  apply M.labels.injective
  exact congrArg
    (fun labels : LineLabeling M.data.incidence ℕ => labels line) hlabels

end NonrootLinePermutation

/-! ## Exact fixed-carrier representative family -/

/-- All label assignments on the literal carrier of `M` which have the same
finite label set and agree with `M` on every root line. -/
def Remark513FixedCarrierLabelingFamily (M : LabeledMolecule) :=
  {labels : LineLabeling M.data.incidence ℕ //
    labels.labelSet = M.labels.labelSet ∧
      RootEquivalent M.data.layers M.labels labels}

namespace Remark513FixedCarrierLabelingFamily

/-- Install one member of the fixed-carrier labeling family on the unchanged
molecule structure. -/
def toLabeledMolecule (M : LabeledMolecule)
    (labels : Remark513FixedCarrierLabelingFamily M) : LabeledMolecule where
  data := M.data
  wellFormed := M.wellFormed
  labels := labels.1

@[simp]
theorem toLabeledMolecule_data (M : LabeledMolecule)
    (labels : Remark513FixedCarrierLabelingFamily M) :
    (labels.toLabeledMolecule M).data = M.data :=
  rfl

@[simp]
theorem toLabeledMolecule_labels (M : LabeledMolecule)
    (labels : Remark513FixedCarrierLabelingFamily M) :
    (labels.toLabeledMolecule M).labels = labels.1 :=
  rfl

end Remark513FixedCarrierLabelingFamily

/-- Root-fixing line permutations parametrize exactly the fixed-carrier
Definition-3.3 subfamily with unchanged full label set and root labels. -/
noncomputable def remark513FixedCarrierLabelingEquiv
    (M : LabeledMolecule) :
    NonrootLinePermutation M ≃ Remark513FixedCarrierLabelingFamily M where
  toFun permutation :=
    ⟨(M.relabelByNonrootPermutation permutation).labels,
      ⟨relabelByNonrootPermutation_labelSet M permutation,
        fun line hroot =>
          (M.relabelByNonrootPermutation_rootLabel
            permutation line hroot).symm⟩⟩
  invFun target :=
    NonrootLinePermutation.ofLabeling M target.1 target.2.1 target.2.2
  left_inv permutation := by
    apply NonrootLinePermutation.ext_of_relabel_eq M
    apply LineLabeling.ext
    intro line
    exact NonrootLinePermutation.ofLabeling_label
      M (M.relabelByNonrootPermutation permutation).labels
        (relabelByNonrootPermutation_labelSet M permutation)
        (fun root hroot =>
          (M.relabelByNonrootPermutation_rootLabel
            permutation root hroot).symm)
        line
  right_inv target := by
    apply Subtype.ext
    apply LineLabeling.ext
    intro line
    exact NonrootLinePermutation.ofLabeling_label
      M target.1 target.2.1 target.2.2 line

/-- The fixed-carrier labeling family is finite because it is explicitly
equivalent to the finite root-fixing permutation group. -/
noncomputable instance instFintypeRemark513FixedCarrierLabelingFamily
    (M : LabeledMolecule) :
    Fintype (Remark513FixedCarrierLabelingFamily M) :=
  Fintype.ofEquiv (NonrootLinePermutation M)
    (remark513FixedCarrierLabelingEquiv M)

/-- The orbit sum is literally the sum over all and only the fixed-carrier
label assignments with unchanged root labels and unchanged full label set. -/
theorem remark513FixedCarrierOrbitSum_eq_sum_labelingFamily
    (M : LabeledMolecule) (rawTerm : LabeledMolecule → ℝ) :
    remark513FixedCarrierOrbitSum M rawTerm =
      ∑ labels : Remark513FixedCarrierLabelingFamily M,
        rawTerm (labels.toLabeledMolecule M) := by
  unfold remark513FixedCarrierOrbitSum
  have relabel_eq (permutation : NonrootLinePermutation M) :
      ((remark513FixedCarrierLabelingEquiv M permutation).toLabeledMolecule M) =
        M.relabelByNonrootPermutation permutation := by
    rfl
  calc
    (∑ permutation : NonrootLinePermutation M,
        rawTerm (M.relabelByNonrootPermutation permutation)) =
        ∑ permutation : NonrootLinePermutation M,
          rawTerm
            ((remark513FixedCarrierLabelingEquiv M permutation)
              |>.toLabeledMolecule M) := by
      simp_rw [relabel_eq]
    _ = ∑ labels : Remark513FixedCarrierLabelingFamily M,
          rawTerm (labels.toLabeledMolecule M) :=
      Equiv.sum_comp (remark513FixedCarrierLabelingEquiv M)
        (fun labels : Remark513FixedCarrierLabelingFamily M =>
          rawTerm (labels.toLabeledMolecule M))

/-- The average therefore has the factorial finite-family form used in
Remark 5.13.  Its specialization to the normalized label set is supplied
separately, before any global quotient descent is attempted. -/
theorem remark513FixedCarrierOrbitAverage_eq_sum_labelingFamily_div_factorial
    (M : LabeledMolecule) (rawTerm : LabeledMolecule → ℝ) :
    remark513FixedCarrierOrbitAverage M rawTerm =
      (∑ labels : Remark513FixedCarrierLabelingFamily M,
          rawTerm (labels.toLabeledMolecule M)) /
        (M.data.layers.nonrootLineNumber.factorial : ℝ) := by
  rw [remark513FixedCarrierOrbitAverage,
    remark513FixedCarrierOrbitSum_eq_sum_labelingFamily]

/-- The exact fixed-carrier family has the factorial cardinality used in
Remark 5.13. -/
@[simp]
theorem remark513FixedCarrierLabelingFamily_card
    (M : LabeledMolecule) :
    Fintype.card (Remark513FixedCarrierLabelingFamily M) =
      M.data.layers.nonrootLineNumber.factorial := by
  calc
    Fintype.card (Remark513FixedCarrierLabelingFamily M) =
        Fintype.card (NonrootLinePermutation M) :=
      Fintype.card_congr (remark513FixedCarrierLabelingEquiv M).symm
    _ = M.data.layers.nonrootLineNumber.factorial :=
      NonrootLinePermutation.card M

/-- On a normalized representative, the fixed-carrier family is precisely
the family of labelings with full label set `[1, |M|ₚ]` and unchanged root
labels. -/
theorem remark513FixedCarrierLabelingFamily_iff_normalized
    (M : LabeledMolecule)
    (normalized : Remark513NormalizedLabelSet M)
    (labels : LineLabeling M.data.incidence ℕ) :
    (labels.labelSet = M.labels.labelSet ∧
        RootEquivalent M.data.layers M.labels labels) ↔
      labels.labelSet =
          Finset.Icc 1 M.data.incidence.particleLineNumber ∧
        RootEquivalent M.data.layers M.labels labels := by
  rw [normalized]

end

end Boltzmann.Molecule
