module

public import Boltzmann.Molecule.Remark513OrbitAverage
public import Mathlib.Data.Finset.Sort

/-!
# Normalized representatives for Remark 5.13

Remark 5.13 chooses representatives whose complete particle-label set is the
one-based interval `[1, |M|_p]`, while the root labels remain `[1, s]`.
This file proves that such a representative exists whenever the original
representative already has root-label set `[1, s]`.

The construction keeps the entire `MoleculeData` fixed.  Root-line labels are
left pointwise unchanged.  The non-root lines are ordered by their original
natural-number labels and matched, in increasing order, with the interval
`[s + 1, |M|_p]`.  Consequently the resulting molecule is Definition-3.3
equivalent to the original one through the identity data isomorphism.

No Definition-5.7 dynamics, operator covariance, or descent to a
Definition-5.11 quotient is asserted here.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

/-! ## The canonical non-root target interval -/

/-- The natural labels reserved for non-root lines in a Remark-5.13
normalized representative. -/
abbrev Remark513NonrootLabelInterval (M : LabeledMolecule) (s : ℕ) :=
  {label : ℕ //
    label ∈ Finset.Icc (s + 1) M.data.incidence.particleLineNumber}

/-- The printed root-label hypothesis forces the number of root lines to be
exactly `s`. -/
theorem rootLineNumber_eq_of_rootLabelSet_eq_Icc
    (M : LabeledMolecule) (s : ℕ)
    (hroot : M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s) :
    M.data.layers.rootLineNumber = s := by
  calc
    M.data.layers.rootLineNumber =
        (M.labels.rootLabelSet M.data.layers).card := by
      rw [LineLabeling.card_rootLabelSet]
    _ = (Finset.Icc 1 s).card := congrArg Finset.card hroot
    _ = s := by simp

/-- In particular, the root interval cannot be longer than the complete
particle-line carrier. -/
theorem rootIndex_le_particleLineNumber_of_rootLabelSet_eq_Icc
    (M : LabeledMolecule) (s : ℕ)
    (hroot : M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s) :
    s ≤ M.data.incidence.particleLineNumber := by
  have hpartition := M.data.layers.rootLineNumber_add_nonrootLineNumber
  rw [rootLineNumber_eq_of_rootLabelSet_eq_Icc M s hroot] at hpartition
  omega

/-- The target interval has exactly one label for every non-root line. -/
theorem card_remark513NonrootLabelInterval
    (M : LabeledMolecule) (s : ℕ)
    (hroot : M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s) :
    Fintype.card (Remark513NonrootLabelInterval M s) =
      M.data.layers.nonrootLineNumber := by
  rw [Fintype.card_coe, Nat.card_Icc,
    nonrootLineNumber_eq_particleLineNumber_sub_of_rootLabelSet_eq_Icc
      M s hroot]
  omega

/-! ## Increasing normalization of the non-root labels -/

/-- Identify each non-root line with its current label in the non-root label
set.  Injectivity of the original `LineLabeling` makes this a bijection. -/
def nonrootLineEquivNonrootLabelSet (M : LabeledMolecule) :
    NonrootLine M.data.layers ≃
      {label : ℕ // label ∈ M.labels.nonrootLabelSet M.data.layers} :=
  Equiv.ofBijective
    (fun line ↦ ⟨M.labels line.1,
      (M.labels.mem_nonrootLabelSet M.data.layers
        (M.labels line.1)).mpr ⟨line.1, line.2, rfl⟩⟩)
    ⟨by
      intro first second heq
      apply Subtype.ext
      apply M.labels.injective
      exact congrArg Subtype.val heq,
    by
      intro label
      obtain ⟨line, hnonroot, hlabel⟩ :=
        (M.labels.mem_nonrootLabelSet M.data.layers label.1).mp label.2
      refine ⟨⟨line, hnonroot⟩, ?_⟩
      apply Subtype.ext
      exact hlabel⟩

@[simp] theorem nonrootLineEquivNonrootLabelSet_apply_val
    (M : LabeledMolecule) (line : NonrootLine M.data.layers) :
    (nonrootLineEquivNonrootLabelSet M line).1 = M.labels line.1 :=
  rfl

/-- The unique increasing bijection from the current non-root label set to
the consecutive non-root target interval. -/
def remark513NonrootLabelOrderIso
    (M : LabeledMolecule) (s : ℕ)
    (hroot : M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s) :
    {label : ℕ // label ∈ M.labels.nonrootLabelSet M.data.layers} ≃o
      Remark513NonrootLabelInterval M s := by
  have hcurrent :
      (M.labels.nonrootLabelSet M.data.layers).card =
        M.data.layers.nonrootLineNumber := by
    simp
  have htarget :
      (Finset.Icc (s + 1) M.data.incidence.particleLineNumber).card =
        M.data.layers.nonrootLineNumber := by
    simpa [Fintype.card_coe] using
      card_remark513NonrootLabelInterval M s hroot
  exact
    ((M.labels.nonrootLabelSet M.data.layers).orderIsoOfFin hcurrent).symm.trans
      ((Finset.Icc (s + 1) M.data.incidence.particleLineNumber).orderIsoOfFin
        htarget)

/-- Match non-root lines, ordered by their old labels, with the consecutive
target interval. -/
def remark513NonrootLineNormalizationEquiv
    (M : LabeledMolecule) (s : ℕ)
    (hroot : M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s) :
    NonrootLine M.data.layers ≃ Remark513NonrootLabelInterval M s :=
  (nonrootLineEquivNonrootLabelSet M).trans
    (remark513NonrootLabelOrderIso M s hroot).toEquiv

/-- The canonical non-root normalization preserves the strict order of the
old natural-number labels. -/
theorem remark513NonrootLineNormalizationEquiv_lt_iff
    (M : LabeledMolecule) (s : ℕ)
    (hroot : M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s)
    (first second : NonrootLine M.data.layers) :
    (remark513NonrootLineNormalizationEquiv M s hroot first).1 <
        (remark513NonrootLineNormalizationEquiv M s hroot second).1 ↔
      M.labels first.1 < M.labels second.1 := by
  change
      (remark513NonrootLabelOrderIso M s hroot
          (nonrootLineEquivNonrootLabelSet M first)) <
          remark513NonrootLabelOrderIso M s hroot
            (nonrootLineEquivNonrootLabelSet M second) ↔
        nonrootLineEquivNonrootLabelSet M first <
          nonrootLineEquivNonrootLabelSet M second
  exact (remark513NonrootLabelOrderIso M s hroot).lt_iff_lt

/-! ## The normalized labeling and representative -/

/-- Keep root labels unchanged and send non-root lines increasingly to the
consecutive interval `[s + 1, |M|_p]`. -/
def remark513NormalizedLabeling
    (M : LabeledMolecule) (s : ℕ)
    (hroot : M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s) :
    LineLabeling M.data.incidence ℕ where
  toEmbedding := {
    toFun := fun line ↦
      if hline : M.data.layers.IsRootLine line then M.labels line
      else (remark513NonrootLineNormalizationEquiv M s hroot
        ⟨line, hline⟩).1
    inj' := by
      intro first second heq
      by_cases hfirst : M.data.layers.IsRootLine first
      · by_cases hsecond : M.data.layers.IsRootLine second
        · simp only [dite_eq_left hfirst, dite_eq_left hsecond] at heq
          exact M.labels.injective heq
        · have hfirstMem : M.labels first ∈ Finset.Icc 1 s := by
            rw [← hroot]
            exact (M.labels.mem_rootLabelSet M.data.layers
              (M.labels first)).mpr ⟨first, hfirst, rfl⟩
          have hsecondMem :=
            (remark513NonrootLineNormalizationEquiv M s hroot
              ⟨second, hsecond⟩).2
          simp only [dite_eq_left hfirst, dite_eq_right hsecond] at heq
          rcases Finset.mem_Icc.mp hfirstMem with ⟨_, hfirstUpper⟩
          rcases Finset.mem_Icc.mp hsecondMem with ⟨hsecondLower, _⟩
          omega
      · by_cases hsecond : M.data.layers.IsRootLine second
        · have hfirstMem :=
            (remark513NonrootLineNormalizationEquiv M s hroot
              ⟨first, hfirst⟩).2
          have hsecondMem : M.labels second ∈ Finset.Icc 1 s := by
            rw [← hroot]
            exact (M.labels.mem_rootLabelSet M.data.layers
              (M.labels second)).mpr ⟨second, hsecond, rfl⟩
          simp only [dite_eq_right hfirst, dite_eq_left hsecond] at heq
          rcases Finset.mem_Icc.mp hfirstMem with ⟨hfirstLower, _⟩
          rcases Finset.mem_Icc.mp hsecondMem with ⟨_, hsecondUpper⟩
          omega
        · simp only [dite_eq_right hfirst, dite_eq_right hsecond] at heq
          have htarget :
              remark513NonrootLineNormalizationEquiv M s hroot
                  ⟨first, hfirst⟩ =
                remark513NonrootLineNormalizationEquiv M s hroot
                  ⟨second, hsecond⟩ :=
            Subtype.ext heq
          have hsource :=
            (remark513NonrootLineNormalizationEquiv M s hroot).injective
              htarget
          exact congrArg Subtype.val hsource
  }

@[simp] theorem remark513NormalizedLabeling_apply_root
    (M : LabeledMolecule) (s : ℕ)
    (hroot : M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s)
    (line : M.data.incidence.Line)
    (hline : M.data.layers.IsRootLine line) :
    remark513NormalizedLabeling M s hroot line = M.labels line := by
  simp [remark513NormalizedLabeling, hline]

@[simp] theorem remark513NormalizedLabeling_apply_nonroot
    (M : LabeledMolecule) (s : ℕ)
    (hroot : M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s)
    (line : M.data.incidence.Line)
    (hline : ¬ M.data.layers.IsRootLine line) :
    remark513NormalizedLabeling M s hroot line =
      (remark513NonrootLineNormalizationEquiv M s hroot
        ⟨line, hline⟩).1 := by
  simp [remark513NormalizedLabeling, hline]

/-- The normalized representative has literally the same molecule data and
well-formedness proof as `M`; only its non-root labels are replaced. -/
def remark513NormalizedRepresentative
    (M : LabeledMolecule) (s : ℕ)
    (hroot : M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s) :
    LabeledMolecule where
  data := M.data
  wellFormed := M.wellFormed
  labels := remark513NormalizedLabeling M s hroot

@[simp] theorem remark513NormalizedRepresentative_data
    (M : LabeledMolecule) (s : ℕ)
    (hroot : M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s) :
    (remark513NormalizedRepresentative M s hroot).data = M.data :=
  rfl

@[simp] theorem remark513NormalizedRepresentative_rootLabelSet
    (M : LabeledMolecule) (s : ℕ)
    (hroot : M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s) :
    (remark513NormalizedRepresentative M s hroot).labels.rootLabelSet
        (remark513NormalizedRepresentative M s hroot).data.layers =
      Finset.Icc 1 s := by
  rw [← hroot]
  ext label
  simp only [LineLabeling.mem_rootLabelSet]
  constructor
  · rintro ⟨line, hline, hlabel⟩
    refine ⟨line, hline, ?_⟩
    change remark513NormalizedLabeling M s hroot line = label at hlabel
    exact (remark513NormalizedLabeling_apply_root
      M s hroot line hline).symm.trans hlabel
  · rintro ⟨line, hline, hlabel⟩
    refine ⟨line, hline, ?_⟩
    change remark513NormalizedLabeling M s hroot line = label
    exact (remark513NormalizedLabeling_apply_root
      M s hroot line hline).trans hlabel

/-- The non-root labels of the normalized representative are exactly the
complementary consecutive interval. -/
@[simp] theorem remark513NormalizedRepresentative_nonrootLabelSet
    (M : LabeledMolecule) (s : ℕ)
    (hroot : M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s) :
    (remark513NormalizedRepresentative M s hroot).labels.nonrootLabelSet
        (remark513NormalizedRepresentative M s hroot).data.layers =
      Finset.Icc (s + 1) M.data.incidence.particleLineNumber := by
  ext label
  simp only [LineLabeling.mem_nonrootLabelSet]
  constructor
  · rintro ⟨line, hline, hlabel⟩
    have hmem :=
      (remark513NonrootLineNormalizationEquiv M s hroot
        ⟨line, hline⟩).2
    change remark513NormalizedLabeling M s hroot line = label at hlabel
    have hvalue :
        (remark513NonrootLineNormalizationEquiv M s hroot
          ⟨line, hline⟩).1 = label :=
      (remark513NormalizedLabeling_apply_nonroot
        M s hroot line hline).symm.trans hlabel
    simpa only [hvalue] using hmem
  · intro hlabel
    let target : Remark513NonrootLabelInterval M s := ⟨label, hlabel⟩
    obtain ⟨line, hline⟩ :=
      (remark513NonrootLineNormalizationEquiv M s hroot).surjective target
    refine ⟨line.1, line.2, ?_⟩
    have hvalue := congrArg Subtype.val hline
    change remark513NormalizedLabeling M s hroot line.1 = label
    exact (remark513NormalizedLabeling_apply_nonroot
      M s hroot line.1 line.2).trans (by simpa [target] using hvalue)

/-- The full particle-label set of the constructed representative is exactly
the one-based interval required by Remark 5.13. -/
@[simp] theorem remark513NormalizedRepresentative_labelSet
    (M : LabeledMolecule) (s : ℕ)
    (hroot : M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s) :
    (remark513NormalizedRepresentative M s hroot).labels.labelSet =
      Finset.Icc 1 M.data.incidence.particleLineNumber := by
  let normalized := remark513NormalizedRepresentative M s hroot
  have hle :=
    rootIndex_le_particleLineNumber_of_rootLabelSet_eq_Icc M s hroot
  calc
    normalized.labels.labelSet =
        normalized.labels.rootLabelSet normalized.data.layers ∪
          normalized.labels.nonrootLabelSet normalized.data.layers := by
      exact (normalized.labels.rootLabelSet_union_nonrootLabelSet
        normalized.data.layers).symm
    _ = Finset.Icc 1 s ∪
        Finset.Icc (s + 1) M.data.incidence.particleLineNumber := by
      rw [remark513NormalizedRepresentative_rootLabelSet M s hroot,
        remark513NormalizedRepresentative_nonrootLabelSet M s hroot]
    _ = Finset.Icc 1 M.data.incidence.particleLineNumber := by
      ext label
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega

/-- The constructed representative satisfies the literal normalization
predicate already used by the fixed-carrier orbit average. -/
@[simp] theorem remark513NormalizedRepresentative_isNormalized
    (M : LabeledMolecule) (s : ℕ)
    (hroot : M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s) :
    Remark513NormalizedLabelSet
      (remark513NormalizedRepresentative M s hroot) := by
  exact remark513NormalizedRepresentative_labelSet M s hroot

/-- Identity on the complete molecule structure, together with pointwise
root-label preservation, is the required Definition-3.3 isomorphism. -/
def remark513NormalizedRepresentativeIso
    (M : LabeledMolecule) (s : ℕ)
    (hroot : M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s) :
    LabeledMoleculeIso M (remark513NormalizedRepresentative M s hroot) where
  dataIso := MoleculeDataIso.refl M.data
  rootLabel_map line hline := by
    change remark513NormalizedLabeling M s hroot line = M.labels line
    exact remark513NormalizedLabeling_apply_root M s hroot line hline

/-- Exact existence statement for the normalized representative used in
Remark 5.13.  The witness keeps the same data, preserves the root-label set,
has an injective natural labeling with full interval image, and lies in the
same Definition-3.3 class. -/
theorem exists_remark513NormalizedRepresentative
    (M : LabeledMolecule) (s : ℕ)
    (hroot : M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s) :
    ∃ normalized : LabeledMolecule,
      normalized.data = M.data ∧
      normalized.labels.rootLabelSet normalized.data.layers = Finset.Icc 1 s ∧
      Remark513NormalizedLabelSet normalized ∧
      Nonempty (LabeledMoleculeIso M normalized) := by
  refine ⟨remark513NormalizedRepresentative M s hroot, rfl,
    remark513NormalizedRepresentative_rootLabelSet M s hroot,
    remark513NormalizedRepresentative_isNormalized M s hroot, ?_⟩
  exact ⟨remark513NormalizedRepresentativeIso M s hroot⟩

end

end Boltzmann.Molecule
