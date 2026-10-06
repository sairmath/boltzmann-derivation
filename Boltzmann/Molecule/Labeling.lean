module

public import Boltzmann.Molecule.Classification
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Particle-line labels and non-root relabeling

This file implements the label layer of paper Definition 3.3.  A molecule's
particle-line identities remain the internal finite carrier `M.Line`; a
`LineLabeling M ι` is separate data embedding those identities into a type of
physical particle labels.  In particular, the canonical `Fin` coordinates of
`M.Line` are not silently identified with the paper's labels.

An embedding represents a molecule whose labels may form a proper subset of
an ambient finite particle set, as in Proposition 5.10.  Exhaustiveness is a
separate predicate.  Only an exhaustive labeling supports the equality
between the ambient particle count and `|M|_p` used for molecule-prescribed
dynamics.

Definition 3.3 keeps the underlying molecule structure fixed and identifies
two labelings exactly when their pointwise assignments on root particle lines
agree.  The resulting relation forgets non-root label assignments but never
forgets which label belongs to which root line.
-/

@[expose] public section

namespace Boltzmann.Molecule

/-- Root particle-line identities, derived from Definition 3.3's finish-layer
condition rather than from labels. -/
abbrev RootLine {M : RawIncidence} (data : LayerData M) :=
  {line : M.Line // data.IsRootLine line}

/-- Non-root particle-line identities. -/
abbrev NonrootLine {M : RawIncidence} (data : LayerData M) :=
  {line : M.Line // ¬ data.IsRootLine line}

@[simp] theorem fintypeCard_line (M : RawIncidence) :
    Fintype.card M.Line = M.particleLineNumber := by
  rw [M.particleLineNumber_eq_lineCount]
  exact Identity.card

@[simp] theorem fintypeCard_rootLine {M : RawIncidence} (data : LayerData M) :
    Fintype.card (RootLine data) = data.rootLineNumber := by
  classical
  simpa [RootLine, LayerData.rootLineNumber, LayerData.rootLines,
    RawIncidence.lineFinset] using
    (Fintype.card_subtype fun line : M.Line => data.IsRootLine line)

@[simp] theorem fintypeCard_nonrootLine {M : RawIncidence}
    (data : LayerData M) :
    Fintype.card (NonrootLine data) = data.nonrootLineNumber := by
  change Fintype.card {line : M.Line // ¬ data.IsRootLine line} =
    data.nonrootLineNumber
  rw [Fintype.card_subtype_compl, fintypeCard_line, fintypeCard_rootLine]
  have hpartition := data.rootLineNumber_add_nonrootLineNumber
  exact (Nat.eq_sub_of_add_eq (by
    simpa [Nat.add_comm] using hpartition)).symm

/-- A faithful assignment of distinct physical labels to particle-line
identities.  Surjectivity onto an ambient label type is deliberately not part
of the structure. -/
structure LineLabeling (M : RawIncidence) (ι : Type*) where
  toEmbedding : M.Line ↪ ι

namespace LineLabeling

instance {M : RawIncidence} {ι : Type*} :
    CoeFun (LineLabeling M ι) fun _ => M.Line → ι :=
  ⟨fun labels => labels.toEmbedding⟩

@[simp] theorem coe_toEmbedding {M : RawIncidence} {ι : Type*}
    (labels : LineLabeling M ι) :
    (labels.toEmbedding : M.Line → ι) = labels :=
  rfl

theorem injective {M : RawIncidence} {ι : Type*}
    (labels : LineLabeling M ι) : Function.Injective labels :=
  labels.toEmbedding.injective

@[ext] theorem ext {M : RawIncidence} {ι : Type*}
    {left right : LineLabeling M ι}
    (h : ∀ line, left line = right line) : left = right := by
  cases left with
  | mk left =>
      cases right with
      | mk right =>
          congr
          ext line
          exact h line

/-- Regard a bijective labeling as an injective labeling. -/
def ofEquiv {M : RawIncidence} {ι : Type*} (labels : M.Line ≃ ι) :
    LineLabeling M ι :=
  ⟨labels.toEmbedding⟩

@[simp] theorem ofEquiv_apply {M : RawIncidence} {ι : Type*}
    (labels : M.Line ≃ ι) (line : M.Line) :
    ofEquiv labels line = labels line :=
  rfl

/-- The finite image representing the paper's overloaded set `p(M)` when it
is used as a set of labels. -/
def labelSet {M : RawIncidence} {ι : Type*} [DecidableEq ι]
    (labels : LineLabeling M ι) : Finset ι :=
  M.lineFinset.image labels

/-- Labels assigned to the root particle lines. -/
def rootLabelSet {M : RawIncidence} {ι : Type*} [DecidableEq ι]
    (labels : LineLabeling M ι) (data : LayerData M) : Finset ι :=
  data.rootLines.image labels

/-- Labels assigned to the non-root particle lines. -/
def nonrootLabelSet {M : RawIncidence} {ι : Type*} [DecidableEq ι]
    (labels : LineLabeling M ι) (data : LayerData M) : Finset ι :=
  data.nonrootLines.image labels

@[simp] theorem mem_labelSet {M : RawIncidence} {ι : Type*} [DecidableEq ι]
    (labels : LineLabeling M ι) (label : ι) :
    label ∈ labels.labelSet ↔ ∃ line : M.Line, labels line = label := by
  simp [labelSet]

@[simp] theorem mem_rootLabelSet {M : RawIncidence} {ι : Type*}
    [DecidableEq ι] (labels : LineLabeling M ι) (data : LayerData M)
    (label : ι) :
    label ∈ labels.rootLabelSet data ↔
      ∃ line : M.Line, data.IsRootLine line ∧ labels line = label := by
  simp [rootLabelSet]

@[simp] theorem mem_nonrootLabelSet {M : RawIncidence} {ι : Type*}
    [DecidableEq ι] (labels : LineLabeling M ι) (data : LayerData M)
    (label : ι) :
    label ∈ labels.nonrootLabelSet data ↔
      ∃ line : M.Line, ¬ data.IsRootLine line ∧ labels line = label := by
  simp [nonrootLabelSet]

@[simp] theorem card_labelSet {M : RawIncidence} {ι : Type*} [DecidableEq ι]
    (labels : LineLabeling M ι) :
    labels.labelSet.card = M.particleLineNumber := by
  calc
    labels.labelSet.card = M.lineFinset.card :=
      Finset.card_image_of_injective M.lineFinset labels.injective
    _ = M.particleLineNumber := rfl

@[simp] theorem card_rootLabelSet {M : RawIncidence} {ι : Type*}
    [DecidableEq ι] (labels : LineLabeling M ι) (data : LayerData M) :
    (labels.rootLabelSet data).card = data.rootLineNumber := by
  calc
    (labels.rootLabelSet data).card = data.rootLines.card :=
      Finset.card_image_of_injective data.rootLines labels.injective
    _ = data.rootLineNumber := rfl

@[simp] theorem card_nonrootLabelSet {M : RawIncidence} {ι : Type*}
    [DecidableEq ι] (labels : LineLabeling M ι) (data : LayerData M) :
    (labels.nonrootLabelSet data).card = data.nonrootLineNumber := by
  calc
    (labels.nonrootLabelSet data).card = data.nonrootLines.card :=
      Finset.card_image_of_injective data.nonrootLines labels.injective
    _ = data.nonrootLineNumber := rfl

theorem disjoint_rootLabelSet_nonrootLabelSet {M : RawIncidence} {ι : Type*}
    [DecidableEq ι] (labels : LineLabeling M ι) (data : LayerData M) :
    Disjoint (labels.rootLabelSet data) (labels.nonrootLabelSet data) := by
  rw [Finset.disjoint_left]
  intro label hroot hnonroot
  obtain ⟨root, hrootLine, hrootLabel⟩ :=
    (labels.mem_rootLabelSet data label).mp hroot
  obtain ⟨nonroot, hnonrootLine, hnonrootLabel⟩ :=
    (labels.mem_nonrootLabelSet data label).mp hnonroot
  have hline : root = nonroot :=
    labels.injective (hrootLabel.trans hnonrootLabel.symm)
  subst nonroot
  exact hnonrootLine hrootLine

theorem rootLabelSet_union_nonrootLabelSet {M : RawIncidence} {ι : Type*}
    [DecidableEq ι] (labels : LineLabeling M ι) (data : LayerData M) :
    labels.rootLabelSet data ∪ labels.nonrootLabelSet data = labels.labelSet := by
  ext label
  constructor
  · intro hlabel
    rcases Finset.mem_union.mp hlabel with hroot | hnonroot
    · obtain ⟨line, _, hline⟩ :=
        (labels.mem_rootLabelSet data label).mp hroot
      exact labels.mem_labelSet label |>.mpr ⟨line, hline⟩
    · obtain ⟨line, _, hline⟩ :=
        (labels.mem_nonrootLabelSet data label).mp hnonroot
      exact labels.mem_labelSet label |>.mpr ⟨line, hline⟩
  · intro hlabel
    obtain ⟨line, hline⟩ := (labels.mem_labelSet label).mp hlabel
    by_cases hroot : data.IsRootLine line
    · exact Finset.mem_union_left _
        ((labels.mem_rootLabelSet data label).mpr ⟨line, hroot, hline⟩)
    · exact Finset.mem_union_right _
        ((labels.mem_nonrootLabelSet data label).mpr ⟨line, hroot, hline⟩)

/-- The label image fills the ambient label type. -/
def Exhaustive {M : RawIncidence} {ι : Type*}
    (labels : LineLabeling M ι) : Prop :=
  Function.Surjective labels

theorem exhaustive_iff_labelSet_eq_univ {M : RawIncidence} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (labels : LineLabeling M ι) :
    labels.Exhaustive ↔ labels.labelSet = Finset.univ := by
  constructor
  · intro hexhaustive
    ext label
    simp only [Finset.mem_univ, iff_true]
    obtain ⟨line, hline⟩ := hexhaustive label
    exact (labels.mem_labelSet label).mpr ⟨line, hline⟩
  · intro hlabelSet label
    have hlabel : label ∈ labels.labelSet := by
      rw [hlabelSet]
      exact Finset.mem_univ label
    obtain ⟨line, hline⟩ := (labels.mem_labelSet label).mp hlabel
    exact ⟨line, hline⟩

/-- An embedded molecule can use no more labels than its finite ambient
particle type supplies. -/
theorem particleLineNumber_le_card {M : RawIncidence} {ι : Type*}
    [Fintype ι] (labels : LineLabeling M ι) :
    M.particleLineNumber ≤ Fintype.card ι := by
  simpa only [fintypeCard_line] using
    Fintype.card_le_of_embedding labels.toEmbedding

/-- Exhaustiveness is the hypothesis that upgrades the cardinal inequality
to the paper's equality between ambient particles and `|M|_p`. -/
theorem particleLineNumber_eq_card_of_exhaustive {M : RawIncidence}
    {ι : Type*} [Fintype ι] (labels : LineLabeling M ι)
    (h : labels.Exhaustive) :
    M.particleLineNumber = Fintype.card ι := by
  have hcard := Fintype.card_congr
    (Equiv.ofBijective labels ⟨labels.injective, h⟩)
  simpa only [fintypeCard_line] using hcard

theorem exhaustive_of_particleLineNumber_eq_card {M : RawIncidence}
    {ι : Type*} [Fintype ι] (labels : LineLabeling M ι)
    (hcard : M.particleLineNumber = Fintype.card ι) :
    labels.Exhaustive := by
  by_contra hnot
  have hlt := Fintype.card_lt_of_injective_not_surjective
    labels labels.injective hnot
  have : M.particleLineNumber < Fintype.card ι := by
    simpa only [fintypeCard_line] using hlt
  exact (Nat.ne_of_lt this) hcard

theorem exhaustive_iff_particleLineNumber_eq_card {M : RawIncidence}
    {ι : Type*} [Fintype ι] (labels : LineLabeling M ι) :
    labels.Exhaustive ↔ M.particleLineNumber = Fintype.card ι :=
  ⟨labels.particleLineNumber_eq_card_of_exhaustive,
    labels.exhaustive_of_particleLineNumber_eq_card⟩

/-- Upgrade an exhaustive embedding to a bijective labeling. -/
noncomputable def equivOfExhaustive {M : RawIncidence} {ι : Type*}
    (labels : LineLabeling M ι) (h : labels.Exhaustive) : M.Line ≃ ι :=
  Equiv.ofBijective labels ⟨labels.injective, h⟩

@[simp] theorem equivOfExhaustive_apply {M : RawIncidence} {ι : Type*}
    (labels : LineLabeling M ι) (h : labels.Exhaustive) (line : M.Line) :
    labels.equivOfExhaustive h line = labels line :=
  rfl

theorem exhaustive_ofEquiv {M : RawIncidence} {ι : Type*}
    (labels : M.Line ≃ ι) : (ofEquiv labels).Exhaustive :=
  labels.surjective

/-- Postcompose physical labels with a permutation of the ambient label
type.  The internal line identities and all molecule structure remain fixed. -/
def postcompose {M : RawIncidence} {ι : Type*} (labels : LineLabeling M ι)
    (σ : Equiv.Perm ι) : LineLabeling M ι :=
  ⟨labels.toEmbedding.trans σ.toEmbedding⟩

@[simp] theorem postcompose_apply {M : RawIncidence} {ι : Type*}
    (labels : LineLabeling M ι) (σ : Equiv.Perm ι) (line : M.Line) :
    labels.postcompose σ line = σ (labels line) :=
  rfl

instance {M : RawIncidence} {ι : Type*} :
    MulAction (Equiv.Perm ι) (LineLabeling M ι) where
  smul σ labels := labels.postcompose σ
  one_smul labels := by
    ext line
    rfl
  mul_smul σ τ labels := by
    ext line
    rfl

@[simp] theorem smul_apply {M : RawIncidence} {ι : Type*}
    (σ : Equiv.Perm ι) (labels : LineLabeling M ι) (line : M.Line) :
    (σ • labels) line = σ (labels line) :=
  rfl

theorem Exhaustive.postcompose {M : RawIncidence} {ι : Type*}
    {labels : LineLabeling M ι} (h : labels.Exhaustive) (σ : Equiv.Perm ι) :
    (labels.postcompose σ).Exhaustive := by
  intro label
  obtain ⟨line, hline⟩ := h (σ.symm label)
  refine ⟨line, ?_⟩
  simp [hline]

end LineLabeling

/-- A normalized full labeling by a finite type with exactly one coordinate
for each internal particle-line identity.  `Fin` is zero-based; a later bridge
may send it to the paper's positive labels by adding one. -/
abbrev NormalizedLineLabeling (M : RawIncidence) :=
  M.Line ≃ Fin M.lineCount

namespace NormalizedLineLabeling

/-- Forget bijectivity while retaining the normalized label assignment. -/
def toLineLabeling {M : RawIncidence} (labels : NormalizedLineLabeling M) :
    LineLabeling M (Fin M.lineCount) :=
  LineLabeling.ofEquiv labels

@[simp] theorem toLineLabeling_apply {M : RawIncidence}
    (labels : NormalizedLineLabeling M) (line : M.Line) :
    labels.toLineLabeling line = labels line :=
  rfl

theorem exhaustive {M : RawIncidence} (labels : NormalizedLineLabeling M) :
    labels.toLineLabeling.Exhaustive :=
  labels.surjective

end NormalizedLineLabeling

namespace LineLabeling

/-- Every embedding into the normalized ambient carrier is automatically
bijective. -/
theorem exhaustive_fin_lineCount {M : RawIncidence}
    (labels : LineLabeling M (Fin M.lineCount)) : labels.Exhaustive := by
  apply labels.exhaustive_of_particleLineNumber_eq_card
  simpa only [Fintype.card_fin] using M.particleLineNumber_eq_lineCount

/-- Upgrade a normalized-carrier embedding to a normalized full labeling. -/
noncomputable def toNormalized {M : RawIncidence}
    (labels : LineLabeling M (Fin M.lineCount)) : NormalizedLineLabeling M :=
  labels.equivOfExhaustive labels.exhaustive_fin_lineCount

@[simp] theorem toNormalized_apply {M : RawIncidence}
    (labels : LineLabeling M (Fin M.lineCount)) (line : M.Line) :
    labels.toNormalized line = labels line :=
  rfl

end LineLabeling

/-- Definition 3.3's equivalence relation on labelings of one fixed molecule
structure: the assignments agree pointwise on every root particle line.
Non-root assignments are ignored. -/
def RootEquivalent {M : RawIncidence} {ι : Type*} (data : LayerData M)
    (left right : LineLabeling M ι) : Prop :=
  ∀ line, data.IsRootLine line → left line = right line

namespace RootEquivalent

protected theorem refl {M : RawIncidence} {ι : Type*} (data : LayerData M)
    (labels : LineLabeling M ι) : RootEquivalent data labels labels := by
  intro line _
  rfl

protected theorem symm {M : RawIncidence} {ι : Type*} {data : LayerData M}
    {left right : LineLabeling M ι} (h : RootEquivalent data left right) :
    RootEquivalent data right left := by
  intro line hroot
  exact (h line hroot).symm

protected theorem trans {M : RawIncidence} {ι : Type*} {data : LayerData M}
    {first second third : LineLabeling M ι}
    (h₁ : RootEquivalent data first second)
    (h₂ : RootEquivalent data second third) :
    RootEquivalent data first third := by
  intro line hroot
  exact (h₁ line hroot).trans (h₂ line hroot)

end RootEquivalent

/-- The named setoid for Definition 3.3.  It is not installed globally because
different layer data on the same raw incidence carrier can have different root
sets. -/
def rootEquivalentSetoid {M : RawIncidence} {ι : Type*} (data : LayerData M) :
    Setoid (LineLabeling M ι) where
  r := RootEquivalent data
  iseqv := ⟨RootEquivalent.refl data, RootEquivalent.symm,
    RootEquivalent.trans⟩

theorem rootEquivalent_iff_rootRestriction_eq {M : RawIncidence} {ι : Type*}
    (data : LayerData M) (left right : LineLabeling M ι) :
    RootEquivalent data left right ↔
      (fun root : RootLine data => left root.1) =
        fun root : RootLine data => right root.1 := by
  constructor
  · intro h
    funext root
    exact h root.1 root.2
  · intro h line hroot
    exact congrFun h ⟨line, hroot⟩

/-- A permutation fixes the already assigned root labels pointwise. -/
def FixesRootLabels {M : RawIncidence} {ι : Type*} (data : LayerData M)
    (labels : LineLabeling M ι) (σ : Equiv.Perm ι) : Prop :=
  ∀ line, data.IsRootLine line → σ (labels line) = labels line

theorem rootEquivalent_postcompose_of_fixesRootLabels {M : RawIncidence}
    {ι : Type*} {data : LayerData M} {labels : LineLabeling M ι}
    {σ : Equiv.Perm ι} (h : FixesRootLabels data labels σ) :
    RootEquivalent data labels (labels.postcompose σ) := by
  intro line hroot
  exact (h line hroot).symm

theorem rootEquivalent_smul_of_fixesRootLabels {M : RawIncidence}
    {ι : Type*} {data : LayerData M} {labels : LineLabeling M ι}
    {σ : Equiv.Perm ι} (h : FixesRootLabels data labels σ) :
    RootEquivalent data labels (σ • labels) :=
  rootEquivalent_postcompose_of_fixesRootLabels h

theorem rootEquivalent_postcompose_iff {M : RawIncidence} {ι : Type*}
    (data : LayerData M) (left right : LineLabeling M ι)
    (σ : Equiv.Perm ι) :
    RootEquivalent data (left.postcompose σ) (right.postcompose σ) ↔
      RootEquivalent data left right := by
  constructor
  · intro h line hroot
    exact σ.injective (h line hroot)
  · intro h line hroot
    exact congrArg σ (h line hroot)

/-- For two exhaustive representatives, the unique ambient permutation
obtained by transporting through their label equivalences. -/
noncomputable def relabelPermutation {M : RawIncidence} {ι : Type*}
    (left right : LineLabeling M ι) (hleft : left.Exhaustive)
    (hright : right.Exhaustive) : Equiv.Perm ι :=
  (left.equivOfExhaustive hleft).symm.trans
    (right.equivOfExhaustive hright)

@[simp] theorem relabelPermutation_apply_label {M : RawIncidence} {ι : Type*}
    (left right : LineLabeling M ι) (hleft : left.Exhaustive)
    (hright : right.Exhaustive) (line : M.Line) :
    relabelPermutation left right hleft hright (left line) = right line := by
  change (right.equivOfExhaustive hright)
      ((left.equivOfExhaustive hleft).symm
        ((left.equivOfExhaustive hleft) line)) = right line
  rw [Equiv.symm_apply_apply]
  rfl

theorem postcompose_relabelPermutation {M : RawIncidence} {ι : Type*}
    (left right : LineLabeling M ι) (hleft : left.Exhaustive)
    (hright : right.Exhaustive) :
    left.postcompose (relabelPermutation left right hleft hright) = right := by
  ext line
  exact relabelPermutation_apply_label left right hleft hright line

/-- On exhaustive labelings, Definition 3.3 equivalence is exactly the orbit
relation for ambient permutations that fix all root labels pointwise. -/
theorem rootEquivalent_iff_exists_fixesRoot_postcompose {M : RawIncidence}
    {ι : Type*} (data : LayerData M) (left right : LineLabeling M ι)
    (hleft : left.Exhaustive) (hright : right.Exhaustive) :
    RootEquivalent data left right ↔
      ∃ σ : Equiv.Perm ι,
        FixesRootLabels data left σ ∧ left.postcompose σ = right := by
  constructor
  · intro hroot
    refine ⟨relabelPermutation left right hleft hright, ?_,
      postcompose_relabelPermutation left right hleft hright⟩
    intro line hline
    rw [relabelPermutation_apply_label]
    exact (hroot line hline).symm
  · rintro ⟨σ, hfix, rfl⟩
    exact rootEquivalent_postcompose_of_fixesRootLabels hfix

end Boltzmann.Molecule
