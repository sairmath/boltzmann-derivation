module

public import Boltzmann.Molecule.Definition320
public import Boltzmann.Molecule.RootDescent

/-!
# Literal-label interface for root descent

Paper Definition 5.14 (printed page 49) states `r(M) ↘ H` for a set of
particle lines.  In the dependent sequence surrounding equation (5.88)
(printed pages 57--58), however, each displayed `H_{k - 1}` is a literal
particle-label set and the paper separately requires `H_{k - 1} ⊆ p(M_k)`.

This file bridges those two carriers without identifying labels with lines.
It pulls a literal label finset back along the injective Definition-3.3 line
labeling, proves the exact image and subtype equivalence when the printed
subset premise holds, and defines the corresponding label-level form of
Definition 5.14.  The subset premise remains an explicit conjunct rather
than being hidden by the pullback implementation.

No dependent sequence, adjacent-layer identification, gluing construction,
quotient equivalence, or equation-(5.88) reconstruction is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

namespace LineLabeling

/-- Particle lines whose literal labels belong to `H`. -/
def linesLabeledBy {M : RawIncidence} {ι : Type*} [DecidableEq ι]
    (labels : LineLabeling M ι) (H : Finset ι) : Finset M.Line :=
  M.lineFinset.filter fun line => labels line ∈ H

@[simp] theorem mem_linesLabeledBy {M : RawIncidence} {ι : Type*}
    [DecidableEq ι] (labels : LineLabeling M ι) (H : Finset ι)
    (line : M.Line) :
    line ∈ labels.linesLabeledBy H ↔ labels line ∈ H := by
  simp [linesLabeledBy]

theorem image_linesLabeledBy {M : RawIncidence} {ι : Type*}
    [DecidableEq ι] (labels : LineLabeling M ι) (H : Finset ι) :
    (labels.linesLabeledBy H).image labels = H ∩ labels.labelSet := by
  ext label
  constructor
  · intro hlabel
    rcases Finset.mem_image.mp hlabel with ⟨line, hline, rfl⟩
    exact Finset.mem_inter.mpr
      ⟨(labels.mem_linesLabeledBy H line).mp hline,
        (labels.mem_labelSet (labels line)).mpr ⟨line, rfl⟩⟩
  · intro hlabel
    rcases Finset.mem_inter.mp hlabel with ⟨hH, hlabels⟩
    rcases (labels.mem_labelSet label).mp hlabels with ⟨line, hline⟩
    apply Finset.mem_image.mpr
    refine ⟨line, ?_, hline⟩
    apply (labels.mem_linesLabeledBy H line).mpr
    simpa [hline] using hH

theorem image_linesLabeledBy_of_subset {M : RawIncidence} {ι : Type*}
    [DecidableEq ι] (labels : LineLabeling M ι) (H : Finset ι)
    (hH : H ⊆ labels.labelSet) :
    (labels.linesLabeledBy H).image labels = H := by
  rw [labels.image_linesLabeledBy H, Finset.inter_eq_left.mpr hH]

theorem linesLabeledBy_mono {M : RawIncidence} {ι : Type*}
    [DecidableEq ι] (labels : LineLabeling M ι) {H K : Finset ι}
    (hHK : H ⊆ K) :
    labels.linesLabeledBy H ⊆ labels.linesLabeledBy K := by
  intro line hline
  exact (labels.mem_linesLabeledBy K line).mpr
    (hHK ((labels.mem_linesLabeledBy H line).mp hline))

@[simp] theorem linesLabeledBy_labelSet {M : RawIncidence} {ι : Type*}
    [DecidableEq ι] (labels : LineLabeling M ι) :
    labels.linesLabeledBy labels.labelSet = M.lineFinset := by
  ext line
  simp [labels.mem_labelSet]

@[simp] theorem linesLabeledBy_rootLabelSet {M : RawIncidence} {ι : Type*}
    [DecidableEq ι] (labels : LineLabeling M ι) (data : LayerData M) :
    labels.linesLabeledBy (labels.rootLabelSet data) = data.rootLines := by
  ext line
  constructor
  · intro hline
    have hlabel := (labels.mem_linesLabeledBy
      (labels.rootLabelSet data) line).mp hline
    rcases (labels.mem_rootLabelSet data (labels line)).mp hlabel with
      ⟨root, hroot, heq⟩
    have : root = line := labels.injective heq
    simpa [this] using hroot
  · intro hline
    apply (labels.mem_linesLabeledBy (labels.rootLabelSet data) line).mpr
    have hroot : data.IsRootLine line := by
      simpa [LayerData.rootLines] using hline
    exact (labels.mem_rootLabelSet data (labels line)).mpr
      ⟨line, hroot, rfl⟩

/-- The implementation pullback and the literal labels in `H` have
equivalent subtype carriers under the printed premise `H ⊆ p(M)`. -/
noncomputable def linesLabeledByEquiv {M : RawIncidence} {ι : Type*}
    [DecidableEq ι] (labels : LineLabeling M ι) (H : Finset ι)
    (hH : H ⊆ labels.labelSet) :
    {line : M.Line // line ∈ labels.linesLabeledBy H} ≃
      {label : ι // label ∈ H} :=
  Equiv.ofBijective
    (fun line =>
      ⟨labels line.1, (labels.mem_linesLabeledBy H line.1).mp line.2⟩)
    ⟨by
      intro first second heq
      apply Subtype.ext
      exact labels.injective (congrArg Subtype.val heq),
    by
      intro label
      have hlabelSet : label.1 ∈ labels.labelSet := hH label.2
      rcases (labels.mem_labelSet label.1).mp hlabelSet with ⟨line, hline⟩
      let source : {line : M.Line // line ∈ labels.linesLabeledBy H} :=
        ⟨line, (labels.mem_linesLabeledBy H line).mpr (hline ▸ label.2)⟩
      refine ⟨source, ?_⟩
      apply Subtype.ext
      exact hline⟩

@[simp] theorem linesLabeledByEquiv_apply {M : RawIncidence} {ι : Type*}
    [DecidableEq ι] (labels : LineLabeling M ι) (H : Finset ι)
    (hH : H ⊆ labels.labelSet)
    (line : {line : M.Line // line ∈ labels.linesLabeledBy H}) :
    (labels.linesLabeledByEquiv H hH line).1 = labels line.1 :=
  rfl

theorem linesLabeledByEquiv_symm_label {M : RawIncidence} {ι : Type*}
    [DecidableEq ι] (labels : LineLabeling M ι) (H : Finset ι)
    (hH : H ⊆ labels.labelSet) (label : {label : ι // label ∈ H}) :
    labels ((labels.linesLabeledByEquiv H hH).symm label).1 = label.1 := by
  have h := congrArg Subtype.val
    ((labels.linesLabeledByEquiv H hH).apply_symm_apply label)
  exact h

theorem card_linesLabeledBy_of_subset {M : RawIncidence} {ι : Type*}
    [DecidableEq ι] (labels : LineLabeling M ι) (H : Finset ι)
    (hH : H ⊆ labels.labelSet) :
    (labels.linesLabeledBy H).card = H.card := by
  calc
    (labels.linesLabeledBy H).card =
        ((labels.linesLabeledBy H).image labels).card :=
      (Finset.card_image_of_injective
        (labels.linesLabeledBy H) labels.injective).symm
    _ = H.card := congrArg Finset.card
      (labels.image_linesLabeledBy_of_subset H hH)

end LineLabeling

/-- Label-level form of Definition 5.14, retaining the printed premise
`H ⊆ p(M)` explicitly. -/
def Definition514RootDescendsIntoLabels
    (M : LabeledMolecule) (H : Finset ℕ) : Prop :=
  H ⊆ M.labels.labelSet ∧
    Definition514RootDescendsInto M.data (M.labels.linesLabeledBy H)

theorem definition514RootDescendsIntoLabels_iff
    (M : LabeledMolecule) (H : Finset ℕ) :
    Definition514RootDescendsIntoLabels M H ↔
      H ⊆ M.labels.labelSet ∧
        Definition514RootDescendsInto M.data
          (M.labels.linesLabeledBy H) := by
  rfl

theorem definition514RootDescendsIntoLabels_mono
    (M : LabeledMolecule) {H K : Finset ℕ}
    (hHK : H ⊆ K) (hK : K ⊆ M.labels.labelSet)
    (h : Definition514RootDescendsIntoLabels M H) :
    Definition514RootDescendsIntoLabels M K := by
  exact ⟨hK, definition514RootDescendsInto_mono M.data
    (M.labels.linesLabeledBy_mono hHK) h.2⟩

/-- Every root descends into the complete literal set of root labels, with
the equality alternative covering atom-free root lines. -/
theorem definition514RootDescendsIntoLabels_rootLabelSet
    (M : LabeledMolecule) :
    Definition514RootDescendsIntoLabels M
      (M.labels.rootLabelSet M.data.layers) := by
  constructor
  · intro label hlabel
    rcases (M.labels.mem_rootLabelSet M.data.layers label).mp hlabel with
      ⟨line, _hroot, hline⟩
    exact (M.labels.mem_labelSet label).mpr ⟨line, hline⟩
  · rw [M.labels.linesLabeledBy_rootLabelSet M.data.layers]
    intro root hroot
    exact definition514RootDescendsInto_at_of_mem
      M.data M.data.layers.rootLines hroot

end

end Boltzmann.Molecule
