module

public import Boltzmann.Estimates.Section15QuantitativeTreeArtificialRootSelection

/-!
# Section 15 tree, file 10: the layers and counts of `M^{+j}`

Locked source: arXiv:2408.07818v3, Definitions 3.1, 3.18 and 7.1 (printed
pages 25–31 and 62) and the proof of Proposition 6.3, Case 2 (printed page
178).

A chosen line goes through an atom of the top layer and is not a root, so
its original finish value is the physical top layer. Replacing it by the
root sentinel therefore changes nothing below the top: every layer has the
same occurring lines, every layer below the top has the same crossing lines,
and the atoms, bonds and recollision numbers of every layer are literally
those of the original molecule. At the top the crossing lines are the
original roots together with the chosen lines.

Consequences (target A2): `s + |chosen|` roots with the added labels, the
same `ρ'`, `κ + |chosen|`, and the corrected (7.1) grows by exactly
`|chosen|`.

Target A6: the whole PLUS object of Definition 7.3 does not read a finish
value. Its time domain (7.5) reads only atom layers and parent bonds, the
bottom-end times read only start layers, and the link factor, schedule,
presentations and labels read only the incidence and the links. So it is
literally the same object for `M^{+chosen}` and `M` (proof `rfl`).

Nonclaims: no Definition 3.20 clause is assembled here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTreeArtificialRoot

open Classical Boltzmann.Molecule Boltzmann.Estimates.Section15QuantitativeCount
open Boltzmann.Estimates.Section15QuantitativeTreeRemoval

noncomputable section

variable (source : InitialGainMolecule) (chosen : Finset source.molecule.data.incidence.Line)

/-- The chosen lines are non-root lines through atoms of the top layer. -/
def ChosenTopLines : Prop :=
  ∀ line ∈ chosen, ¬ source.molecule.data.layers.IsRootLine line ∧
    source.molecule.data.incidence.LineIntersectsAtomSet
      (source.molecule.data.layers.atomsAt source.molecule.data.layers.bounds.top) line

theorem ArtificialSelection.chosenTopLines (selection : ArtificialSelection source) :
    ChosenTopLines source selection.lines :=
  fun line member => ⟨selection.nonRoot line member, selection.meetsTop line member⟩

variable {source chosen}

/-- A non-root line through a top atom finishes physically at the top. -/
theorem finishLayer_eq_top_of_chosen (chosenTop : ChosenTopLines source chosen)
    {line : source.molecule.data.incidence.Line} (member : line ∈ chosen) :
    source.molecule.data.layers.finishLayer line =
      .physical source.molecule.data.layers.bounds.top := by
  obtain ⟨notRoot, atom, atomMember, on⟩ := chosenTop line member
  have within := (source.molecule.wellFormed.layerWellFormed.atomsWithinLifespans on).2
  rw [(source.molecule.data.layers.mem_atomsAt _ _).mp atomMember] at within
  cases finish : source.molecule.data.layers.finishLayer line with
  | physical last =>
      rw [finish] at within
      change source.molecule.data.layers.bounds.ellHi ≤ last.1 at within
      have upper := AtomLayer.le_upper last
      congr 1
      apply Subtype.ext
      change last.1 = source.molecule.data.layers.bounds.ellHi
      omega
  | rootSentinel => exact absurd finish notRoot

variable (source chosen)

theorem artificial_finishLayer (line : source.molecule.data.incidence.Line) :
    (artificialRoot source chosen).molecule.data.layers.finishLayer line =
      if line ∈ chosen then .rootSentinel else source.molecule.data.layers.finishLayer line :=
  rfl

theorem artificial_isRootLine_iff (line : source.molecule.data.incidence.Line) :
    (artificialRoot source chosen).molecule.data.layers.IsRootLine line ↔
      source.molecule.data.layers.IsRootLine line ∨ line ∈ chosen := by
  unfold LayerData.IsRootLine
  rw [artificial_finishLayer]
  by_cases member : line ∈ chosen
  · rw [ite_eq_left member]
    exact iff_of_true rfl (Or.inr member)
  · rw [ite_eq_right member]
    exact ⟨Or.inl, fun h => h.resolve_right member⟩

variable {source chosen}

theorem artificial_lineOccursAt_iff (chosenTop : ChosenTopLines source chosen)
    (line : source.molecule.data.incidence.Line)
    (layer : AtomLayer source.molecule.data.layers.bounds) :
    (artificialRoot source chosen).molecule.data.layers.LineOccursAt line layer ↔
      source.molecule.data.layers.LineOccursAt line layer := by
  unfold LayerData.LineOccursAt
  apply and_congr_right
  intro _
  rw [artificial_finishLayer]
  by_cases member : line ∈ chosen
  · rw [ite_eq_left member, finishLayer_eq_top_of_chosen chosenTop member]
    exact iff_of_true trivial (AtomLayer.le_upper layer)
  · rw [ite_eq_right member]
    exact Iff.rfl

theorem artificial_lineCrossesAt_iff (chosenTop : ChosenTopLines source chosen)
    (line : source.molecule.data.incidence.Line)
    {layer : AtomLayer source.molecule.data.layers.bounds}
    (notTop : layer ≠ source.molecule.data.layers.bounds.top) :
    (artificialRoot source chosen).molecule.data.layers.LineCrossesAt line layer ↔
      source.molecule.data.layers.LineCrossesAt line layer := by
  unfold LayerData.LineCrossesAt
  apply and_congr_right
  intro _
  rw [artificial_finishLayer]
  by_cases member : line ∈ chosen
  · rw [ite_eq_left member, finishLayer_eq_top_of_chosen chosenTop member]
    refine iff_of_true trivial ?_
    change layer.1 < source.molecule.data.layers.bounds.ellHi
    have upper := AtomLayer.le_upper layer
    have distinct : layer.1 ≠ source.molecule.data.layers.bounds.ellHi := fun equal =>
      notTop (Subtype.ext equal)
    omega
  · rw [ite_eq_right member]
    exact Iff.rfl

theorem artificial_linesOccurringAt (chosenTop : ChosenTopLines source chosen)
    (layer : AtomLayer source.molecule.data.layers.bounds) :
    (artificialRoot source chosen).molecule.data.layers.linesOccurringAt layer =
      source.molecule.data.layers.linesOccurringAt layer := by
  ext line
  rw [LayerData.mem_linesOccurringAt, LayerData.mem_linesOccurringAt]
  exact artificial_lineOccursAt_iff chosenTop line layer

theorem artificial_linesCrossingAt (chosenTop : ChosenTopLines source chosen)
    {layer : AtomLayer source.molecule.data.layers.bounds}
    (notTop : layer ≠ source.molecule.data.layers.bounds.top) :
    (artificialRoot source chosen).molecule.data.layers.linesCrossingAt layer =
      source.molecule.data.layers.linesCrossingAt layer := by
  ext line
  rw [LayerData.mem_linesCrossingAt, LayerData.mem_linesCrossingAt]
  exact artificial_lineCrossesAt_iff chosenTop line notTop

theorem artificial_rootLines :
    (artificialRoot source chosen).molecule.data.layers.rootLines =
      source.molecule.data.layers.rootLines ∪ chosen := by
  ext line
  rw [LayerData.mem_rootLines, artificial_isRootLine_iff, Finset.mem_union,
    LayerData.mem_rootLines]

theorem disjoint_rootLines_chosen (chosenTop : ChosenTopLines source chosen) :
    Disjoint source.molecule.data.layers.rootLines chosen := by
  rw [Finset.disjoint_left]
  intro line root member
  exact (chosenTop line member).1 ((source.molecule.data.layers.mem_rootLines line).mp root)

/-! ## What is literally unchanged -/

theorem artificial_incidence :
    (artificialRoot source chosen).molecule.data.incidence = source.molecule.data.incidence := rfl

theorem artificial_links :
    (artificialRoot source chosen).molecule.data.links = source.molecule.data.links := rfl

theorem artificial_atomLayer :
    (artificialRoot source chosen).molecule.data.layers.atomLayer =
      source.molecule.data.layers.atomLayer := rfl

theorem artificial_startLayer :
    (artificialRoot source chosen).molecule.data.layers.startLayer =
      source.molecule.data.layers.startLayer := rfl

theorem artificial_bounds :
    (artificialRoot source chosen).molecule.data.layers.bounds =
      source.molecule.data.layers.bounds := rfl

theorem artificial_gain_ends :
    (artificialRoot source chosen).gain.ends = source.gain.ends := rfl

theorem artificial_isFull_iff :
    (artificialRoot source chosen).molecule.data.IsFull ↔ source.molecule.data.IsFull := Iff.rfl

/-! ## Counts (target A2) -/

theorem artificial_rootCard (chosenTop : ChosenTopLines source chosen) :
    Boltzmann.HardSphere.Proposition97Blueprint.rootCard (artificialRoot source chosen) =
      Boltzmann.HardSphere.Proposition97Blueprint.rootCard source + chosen.card := by
  unfold Boltzmann.HardSphere.Proposition97Blueprint.rootCard
  rw [LayerData.linesCrossingAt_top_eq_rootLines, LayerData.linesCrossingAt_top_eq_rootLines,
    artificial_rootLines, Finset.card_union_of_disjoint (disjoint_rootLines_chosen chosenTop)]

theorem artificial_rootLabelSet :
    (artificialRoot source chosen).molecule.labels.rootLabelSet
        (artificialRoot source chosen).molecule.data.layers =
      source.molecule.labels.rootLabelSet source.molecule.data.layers ∪
        chosen.image source.molecule.labels := by
  unfold LineLabeling.rootLabelSet
  rw [artificial_rootLines, Finset.image_union]

/-- The explicit root labels of `M^{+chosen}`: the original root labels and
the labels of the chosen lines (no hypothesis needed). -/
def artificialExplicitRoots :
    Boltzmann.HardSphere.Proposition97Qualified.ExplicitRoots (artificialRoot source chosen) where
  labels := source.molecule.labels.rootLabelSet source.molecule.data.layers ∪
    chosen.image source.molecule.labels
  sameSource := artificial_rootLabelSet

theorem artificial_initialSupportParticleNumber :
    (artificialRoot source chosen).initialSupportParticleNumber =
      source.initialSupportParticleNumber :=
  rfl

theorem artificial_layerRecollisionNumber (layer : AtomLayer source.molecule.data.layers.bounds) :
    (artificialRoot source chosen).molecule.layerRecollisionNumber layer =
      source.molecule.layerRecollisionNumber layer :=
  rfl

theorem artificial_layerCrossingNumber (chosenTop : ChosenTopLines source chosen)
    {layer : AtomLayer source.molecule.data.layers.bounds}
    (notTop : layer ≠ source.molecule.data.layers.bounds.top) :
    (artificialRoot source chosen).molecule.layerCrossingNumber layer =
      source.molecule.layerCrossingNumber layer := by
  unfold LabeledMolecule.layerCrossingNumber
  rw [artificial_linesCrossingAt chosenTop notTop]

theorem artificial_layerCrossingNumber_top (chosenTop : ChosenTopLines source chosen) :
    (artificialRoot source chosen).molecule.layerCrossingNumber
        source.molecule.data.layers.bounds.top =
      source.molecule.layerCrossingNumber source.molecule.data.layers.bounds.top + chosen.card :=
  artificial_rootCard chosenTop

theorem artificial_truncationLowerRho (chosenTop : ChosenTopLines source chosen) :
    truncationLowerRho (artificialRoot source chosen) = truncationLowerRho source := by
  unfold truncationLowerRho
  rw [artificial_initialSupportParticleNumber]
  congr 1
  apply Finset.sum_congr rfl
  intro layer member
  rw [artificial_layerCrossingNumber chosenTop (Finset.ne_of_mem_erase member),
    artificial_layerRecollisionNumber]

theorem artificial_truncationTopKappa (chosenTop : ChosenTopLines source chosen) :
    truncationTopKappa (artificialRoot source chosen) = truncationTopKappa source + chosen.card := by
  rw [← card_meetingRoots, ← card_meetingRoots]
  have union : meetingRoots (artificialRoot source chosen) = meetingRoots source ∪ chosen := by
    ext line
    simp only [meetingRoots, Finset.mem_filter, Finset.mem_union]
    rw [artificial_rootLines, Finset.mem_union]
    constructor
    · rintro ⟨root | member, meets⟩
      · exact Or.inl ⟨root, meets⟩
      · exact Or.inr member
    · rintro (⟨root, meets⟩ | member)
      · exact ⟨Or.inl root, meets⟩
      · exact ⟨Or.inr member, (chosenTop line member).2⟩
  rw [union, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro line meeting member
  exact (chosenTop line member).1
    ((source.molecule.data.layers.mem_rootLines line).mp (Finset.mem_filter.mp meeting).1)

theorem artificial_definition71Rho (chosenTop : ChosenTopLines source chosen) :
    (artificialRoot source chosen).definition71Rho = source.definition71Rho + chosen.card := by
  rw [definition71Rho_eq_truncationLowerRho, definition71Rho_eq_truncationLowerRho,
    artificial_truncationLowerRho chosenTop]
  change truncationLowerRho source +
      (artificialRoot source chosen).molecule.layerCrossingNumber
        source.molecule.data.layers.bounds.top +
      ((artificialRoot source chosen).molecule.layerRecollisionNumber
        source.molecule.data.layers.bounds.top).toNat = _
  rw [artificial_layerCrossingNumber_top chosenTop, artificial_layerRecollisionNumber]
  ring

/-- Target A2. -/
theorem artificialRootCounts : ArtificialRootCounts := by
  intro source chosen chosenTop
  exact ⟨artificial_rootCard chosenTop, artificial_rootLabelSet (source := source) (chosen := chosen),
    artificial_truncationLowerRho chosenTop, artificial_truncationTopKappa chosenTop,
    artificial_definition71Rho chosenTop⟩

/-! ## The whole PLUS object (target A6) -/

/-- Target A6: the whole object is literally the same. -/
theorem artificialRootWholePlus : ArtificialRootWholePlus := by
  intro d epsilon tau fA source chosen full lowest boundary
  rfl

end

end Boltzmann.Estimates.Section15QuantitativeTreeArtificialRoot
