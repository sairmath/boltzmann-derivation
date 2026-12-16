module

public import Boltzmann.Molecule.LayerCutConnections
public import Boltzmann.Molecule.LayerCutLabeledMolecule
public import Boltzmann.Molecule.LayerOccurrenceInterfaces
public import Boltzmann.Molecule.Equation588AdjacentInterface

/-!
# Exact root descent of actual temporal cuts

The actual cut's Definition-5.14 descent into an original literal label
image is equivalent to the original layer's three actual alternatives.
The printed subset premise is proved from full occurrence coverage of the
selected source set, never hidden by a label pullback. For consecutive
layers it is the previous crossing set; at the original bottom it is the
complete initial-link support. Equality remains a separate alternative,
so empty particle lines are not treated as atom intersections.

Source: Definition 3.20(1d), pages 31--32; Definition 5.14 and Remark 5.15,
page 49; and (5.87)--(5.88), pages 57--58, of locked arXiv:2408.07818v3.
This is NOT transfer of ClauseDAt to a singleton cut, whose own bottom
branch has a different meaning at non-bottom original layers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

private theorem cutRootMember_iff (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) (line : M.data.ExactLayerLine layer) :
    M.data.layerCutLineEquivIdentity layer line ∈ (M.layerCut layer).data.layers.rootLines ↔
      line.1 ∈ M.data.layers.linesCrossingAt layer := by
  erw [LayerData.mem_rootLines, M.data.layers.mem_linesCrossingAt]
  exact M.data.layerCutLayerData_isRootLine_naming_iff M.wellFormed layer
    (M.data.layerCutInitialLinkCount layer) line

private theorem cutLabelImageMember_iff (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) (S : Finset M.data.incidence.Line)
    (line : M.data.ExactLayerLine layer) :
    M.data.layerCutLineEquivIdentity layer line ∈
        (M.layerCut layer).labels.linesLabeledBy (S.image M.labels) ↔ line.1 ∈ S := by
  erw [LineLabeling.mem_linesLabeledBy, M.layerCut_labels_naming]
  constructor
  · intro member
    obtain ⟨original, belongs, equal⟩ := Finset.mem_image.mp member
    have same := M.labels.injective equal
    simpa only [same] using belongs
  · intro member
    exact Finset.mem_image.mpr ⟨line.1, member, rfl⟩

/-- Exact descent into an original label image, preserving all three
printed alternatives and the actual subset of occurring source lines. -/
theorem layerCutRootDescendsIntoLabels_image_iff (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) (S : Finset M.data.incidence.Line)
    (supported : S ⊆ M.data.layers.linesOccurringAt layer) :
    Definition514RootDescendsIntoLabels (M.layerCut layer) (S.image M.labels) ↔
      ∀ root ∈ M.data.layers.linesCrossingAt layer,
        M.data.ConnectedToAnotherCrossingLine layer root ∨
          (∃ line ∈ S, M.data.incidence.LinesConnectedVia
            (M.data.layers.atomsAt layer) root line) ∨ root ∈ S := by
  have connection (first second : M.data.ExactLayerLine layer) :
      (M.layerCut layer).data.incidence.LinesConnectedVia
          (M.layerCut layer).data.incidence.atomFinset
          (M.data.layerCutLineEquivIdentity layer first)
          (M.data.layerCutLineEquivIdentity layer second) ↔
        M.data.incidence.LinesConnectedVia (M.data.layers.atomsAt layer) first.1 second.1 := by
    have result := M.data.layerCutLinesConnectedVia_iff M.wellFormed layer first second
    erw [M.data.layerCutLayerData_atomsAt_soleLayer] at result
    exact result
  rw [Definition514RootDescendsIntoLabels, definition514RootDescendsInto_iff_remark515]
  constructor
  · rintro ⟨_, descends⟩ root crossing
    let rootLine : M.data.ExactLayerLine layer :=
      ⟨root, M.data.layers.linesCrossingAt_subset_linesOccurringAt layer crossing⟩
    rcases descends (M.data.layerCutLineEquivIdentity layer rootLine)
      ((cutRootMember_iff M layer rootLine).mpr crossing) with
      ⟨other, otherRoot, different, connected⟩ | ⟨line, member, connected⟩ | member
    · obtain ⟨otherLine, rfl⟩ := (M.data.layerCutLineEquivIdentity layer).surjective other
      refine Or.inl ⟨otherLine.1, (cutRootMember_iff M layer otherLine).mp otherRoot,
        ?_, (connection rootLine otherLine).mp connected⟩
      intro equal
      exact different (congrArg (M.data.layerCutLineEquivIdentity layer) (Subtype.ext equal))
    · obtain ⟨sourceLine, rfl⟩ := (M.data.layerCutLineEquivIdentity layer).surjective line
      exact Or.inr (Or.inl ⟨sourceLine.1,
        (cutLabelImageMember_iff M layer S sourceLine).mp member,
        (connection rootLine sourceLine).mp connected⟩)
    · exact Or.inr (Or.inr ((cutLabelImageMember_iff M layer S rootLine).mp member))
  · intro descends
    refine ⟨?_, ?_⟩
    · rw [M.layerCut_labelSet]
      exact Finset.image_subset_image supported
    · intro root rootMember
      obtain ⟨rootLine, rfl⟩ := (M.data.layerCutLineEquivIdentity layer).surjective root
      rcases descends rootLine.1 ((cutRootMember_iff M layer rootLine).mp rootMember) with
        ⟨other, crossing, different, connected⟩ | ⟨line, member, connected⟩ | member
      · let otherLine : M.data.ExactLayerLine layer :=
          ⟨other, M.data.layers.linesCrossingAt_subset_linesOccurringAt layer crossing⟩
        refine Or.inl ⟨M.data.layerCutLineEquivIdentity layer otherLine,
          (cutRootMember_iff M layer otherLine).mpr crossing, ?_,
          (connection rootLine otherLine).mpr connected⟩
        intro equal
        exact different (congrArg Subtype.val
          ((M.data.layerCutLineEquivIdentity layer).injective equal))
      · let sourceLine : M.data.ExactLayerLine layer := ⟨line, supported member⟩
        exact Or.inr (Or.inl ⟨M.data.layerCutLineEquivIdentity layer sourceLine,
          (cutLabelImageMember_iff M layer S sourceLine).mpr member,
          (connection rootLine sourceLine).mpr connected⟩)
      · exact Or.inr (Or.inr ((cutLabelImageMember_iff M layer S rootLine).mpr member))

/-- At consecutive physical layers, the actual current cut descends into
the literal previous crossing-label image exactly when original (1d) holds. -/
theorem layerCutRootDescendsIntoLabels_previous_iff (M : LabeledMolecule)
    (current previous : AtomLayer M.data.layers.bounds)
    (successor : previous.1 + 1 = current.1) :
    Definition514RootDescendsIntoLabels (M.layerCut current)
        ((M.data.layers.linesCrossingAt previous).image M.labels) ↔
      M.data.Definition320ClauseDAbove current previous := by
  have supported : M.data.layers.linesCrossingAt previous ⊆
      M.data.layers.linesOccurringAt current := by
    intro line crossing
    exact (M.data.layers.mem_linesOccurringAt current line).mpr
      (((M.data.lineCrossesAt_iff_occursAt_and_occursAt_next previous current successor line).mp
        ((M.data.layers.mem_linesCrossingAt previous line).mp crossing)).2)
  rw [layerCutRootDescendsIntoLabels_image_iff M current _ supported]
  exact (and_iff_right successor).symm

/-- The original bottom cut descends into exactly the full original
initial-link label support iff the original bottom clause (1d) holds. -/
theorem layerCutRootDescendsIntoLabels_initial_iff (M : LabeledMolecule) :
    Definition514RootDescendsIntoLabels (M.layerCut M.data.layers.bounds.bottom)
        (initialLinkLabelSet M) ↔ M.data.Definition320ClauseDBottom M.wellFormed := by
  have supported : linesWithInitialLink M ⊆
      M.data.layers.linesOccurringAt M.data.layers.bounds.bottom := by
    intro line member
    obtain ⟨link, incident⟩ := (mem_linesWithInitialLink M line).mp member
    exact M.data.layerCutInitialLinkLine_occurs M.wellFormed M.data.layers.bounds.bottom
      ⟨link, M.wellFormed.initialLinkWellFormed.ellLo_eq_one link⟩ line incident
  change Definition514RootDescendsIntoLabels (M.layerCut M.data.layers.bounds.bottom)
      ((linesWithInitialLink M).image M.labels) ↔ _
  rw [layerCutRootDescendsIntoLabels_image_iff M _ _ supported]
  simp only [mem_linesWithInitialLink, MoleculeData.Definition320ClauseDBottom]

end

end Boltzmann.Molecule
