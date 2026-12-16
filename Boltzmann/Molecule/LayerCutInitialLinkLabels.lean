module

public import Boltzmann.Molecule.LayerCutInitialLinkIncidence
public import Boltzmann.Molecule.LayerCutLabeledMolecule
public import Boltzmann.Molecule.Equation588AdjacentInterface

/-!
# Complete original initial-link label support in actual temporal cuts

Every actual cut line is decoded through the full occurring-line
equivalence. Initial-link incidence and physical labels then identify the
entire support, not an arbitrarily chosen endpoint or a cardinality.
At physical layer one, every original linked line really occurs, as
proved from an actual original incident link. The original bottom cut
therefore retains the complete initial-link label set without a global
lowest-layer-one premise: each support witness supplies that equality.

Source: Definitions 3.1(3) and 3.19, printed pages 25--26 and 31, and
the literal initial-link support H_0 in (5.87)--(5.88), pages 57--58,
of locked arXiv:2408.07818v3. No forest, F qualification, endpoint
distinctness, or absence of original first-piece links is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

/-- A label lies in the complete actual cut initial-link support exactly
at physical layer one and when it belongs to the original support. -/
theorem layerCut_mem_initialLinkLabelSet_iff (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) (label : ℕ) :
    label ∈ initialLinkLabelSet (M.layerCut layer) ↔
      layer.1 = 1 ∧ label ∈ initialLinkLabelSet M := by
  constructor
  · intro member
    obtain ⟨named, linked, labelEq⟩ := (mem_initialLinkLabelSet (M.layerCut layer) label).mp member
    obtain ⟨original, rfl⟩ := (M.data.layerCutLineEquivIdentity layer).surjective named
    have linkedOriginal := (M.data.layerCutMoleculeData_lineHasInitialLink_naming_iff
      M.wellFormed layer original).mp linked
    refine ⟨linkedOriginal.1, (mem_initialLinkLabelSet M label).mpr
      ⟨original.1, linkedOriginal.2, ?_⟩⟩
    rwa [M.layerCut_labels_naming] at labelEq
  · rintro ⟨one, member⟩
    obtain ⟨line, linked, labelEq⟩ := (mem_initialLinkLabelSet M label).mp member
    let original : M.data.ExactLayerLine layer :=
      ⟨line, M.data.lineHasInitialLink_occursAt_one M.wellFormed layer one linked⟩
    apply (mem_initialLinkLabelSet (M.layerCut layer) label).mpr
    refine ⟨M.data.layerCutLineEquivIdentity layer original,
      (M.data.layerCutMoleculeData_lineHasInitialLink_naming_iff
        M.wellFormed layer original).mpr ⟨one, linked⟩, ?_⟩
    rw [M.layerCut_labels_naming]
    exact labelEq

/-- The full finite label set is retained at physical layer one and empty
elsewhere. No zero-link claim is made about the original first piece. -/
theorem layerCut_initialLinkLabelSet (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) :
    initialLinkLabelSet (M.layerCut layer) =
      if layer.1 = 1 then initialLinkLabelSet M else ∅ := by
  ext label
  rw [layerCut_mem_initialLinkLabelSet_iff]
  by_cases one : layer.1 = 1 <;> simp [one]

/-- The actual original-bottom cut preserves ALL original initial-link
labels, including the vacuous case where the original lowest layer is not one. -/
theorem layerCut_initialLinkLabelSet_bottom (M : LabeledMolecule) :
    initialLinkLabelSet (M.layerCut M.data.layers.bounds.bottom) =
      initialLinkLabelSet M := by
  ext label
  rw [layerCut_mem_initialLinkLabelSet_iff]
  constructor
  · exact And.right
  · intro member
    obtain ⟨line, ⟨link, _⟩, _⟩ := (mem_initialLinkLabelSet M label).mp member
    exact ⟨M.wellFormed.initialLinkWellFormed.ellLo_eq_one link, member⟩

/-- Every cut away from the original bottom has empty actual initial-link
label support. The contradiction uses an actual original incident link. -/
theorem layerCut_initialLinkLabelSet_of_ne_bottom (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) (notBottom : layer ≠ M.data.layers.bounds.bottom) :
    initialLinkLabelSet (M.layerCut layer) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro label member
  obtain ⟨one, originalMember⟩ :=
    (layerCut_mem_initialLinkLabelSet_iff M layer label).mp member
  obtain ⟨line, ⟨link, _⟩, _⟩ := (mem_initialLinkLabelSet M label).mp originalMember
  apply notBottom
  apply Subtype.ext
  exact one.trans (M.wellFormed.initialLinkWellFormed.ellLo_eq_one link).symm

end Boltzmann.Molecule
