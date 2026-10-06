module

public import Boltzmann.Molecule.LayerCutMolecule
public import Boltzmann.Molecule.Connections

/-!
# Exact initial-link incidence and complete support in the temporal cut

The actual named link and line identities preserve membership in each
complete original unordered pair. Existential link incidence is retained
exactly at physical layer one and is absent at every other layer.
At layer one the entire actual linked-line subtype is explicitly
equivalent to the original linked-line subtype, not merely its occurring
part: each original incident link proves that its line really occurs.

Diagonal pairs, shared endpoints and all original link identities remain
unchanged. No forest, matching, representative, or target-WF premise is
introduced and no conclusion is obtained from an aggregate count.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

/-- Membership in each full original link pair is preserved by the actual
finite link and line names of the fully constructed temporal molecule. -/
theorem layerCutInitialLinkData_lineIncident_naming_iff (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (link : data.LayerCutInitialLink layer) (line : data.ExactLayerLine layer) :
    (data.layerCutMoleculeData h layer).links.LineIncident
        (data.layerCutMoleculeData_wellFormed h layer).lineEndWellFormed
        (data.layerCutInitialLinkEquivIdentity layer link)
        (data.layerCutLineEquivIdentity layer line) ↔
      data.links.LineIncident h.lineEndWellFormed link.1 line.1 := by
  change data.layerCutLineEquivIdentity layer line ∈
      (data.layerCutInitialLinkData h layer).linkLines
        (data.layerCutRawIncidence_lineEndWellFormed h layer
          (data.layerCutInitialLinkCount layer))
        (data.layerCutInitialLinkEquivIdentity layer link) ↔ _
  rw [data.layerCutInitialLinkData_linkLines_naming]
  have restricted : line ∈ data.layerCutInitialLinkLinePair h layer link ↔
      data.links.LineIncident h.lineEndWellFormed link.1 line.1 := by
    change _ ↔ line.1 ∈ data.links.linkLines h.lineEndWellFormed link.1
    rw [← data.layerCutInitialLinkLinePair_forget h layer link, Sym2.mem_map]
    constructor
    · intro member
      exact ⟨line, member, rfl⟩
    · rintro ⟨other, member, equal⟩
      have same : other = line := Subtype.ext equal
      simpa only [same] using member
  rw [← restricted]
  erw [Sym2.mem_map]
  constructor
  · rintro ⟨other, member, equal⟩
    have same := (data.layerCutLineEquivIdentity layer).injective equal
    simpa only [same] using member
  · intro member
    exact ⟨line, member, rfl⟩

/-- A named line is initially linked exactly when it originally was and
the selected physical layer is one. Every actual link identity is decoded. -/
theorem layerCutMoleculeData_lineHasInitialLink_naming_iff (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (line : data.ExactLayerLine layer) :
    (data.layerCutMoleculeData h layer).LineHasInitialLink
        (data.layerCutMoleculeData_wellFormed h layer)
        (data.layerCutLineEquivIdentity layer line) ↔
      layer.1 = 1 ∧ data.LineHasInitialLink h line.1 := by
  constructor
  · rintro ⟨namedLink, incident⟩
    obtain ⟨link, rfl⟩ := (data.layerCutInitialLinkEquivIdentity layer).surjective namedLink
    exact ⟨link.2, link.1,
      (data.layerCutInitialLinkData_lineIncident_naming_iff h layer link line).mp incident⟩
  · rintro ⟨one, link, incident⟩
    exact ⟨data.layerCutInitialLinkEquivIdentity layer ⟨link, one⟩,
      (data.layerCutInitialLinkData_lineIncident_naming_iff
        h layer ⟨link, one⟩ line).mpr incident⟩

/-- Off physical layer one, no actual line of the constructed cut is
incident to an initial link; no first-piece zero-link law is asserted. -/
theorem layerCutMoleculeData_not_lineHasInitialLink_of_ne_one (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (notOne : layer.1 ≠ 1)
    (line : (data.layerCutMoleculeData h layer).incidence.Line) :
    ¬ (data.layerCutMoleculeData h layer).LineHasInitialLink
      (data.layerCutMoleculeData_wellFormed h layer) line := by
  obtain ⟨original, rfl⟩ := (data.layerCutLineEquivIdentity layer).surjective line
  intro linked
  exact notOne ((data.layerCutMoleculeData_lineHasInitialLink_naming_iff
    h layer original).mp linked).1

/-- Every originally linked line occurs at physical layer one, proved
from an actual original incident link rather than a coverage assumption. -/
theorem lineHasInitialLink_occursAt_one (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (one : layer.1 = 1)
    {line : data.incidence.Line} (linked : data.LineHasInitialLink h line) :
    line ∈ data.layers.linesOccurringAt layer := by
  obtain ⟨link, incident⟩ := linked
  exact data.layerCutInitialLinkLine_occurs h layer ⟨link, one⟩ line incident

/-- At physical layer one, the complete actual linked-line support is
equivalent to ALL original linked lines, preserving their raw identities. -/
noncomputable def layerCutInitialLinkedLineEquivOfOne (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (one : layer.1 = 1) :
    {line : (data.layerCutMoleculeData h layer).incidence.Line //
      (data.layerCutMoleculeData h layer).LineHasInitialLink
        (data.layerCutMoleculeData_wellFormed h layer) line} ≃
      {line : data.incidence.Line // data.LineHasInitialLink h line} where
  toFun line := ⟨((data.layerCutLineEquivIdentity layer).symm line.1).1, by
    apply ((data.layerCutMoleculeData_lineHasInitialLink_naming_iff
      h layer ((data.layerCutLineEquivIdentity layer).symm line.1)).mp ?_).2
    simpa only [data.layerCutLineEquivIdentity_apply_symm] using line.2⟩
  invFun line := ⟨data.layerCutLineEquivIdentity layer
      ⟨line.1, data.lineHasInitialLink_occursAt_one h layer one line.2⟩, by
    apply (data.layerCutMoleculeData_lineHasInitialLink_naming_iff h layer _).mpr
    exact ⟨one, line.2⟩⟩
  left_inv line := by
    apply Subtype.ext
    exact (data.layerCutLineEquivIdentity layer).apply_symm_apply line.1
  right_inv line := by
    apply Subtype.ext
    change ((data.layerCutLineEquivIdentity layer).symm
      (data.layerCutLineEquivIdentity layer
        ⟨line.1, data.lineHasInitialLink_occursAt_one h layer one line.2⟩)).1 = line.1
    rw [data.layerCutLineEquivIdentity_symm_apply]

/-- The forward support equivalence is the exact original-line decoder. -/
theorem layerCutInitialLinkedLineEquivOfOne_val (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (one : layer.1 = 1)
    (line : {line : (data.layerCutMoleculeData h layer).incidence.Line //
      (data.layerCutMoleculeData h layer).LineHasInitialLink
        (data.layerCutMoleculeData_wellFormed h layer) line}) :
    (data.layerCutInitialLinkedLineEquivOfOne h layer one line).1 =
      ((data.layerCutLineEquivIdentity layer).symm line.1).1 := rfl

/-- The inverse support equivalence names the same original linked line. -/
theorem layerCutInitialLinkedLineEquivOfOne_symm_val (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (one : layer.1 = 1)
    (line : {line : data.incidence.Line // data.LineHasInitialLink h line}) :
    ((data.layerCutInitialLinkedLineEquivOfOne h layer one).symm line).1 =
      data.layerCutLineEquivIdentity layer
        ⟨line.1, data.lineHasInitialLink_occursAt_one h layer one line.2⟩ := rfl

end Boltzmann.Molecule.MoleculeData
