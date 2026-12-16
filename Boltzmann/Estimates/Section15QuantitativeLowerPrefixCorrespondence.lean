module

public import Boltzmann.Estimates.Section15QuantitativeLowerPrefixTransport
public import Boltzmann.Estimates.Section15QuantitativeLowerPrefixLayerCut

/-!
# Section 15, Case 1: every layer cut of `M<ℓ` is isomorphic to that of `M`

Locked source: arXiv:2408.07818v3, Definitions 3.1 and 3.18 (printed pages
25 and 31) and the proof of Proposition 6.3, Case 1 (printed page 178).

For a layer `k` of `M<ℓ` and the original layer `k₀` with the same number,
the restriction maps restrict to equivalences of all literal carriers of the
two layers:
* the atoms of `Mk` and their ports;
* the incident edges and the synthetic empty edges;
* the occurring lines;
* the links at layer one.

Every atom of `Mk₀` and every line occurring there is retained, because
`k₀ < ℓ`. The laws of `LayerCutCorrespondence` hold, so the two actual layer
cuts are isomorphic (`lowerLayerCutIso`). The edge-form law uses Definition
8.1(3)'s induced form: the ports of a retained edge are exactly the images of
its restricted ports.

Nonclaims: no clause of Definition 3.20 is stated here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeLowerPrefix

open Classical Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {input : LowerInput data}

/-! ## Retained ports and edges of one layer -/

/-- A port at an atom below the top lies on an edge of a lower line. -/
theorem lower_of_portAtom_lt (wellFormed : data.WellFormed) (separated : TopSeparated data)
    {port : data.incidence.Port}
    (lt : (data.layers.atomLayer (data.incidence.portAtom port)).1 < data.layers.bounds.ellHi) :
    IsLowerLine data (data.incidence.lineOfEdge (data.incidence.portEdge port)) :=
  (isLowerLine_iff_of_atomOnLine wellFormed separated
    (⟨port, rfl, rfl⟩ : data.incidence.AtomOnLine (data.incidence.portAtom port)
      (data.incidence.lineOfEdge (data.incidence.portEdge port)))).mpr lt

/-- Every port of a retained edge is a retained port. -/
theorem lower_port_of_portEdge (separated : TopSeparated data) (edge : (lowerIncidence wf).Edge)
    {port : data.incidence.Port} (onEdge : data.incidence.portEdge port = lowerEdgeOf wf edge) :
    ∃ restricted : (lowerIncidence wf).Port,
      (lowerIncidence wf).portEdge restricted = edge ∧ lowerPortOf wf restricted = port := by
  have lower : IsLowerLine data (data.incidence.lineOfEdge (data.incidence.portEdge port)) := by
    rw [onEdge]
    exact lowerEdgeOf_lower separated edge
  refine ⟨lowerPortFor wf separated port lower, ?_, lowerPortOf_lowerPortFor _ _ _ _⟩
  apply lowerEdgeOf_injective wf
  rw [lowerEdgeOf_portEdge, lowerPortOf_lowerPortFor, onEdge]

theorem lower_portAtom_mem_iff (layer : AtomLayer (lowerData wf input).layers.bounds)
    (original : AtomLayer data.layers.bounds) (same : layer.1 = original.1)
    (port : (lowerIncidence wf).Port) :
    (lowerData wf input).layers.atomLayer ((lowerIncidence wf).portAtom port) = layer ↔
      data.layers.atomLayer (data.incidence.portAtom (lowerPortOf wf port)) = original := by
  rw [← LayerData.mem_atomsAt, ← LayerData.mem_atomsAt, ← lowerAtomOf_portAtom]
  exact lower_mem_atomsAt_iff _ layer original same

theorem lower_edgeMeets_iff (layer : AtomLayer (lowerData wf input).layers.bounds)
    (original : AtomLayer data.layers.bounds) (same : layer.1 = original.1)
    (edge : (lowerIncidence wf).Edge) :
    EdgeMeetsAtomSubmolecule (lowerData wf input) ((lowerData wf input).layers.atomsAt layer) edge ↔
      EdgeMeetsAtomSubmolecule data (data.layers.atomsAt original) (lowerEdgeOf wf edge) := by
  constructor
  · rintro ⟨port, onEdge, member⟩
    refine ⟨lowerPortOf wf port, ?_, ?_⟩
    · rw [← lowerEdgeOf_portEdge]
      exact congrArg (lowerEdgeOf wf) onEdge
    · rw [← lowerAtomOf_portAtom]
      exact (lower_mem_atomsAt_iff _ layer original same).mp member
  · rintro ⟨port, onEdge, member⟩
    obtain ⟨restricted, restrictedEdge, rfl⟩ := lower_port_of_portEdge input.separated edge onEdge
    refine ⟨restricted, restrictedEdge, ?_⟩
    rw [lower_mem_atomsAt_iff _ layer original same, lowerAtomOf_portAtom]
    exact member

/-- An original edge meeting a layer below the top is a retained edge. -/
theorem lower_edge_surjective (layer : AtomLayer (lowerData wf input).layers.bounds)
    (original : AtomLayer data.layers.bounds) (same : layer.1 = original.1)
    {edge : data.incidence.Edge}
    (meets : EdgeMeetsAtomSubmolecule data (data.layers.atomsAt original) edge) :
    ∃ restricted, lowerEdgeOf wf restricted = edge := by
  obtain ⟨port, onEdge, member⟩ := meets
  have lt : (data.layers.atomLayer (data.incidence.portAtom port)).1 < data.layers.bounds.ellHi := by
    rw [(data.layers.mem_atomsAt _ _).mp member, ← same]
    exact lowerLayer_lt input layer
  have lower := lower_of_portAtom_lt wf input.separated lt
  rw [onEdge] at lower
  exact lowerEdgeOf_surjective wf input.separated edge lower

/-- Definition 8.1(3)'s induced form of a retained edge is the original one. -/
theorem lower_inducedEdgeForm_map (layer : AtomLayer (lowerData wf input).layers.bounds)
    (original : AtomLayer data.layers.bounds) (same : layer.1 = original.1)
    (edge : (lowerIncidence wf).Edge) (form : EdgeForm)
    (specified : AtomSubmoleculeInducedEdgeForm (lowerData wf input)
      ((lowerData wf input).layers.atomsAt layer) edge form) :
    AtomSubmoleculeInducedEdgeForm data (data.layers.atomsAt original) (lowerEdgeOf wf edge) form := by
  cases specified with
  | internalBond internal =>
      apply AtomSubmoleculeInducedEdgeForm.internalBond
      refine ⟨internal.1, ?_⟩
      intro port onEdge
      obtain ⟨restricted, restrictedEdge, rfl⟩ := lower_port_of_portEdge input.separated edge
        ((data.incidence.mem_portsOfEdge _ _).mp onEdge)
      have retained := internal.2 restricted
        (((lowerData wf input).incidence.mem_portsOfEdge _ _).mpr restrictedEdge)
      rw [← lowerAtomOf_portAtom]
      exact (lower_mem_atomsAt_iff _ layer original same).mp retained
  | crossingBond crossing =>
      apply AtomSubmoleculeInducedEdgeForm.crossingBond
      obtain ⟨form, ⟨kept, keptOn, keptMember⟩, ⟨omitted, omittedOn, omittedMember⟩⟩ := crossing
      refine ⟨form, ⟨lowerPortOf wf kept, ?_, ?_⟩, ⟨lowerPortOf wf omitted, ?_, ?_⟩⟩
      · rw [data.incidence.mem_portsOfEdge, ← lowerEdgeOf_portEdge,
          ((lowerData wf input).incidence.mem_portsOfEdge _ _).mp keptOn]
      · rw [← lowerAtomOf_portAtom]
        exact (lower_mem_atomsAt_iff _ layer original same).mp keptMember
      · rw [data.incidence.mem_portsOfEdge, ← lowerEdgeOf_portEdge,
          ((lowerData wf input).incidence.mem_portsOfEdge _ _).mp omittedOn]
      · rw [← lowerAtomOf_portAtom]
        exact fun member => omittedMember ((lower_mem_atomsAt_iff _ layer original same).mpr member)
  | inheritedEnd notBond meets =>
      exact AtomSubmoleculeInducedEdgeForm.inheritedEnd notBond
        ((lower_edgeMeets_iff layer original same edge).mp meets)

/-! ## The layer-local carrier equivalences -/

variable (input)

/-- Occurring lines of one layer. -/
def lowerExactLineEquiv (layer : AtomLayer (lowerData wf input).layers.bounds)
    (original : AtomLayer data.layers.bounds) (same : layer.1 = original.1) :
    (lowerData wf input).ExactLayerLine layer ≃ data.ExactLayerLine original where
  toFun line := ⟨lowerLineOf wf line.1,
    (lower_mem_linesOccurringAt_iff line.1 layer original same).mp line.2⟩
  invFun line := ⟨(lower_line_surjective layer original same
      ((data.layers.mem_linesOccurringAt _ _).mp line.2)).choose,
    (lower_mem_linesOccurringAt_iff _ layer original same).mpr (by
      rw [(lower_line_surjective layer original same
        ((data.layers.mem_linesOccurringAt _ _).mp line.2)).choose_spec]
      exact line.2)⟩
  left_inv line := by
    apply Subtype.ext
    apply lowerLineOf_injective wf
    exact (lower_line_surjective layer original same
      ((data.layers.mem_linesOccurringAt _ _).mp
        ((lower_mem_linesOccurringAt_iff line.1 layer original same).mp line.2))).choose_spec
  right_inv line := Subtype.ext (lower_line_surjective layer original same
    ((data.layers.mem_linesOccurringAt _ _).mp line.2)).choose_spec

@[simp] theorem lowerExactLineEquiv_val (layer : AtomLayer (lowerData wf input).layers.bounds)
    (original : AtomLayer data.layers.bounds) (same : layer.1 = original.1)
    (line : (lowerData wf input).ExactLayerLine layer) :
    (lowerExactLineEquiv input layer original same line).1 = lowerLineOf wf line.1 := rfl

theorem lowerLayerPort_lt (layer : AtomLayer (lowerData wf input).layers.bounds)
    (original : AtomLayer data.layers.bounds) (same : layer.1 = original.1)
    (port : data.LayerPort original) :
    (data.layers.atomLayer (data.incidence.portAtom port.1)).1 < data.layers.bounds.ellHi := by
  rw [port.2, ← same]
  exact lowerLayer_lt input layer

/-- Ports at the atoms of one layer. -/
def lowerLayerPortEquiv (layer : AtomLayer (lowerData wf input).layers.bounds)
    (original : AtomLayer data.layers.bounds) (same : layer.1 = original.1) :
    (lowerData wf input).LayerPort layer ≃ data.LayerPort original where
  toFun port := ⟨lowerPortOf wf port.1, (lower_portAtom_mem_iff layer original same port.1).mp port.2⟩
  invFun port :=
    ⟨lowerPortFor wf input.separated port.1 (lower_of_portAtom_lt wf input.separated
        (lowerLayerPort_lt input layer original same port)),
      (lower_portAtom_mem_iff layer original same _).mpr (by
        rw [lowerPortOf_lowerPortFor]
        exact port.2)⟩
  left_inv port := by
    apply Subtype.ext
    apply lowerPortOf_injective wf
    simp only [lowerPortOf_lowerPortFor]
  right_inv port := by
    apply Subtype.ext
    simp only [lowerPortOf_lowerPortFor]

/-- Edges incident to the atoms of one layer. -/
def lowerIncidentEdgeEquiv (layer : AtomLayer (lowerData wf input).layers.bounds)
    (original : AtomLayer data.layers.bounds) (same : layer.1 = original.1) :
    (lowerData wf input).LayerIncidentEdge layer ≃ data.LayerIncidentEdge original where
  toFun edge := ⟨lowerEdgeOf wf edge.1, (lower_edgeMeets_iff layer original same edge.1).mp edge.2⟩
  invFun edge := ⟨(lower_edge_surjective layer original same edge.2).choose,
    (lower_edgeMeets_iff layer original same _).mpr (by
      rw [(lower_edge_surjective layer original same edge.2).choose_spec]
      exact edge.2)⟩
  left_inv edge := by
    apply Subtype.ext
    apply lowerEdgeOf_injective wf
    exact (lower_edge_surjective layer original same
      ((lower_edgeMeets_iff layer original same edge.1).mp edge.2)).choose_spec
  right_inv edge := Subtype.ext (lower_edge_surjective layer original same edge.2).choose_spec

/-- Lines occurring in one layer without an atom there. -/
def lowerEmptyEdgeEquiv (layer : AtomLayer (lowerData wf input).layers.bounds)
    (original : AtomLayer data.layers.bounds) (same : layer.1 = original.1) :
    (lowerData wf input).LayerEmptyEdge layer ≃ data.LayerEmptyEdge original where
  toFun line := ⟨lowerLineOf wf line.1,
    (lower_isInducedEmptyLineAt_iff line.1 layer original same).mp line.2⟩
  invFun line := ⟨(lower_line_surjective layer original same
      ((data.layers.mem_linesOccurringAt _ _).mp line.2.1)).choose,
    (lower_isInducedEmptyLineAt_iff _ layer original same).mpr (by
      rw [(lower_line_surjective layer original same
        ((data.layers.mem_linesOccurringAt _ _).mp line.2.1)).choose_spec]
      exact line.2)⟩
  left_inv line := by
    apply Subtype.ext
    apply lowerLineOf_injective wf
    exact (lower_line_surjective layer original same
      ((data.layers.mem_linesOccurringAt _ _).mp
        ((lower_isInducedEmptyLineAt_iff line.1 layer original same).mp line.2).1)).choose_spec
  right_inv line := Subtype.ext (lower_line_surjective layer original same
    ((data.layers.mem_linesOccurringAt _ _).mp line.2.1)).choose_spec

/-- The initial links kept by the cut of one layer. -/
def lowerCutLinkEquiv (layer : AtomLayer (lowerData wf input).layers.bounds)
    (original : AtomLayer data.layers.bounds) (same : layer.1 = original.1) :
    (lowerData wf input).LayerCutInitialLink layer ≃ data.LayerCutInitialLink original where
  toFun link := ⟨lowerLinkOf wf link.1, same ▸ link.2⟩
  invFun link := ⟨lowerLinkFor wf input.separated input.below link.1, same.symm ▸ link.2⟩
  left_inv _ := by
    apply Subtype.ext
    apply lowerLinkOf_injective wf
    simp only [lowerLinkOf_lowerLinkFor]
  right_inv _ := by
    apply Subtype.ext
    simp only [lowerLinkOf_lowerLinkFor]

/-! ## The correspondence and the isomorphism of layer cuts -/

/-- The layer-local correspondence between a layer of `M<ℓ` and the original
layer with the same number. -/
def lowerLayerCutCorrespondence (layer : AtomLayer (lowerData wf input).layers.bounds) :
    LayerCutCorrespondence (lowerData wf input) data (lowerData_wellFormed wf input) wf layer
      (originalLayer input layer) where
  sameLayer := rfl
  atomEquiv := lowerAtomInEquiv layer (originalLayer input layer) rfl
  portEquiv := lowerLayerPortEquiv input layer (originalLayer input layer) rfl
  lineEquiv := lowerExactLineEquiv input layer (originalLayer input layer) rfl
  incidentEdgeEquiv := lowerIncidentEdgeEquiv input layer (originalLayer input layer) rfl
  emptyEdgeEquiv := lowerEmptyEdgeEquiv input layer (originalLayer input layer) rfl
  linkEquiv := lowerCutLinkEquiv input layer (originalLayer input layer) rfl
  atomKind_map _ := rfl
  incidentEdgeForm_map edge := by
    apply (data.layerIncidentEdgeForm_eq_iff (originalLayer input layer) _ _).mpr
    exact lower_inducedEdgeForm_map layer (originalLayer input layer) rfl edge.1 _
      ((lowerData wf input).layerIncidentEdgeForm_spec layer edge)
  portEdge_map port := by
    change data.incidence.portEdge (lowerPortOf wf port.1) =
      lowerEdgeOf wf ((lowerIncidence wf).portEdge port.1)
    exact (lowerEdgeOf_portEdge wf port.1).symm
  portAtom_map port := by
    change data.incidence.portAtom (lowerPortOf wf port.1) =
      lowerAtomOf wf ((lowerIncidence wf).portAtom port.1)
    exact (lowerAtomOf_portAtom wf port.1).symm
  portSide_map port := by
    change data.incidence.portSide (lowerPortOf wf port.1) = (lowerIncidence wf).portSide port.1
    rfl
  incidentLine_map edge := (lowerLineOf_lineOfEdge wf edge.1).symm
  emptyLine_map _ := rfl
  crosses_iff line := (lower_lineCrossesAt_iff line.1 layer (originalLayer input layer) rfl).symm
  linkLinePair_map link := by
    apply Sym2.map.injective (fun first second equal => Subtype.ext equal)
      (f := (Subtype.val : data.ExactLayerLine (originalLayer input layer) → data.incidence.Line))
    rw [data.layerCutInitialLinkLinePair_forget, Sym2.map_map]
    change data.links.linkLines wf.lineEndWellFormed (lowerLinkOf wf link.1) =
      Sym2.map (lowerLineOf wf ∘ (Subtype.val :
        (lowerData wf input).ExactLayerLine layer → (lowerIncidence wf).Line))
        ((lowerData wf input).layerCutInitialLinkLinePair (lowerData_wellFormed wf input) layer link)
    rw [← Sym2.map_map, (lowerData wf input).layerCutInitialLinkLinePair_forget]
    exact (lower_linkLines (input := input) wf link.1).symm

/-- Every layer cut of `M<ℓ` is isomorphic to the cut of `M` at the same layer. -/
def lowerLayerCutIso (layer : AtomLayer (lowerData wf input).layers.bounds) :
    MoleculeDataIso ((lowerData wf input).layerCutMoleculeData (lowerData_wellFormed wf input) layer)
      (data.layerCutMoleculeData wf (originalLayer input layer)) :=
  (lowerLayerCutCorrespondence input layer).dataIso

end

end Boltzmann.Estimates.Section15QuantitativeLowerPrefix
