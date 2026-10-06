module

public import Boltzmann.Molecule.LayerCutEdgeCarriers

/-!
# Exact forms of literal temporal layer edges

The retained form is the unique original atom-submolecule form from
Definition 8.1(3), with an explicit iff certificate. This is NOT the
asymmetric free/fixed operation of Definition 8.3. Inherited ends keep
their original status; new boundary ends are free. The actual induced
empty-line branch has emptyEnd form. No cut molecule or path is assumed.
-/

@[expose] public section

/-!
Source: Definition 3.1, pages 25--27; Definitions 3.18--3.20, pages 31--32;
and the layer merge preceding (5.88), pages 57--58 with Figure 11, of the
locked arXiv:2408.07818v3 paper. Retained edge forms additionally use the
ordinary sub-molecule rule in Definition 8.1(3), pages 67--68, not the
separate asymmetric operation of Definition 8.3. Full reverse coverage
and a standalone well-formed temporal layer molecule remain unproved.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- The unique source-determined induced form of the actual retained edge. -/
def layerIncidentEdgeForm (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (edge : data.LayerIncidentEdge layer) :
    EdgeForm :=
  Classical.choose (atomSubmoleculeInducedEdgeForm_existsUnique
    (data.layers.atomsAt layer) edge.1 edge.2).exists

/-- The chosen form satisfies the COMPLETE original retained-incidence specification. -/
theorem layerIncidentEdgeForm_spec (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (edge : data.LayerIncidentEdge layer) :
    AtomSubmoleculeInducedEdgeForm data (data.layers.atomsAt layer) edge.1
      (data.layerIncidentEdgeForm layer edge) :=
  Classical.choose_spec (atomSubmoleculeInducedEdgeForm_existsUnique
    (data.layers.atomsAt layer) edge.1 edge.2).exists

/-- Explicit equivalence with the original source specification, not an assumed form. -/
theorem layerIncidentEdgeForm_eq_iff (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (edge : data.LayerIncidentEdge layer)
    (form : EdgeForm) :
    data.layerIncidentEdgeForm layer edge = form ↔
      AtomSubmoleculeInducedEdgeForm data (data.layers.atomsAt layer) edge.1 form := by
  constructor
  · intro equal
    rw [← equal]
    exact data.layerIncidentEdgeForm_spec layer edge
  · intro specified
    exact (data.layerIncidentEdgeForm_spec layer edge).unique specified

/-- Actual internal bonds retain their bond form. -/
theorem layerIncidentEdgeForm_internal (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (edge : data.LayerIncidentEdge layer)
    (internal : BondInternalToAtomSubmolecule data (data.layers.atomsAt layer) edge.1) :
    data.layerIncidentEdgeForm layer edge = .bond :=
  (data.layerIncidentEdgeForm_eq_iff layer edge .bond).mpr (.internalBond internal)

/-- A bond with an actual retained and omitted incidence becomes a FREE nonempty end. -/
theorem layerIncidentEdgeForm_crossing (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (edge : data.LayerIncidentEdge layer)
    (crossing : BondCrossesAtomSubmolecule data (data.layers.atomsAt layer) edge.1) :
    data.layerIncidentEdgeForm layer edge = .nonemptyEnd .free :=
  (data.layerIncidentEdgeForm_eq_iff layer edge (.nonemptyEnd .free)).mpr
    (.crossingBond crossing)

/-- An actual inherited nonbond end retains its original free/fixed status. -/
theorem layerIncidentEdgeForm_inherited (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (edge : data.LayerIncidentEdge layer)
    (notBond : data.incidence.edgeForm edge.1 ≠ .bond) :
    data.layerIncidentEdgeForm layer edge = data.incidence.edgeForm edge.1 :=
  (data.layerIncidentEdgeForm_eq_iff layer edge _).mpr
    (.inheritedEnd notBond edge.2)

/-- A retained edge cannot acquire emptyEnd form: its actual incidence is retained. -/
theorem layerIncidentEdgeForm_ne_emptyEnd (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (edge : data.LayerIncidentEdge layer) :
    data.layerIncidentEdgeForm layer edge ≠ .emptyEnd := by
  have excludes : ∀ form,
      AtomSubmoleculeInducedEdgeForm data (data.layers.atomsAt layer) edge.1 form →
      form ≠ .emptyEnd := by
    intro form specified
    cases specified with
    | internalBond _ => simp
    | crossingBond _ => simp
    | inheritedEnd _ meets =>
        intro emptyForm
        exact (emptyEnd_not_edgeMeetsAtomSubmolecule h
          (data.layers.atomsAt layer) edge.1 emptyForm) meets
  exact excludes _ (data.layerIncidentEdgeForm_spec layer edge)

/-- Complete two-branch form assignment; empty slots are free by the original convention. -/
def layerCutEdgeForm (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) : data.LayerCutEdge layer → EdgeForm
  | .inl edge => data.layerIncidentEdgeForm layer edge
  | .inr _ => .emptyEnd

@[simp] theorem layerCutEdgeForm_inl (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (edge : data.LayerIncidentEdge layer) :
    data.layerCutEdgeForm layer (.inl edge) =
      data.layerIncidentEdgeForm layer edge := rfl

@[simp] theorem layerCutEdgeForm_inr (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (line : data.LayerEmptyEdge layer) :
    data.layerCutEdgeForm layer (.inr line) = .emptyEnd := rfl

/-- Exactly the synthetic branch, and no retained original edge, has emptyEnd form. -/
theorem layerCutEdgeForm_eq_emptyEnd_iff (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (edge : data.LayerCutEdge layer) :
    data.layerCutEdgeForm layer edge = .emptyEnd ↔
      ∃ line : data.LayerEmptyEdge layer, edge = Sum.inr line := by
  cases edge with
  | inl retained =>
      simp only [layerCutEdgeForm_inl, Sum.inl_ne_inr, exists_false, iff_false]
      exact data.layerIncidentEdgeForm_ne_emptyEnd h layer retained
  | inr line =>
      exact ⟨fun _ => ⟨line, rfl⟩, fun _ => rfl⟩

/-- Every retained edge has an actual retained layer port, not only a positive count. -/
theorem layerPortCutEdge_exists_at_retained (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (edge : data.LayerIncidentEdge layer) :
    ∃ port : data.LayerPort layer, data.layerPortCutEdge layer port = Sum.inl edge := by
  rcases edge.2 with ⟨port, hedge, hatom⟩
  refine ⟨⟨port, (data.layers.mem_atomsAt layer _).mp hatom⟩, ?_⟩
  exact (data.layerPortCutEdge_eq_inl_iff layer _ edge).mpr hedge

/-- The full edge carrier has zero actual retained ports exactly at its empty-end branch. -/
theorem layerCutEdge_no_ports_iff_emptyEnd (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (edge : data.LayerCutEdge layer) :
    (¬ ∃ port : data.LayerPort layer, data.layerPortCutEdge layer port = edge) ↔
      data.layerCutEdgeForm layer edge = .emptyEnd := by
  cases edge with
  | inl retained =>
      constructor
      · intro noPorts
        exact False.elim (noPorts (data.layerPortCutEdge_exists_at_retained layer retained))
      · intro emptyForm
        exact False.elim (data.layerIncidentEdgeForm_ne_emptyEnd h layer retained emptyForm)
  | inr line =>
      constructor
      · intro _
        rfl
      · intro _ port
        rcases port with ⟨port, impossible⟩
        exact data.layerPortCutEdge_ne_inr layer port line impossible

end

end Boltzmann.Molecule.MoleculeData
