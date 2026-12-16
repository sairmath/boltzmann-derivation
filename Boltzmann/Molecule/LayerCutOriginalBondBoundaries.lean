module

public import Boltzmann.Molecule.LayerCutMolecule
public import Boltzmann.Molecule.LayerCutRawRelations

/-!
# Actual cut boundary names of an original cross-layer bond

The original parent and child ports give the literal retained and omitted
incidences in each endpoint layer. Definition 8.1(3) therefore makes both
cut copies free nonempty ends. Actual retained side-port naming identifies
their top/bottom status, and the proved unique cut ends select precisely
those same original edge identities.

Source: Definition 3.1(2),(5c), pages 25--27; Definition 3.18, pages 31--32;
the layer merge preceding (5.88), pages 57--58; and the ordinary sub-molecule
rule of Definition 8.1(3), pages 67--68. This is not Definition 8.3's
asymmetric fixed/free operation. No shared-boundary or edge-isomorphism
hypothesis is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- A real crossing bond and a retained original side incidence give an
actual cut end on that same side, with the complete original port witness. -/
theorem layerCutCrossingBond_isEndOnSide (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (edge : data.LayerIncidentEdge layer)
    (crossing : BondCrossesAtomSubmolecule data (data.layers.atomsAt layer) edge.1)
    (atom : {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer})
    (side : Side) (incident : data.incidence.EdgeAtAtomOnSide atom.1 side edge.1) :
    (data.layerCutRawIncidence h layer linkCount).IsEndOnSide side
      (data.layerCutEdgeEquivIdentity layer (Sum.inl edge)) := by
  let raw := data.layerCutRawIncidence h layer linkCount
  have form : raw.edgeForm (data.layerCutEdgeEquivIdentity layer (Sum.inl edge)) =
      .nonemptyEnd .free := by
    rw [data.layerCutRawIncidence_edgeForm_naming, data.layerCutEdgeForm_inl,
      data.layerIncidentEdgeForm_crossing layer edge crossing]
  have targetIncident := (data.layerCutRawIncidence_edgeAtAtomOnSide_naming_iff h layer
    linkCount atom side edge).mpr incident
  obtain ⟨port, _, portSide, portEdge⟩ := (raw.edgeAtAtomOnSide_iff _ _ _).mp targetIncident
  exact (raw.isEndOnSide_iff side _).mpr
    ⟨(raw.mem_endEdges _).mpr (Or.inl form),
      Or.inr ⟨port, (raw.mem_portsOfEdge _ port).mpr portEdge, portSide⟩⟩

/-- The actual top-end selector names the same crossing original edge,
once its actual retained top-side incidence is supplied. -/
theorem layerCutCrossingBond_topEnd_naming (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (edge : data.LayerIncidentEdge layer)
    (crossing : BondCrossesAtomSubmolecule data (data.layers.atomsAt layer) edge.1)
    (atom : {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer})
    (incident : data.incidence.EdgeAtAtomOnSide atom.1 .top edge.1) :
    ((data.layerCutMoleculeData_wellFormed h layer).lineEndWellFormed.topEndOf
      (data.layerCutLineEquivIdentity layer (data.layerIncidentEdgeLine h layer edge))).1 =
        data.layerCutEdgeEquivIdentity layer (Sum.inl edge) := by
  let ends := (data.layerCutMoleculeData_wellFormed h layer).lineEndWellFormed
  exact (ends.existsUnique_topEnd _).unique
    ⟨(ends.topEndOf _).2, ends.lineOfEdge_topEndOf _⟩
    ⟨data.layerCutCrossingBond_isEndOnSide h layer
      (data.layerCutInitialLinkCount layer) edge crossing atom .top incident,
      data.layerCutRawIncidence_lineOfEdge_naming h layer (data.layerCutInitialLinkCount layer)
        (Sum.inl edge)⟩

/-- The actual bottom-end selector analogously retains the very same
crossing edge identity and the true bottom-side port. -/
theorem layerCutCrossingBond_bottomEnd_naming (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (edge : data.LayerIncidentEdge layer)
    (crossing : BondCrossesAtomSubmolecule data (data.layers.atomsAt layer) edge.1)
    (atom : {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer})
    (incident : data.incidence.EdgeAtAtomOnSide atom.1 .bottom edge.1) :
    ((data.layerCutMoleculeData_wellFormed h layer).lineEndWellFormed.bottomEndOf
      (data.layerCutLineEquivIdentity layer (data.layerIncidentEdgeLine h layer edge))).1 =
        data.layerCutEdgeEquivIdentity layer (Sum.inl edge) := by
  let ends := (data.layerCutMoleculeData_wellFormed h layer).lineEndWellFormed
  exact (ends.existsUnique_bottomEnd _).unique
    ⟨(ends.bottomEndOf _).2, ends.lineOfEdge_bottomEndOf _⟩
    ⟨data.layerCutCrossingBond_isEndOnSide h layer
      (data.layerCutInitialLinkCount layer) edge crossing atom .bottom incident,
      data.layerCutRawIncidence_lineOfEdge_naming h layer (data.layerCutInitialLinkCount layer)
        (Sum.inl edge)⟩

/-- The two actual cut copies of any cross-layer original parent bond
are exactly the child-layer top end and parent-layer bottom end. Their
original edge values remain equal, and both induced forms are free ends. -/
theorem layerCutOriginalBond_boundaryNames (data : MoleculeData)
    (h : data.WellFormed) (edge : data.incidence.Edge)
    (parent child : data.incidence.Atom) (via : data.incidence.ParentVia edge parent child)
    (distinctLayers : data.layers.atomLayer child ≠ data.layers.atomLayer parent) :
    ∃ lower : data.LayerIncidentEdge (data.layers.atomLayer child),
      ∃ upper : data.LayerIncidentEdge (data.layers.atomLayer parent),
        lower.1 = edge ∧ upper.1 = edge ∧
        data.layerIncidentEdgeForm (data.layers.atomLayer child) lower = .nonemptyEnd .free ∧
        data.layerIncidentEdgeForm (data.layers.atomLayer parent) upper = .nonemptyEnd .free ∧
        ((data.layerCutMoleculeData_wellFormed h (data.layers.atomLayer child)).lineEndWellFormed.topEndOf
          (data.layerCutLineEquivIdentity (data.layers.atomLayer child)
            (data.layerIncidentEdgeLine h (data.layers.atomLayer child) lower))).1 =
              data.layerCutEdgeEquivIdentity (data.layers.atomLayer child) (Sum.inl lower) ∧
        ((data.layerCutMoleculeData_wellFormed h (data.layers.atomLayer parent)).lineEndWellFormed.bottomEndOf
          (data.layerCutLineEquivIdentity (data.layers.atomLayer parent)
            (data.layerIncidentEdgeLine h (data.layers.atomLayer parent) upper))).1 =
              data.layerCutEdgeEquivIdentity (data.layers.atomLayer parent) (Sum.inl upper) := by
  obtain ⟨bottomPort, topPort, bottomAtom, _, bottomEdge, topAtom, _, topEdge⟩ :=
    data.incidence.exists_ports_of_parentVia via
  have childMem : data.incidence.portAtom topPort ∈ data.layers.atomsAt (data.layers.atomLayer child) := by
    rw [topAtom, data.layers.mem_atomsAt]
  have parentMem : data.incidence.portAtom bottomPort ∈ data.layers.atomsAt (data.layers.atomLayer parent) := by
    rw [bottomAtom, data.layers.mem_atomsAt]
  have parentNotChild : data.incidence.portAtom bottomPort ∉
      data.layers.atomsAt (data.layers.atomLayer child) := by
    rw [bottomAtom, data.layers.mem_atomsAt]
    exact Ne.symm distinctLayers
  have childNotParent : data.incidence.portAtom topPort ∉
      data.layers.atomsAt (data.layers.atomLayer parent) := by
    rw [topAtom, data.layers.mem_atomsAt]
    exact distinctLayers
  let lower : data.LayerIncidentEdge (data.layers.atomLayer child) :=
    ⟨edge, topPort, topEdge, childMem⟩
  let upper : data.LayerIncidentEdge (data.layers.atomLayer parent) :=
    ⟨edge, bottomPort, bottomEdge, parentMem⟩
  have lowerCrossing : BondCrossesAtomSubmolecule data
      (data.layers.atomsAt (data.layers.atomLayer child)) lower.1 :=
    ⟨via.1, ⟨topPort, (data.incidence.mem_portsOfEdge _ _).mpr topEdge, childMem⟩,
      ⟨bottomPort, (data.incidence.mem_portsOfEdge _ _).mpr bottomEdge, parentNotChild⟩⟩
  have upperCrossing : BondCrossesAtomSubmolecule data
      (data.layers.atomsAt (data.layers.atomLayer parent)) upper.1 :=
    ⟨via.1, ⟨bottomPort, (data.incidence.mem_portsOfEdge _ _).mpr bottomEdge, parentMem⟩,
      ⟨topPort, (data.incidence.mem_portsOfEdge _ _).mpr topEdge, childNotParent⟩⟩
  exact ⟨lower, upper, rfl, rfl,
    data.layerIncidentEdgeForm_crossing _ lower lowerCrossing,
    data.layerIncidentEdgeForm_crossing _ upper upperCrossing,
    data.layerCutCrossingBond_topEnd_naming h _ lower lowerCrossing
      ⟨child, (data.layers.mem_atomsAt _ child).mpr rfl⟩ via.2.2,
    data.layerCutCrossingBond_bottomEnd_naming h _ upper upperCrossing
      ⟨parent, (data.layers.mem_atomsAt _ parent).mpr rfl⟩ via.2.1⟩

end
end Boltzmann.Molecule.MoleculeData
