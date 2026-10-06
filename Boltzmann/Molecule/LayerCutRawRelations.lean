module

public import Boltzmann.Molecule.LayerCutRawIncidence

/-!
# Exact local relations in the finitely named temporal-layer incidence

Actual retained port witnesses are preserved and reflected by the fixed
finite naming. Seriality additionally retains equality of the actual
original line owners. An original parent bond whose two actual endpoints
are in this layer has every original port retained, by its original
side-port uniqueness, so its actual induced form is still bond.

The complete source induced-form specification proves the converse bond
identification. No target path, target well-formedness, target endpoint,
layer completion, or desired relation bridge is assumed. The raw initial
link count remains an arbitrary supplied natural number throughout.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- Named incidence at an actual layer atom and retained original edge
is exactly the original incidence, with the actual port witness in both directions. -/
theorem layerCutRawIncidence_edgeAtAtomOnSide_naming_iff (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (atom : {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer})
    (side : Side) (edge : data.LayerIncidentEdge layer) :
    (data.layerCutRawIncidence h layer linkCount).EdgeAtAtomOnSide
        (data.layerCutAtomEquivIdentity layer atom) side
        (data.layerCutEdgeEquivIdentity layer (Sum.inl edge)) ↔
      data.incidence.EdgeAtAtomOnSide atom.1 side edge.1 := by
  rw [RawIncidence.edgeAtAtomOnSide_iff, RawIncidence.edgeAtAtomOnSide_iff]
  constructor
  · rintro ⟨rawPort, atomEq, sideEq, edgeEq⟩
    obtain ⟨port, rfl⟩ := (data.layerCutPortEquivIdentity layer).surjective rawPort
    rw [data.layerCutRawIncidence_portAtom_naming] at atomEq
    rw [data.layerCutRawIncidence_portSide_naming] at sideEq
    rw [data.layerCutRawIncidence_portEdge_naming] at edgeEq
    refine ⟨port.1, ?_, sideEq, ?_⟩
    · exact congrArg Subtype.val ((data.layerCutAtomEquivIdentity layer).injective atomEq)
    · exact (data.layerPortCutEdge_eq_inl_iff layer port edge).mp
        ((data.layerCutEdgeEquivIdentity layer).injective edgeEq)
  · rintro ⟨port, atomEq, sideEq, edgeEq⟩
    have retained : data.layers.atomLayer (data.incidence.portAtom port) = layer := by
      rw [atomEq]
      exact (data.layers.mem_atomsAt layer atom.1).mp atom.2
    let layerPort : data.LayerPort layer := ⟨port, retained⟩
    refine ⟨data.layerCutPortEquivIdentity layer layerPort, ?_, ?_, ?_⟩
    · rw [data.layerCutRawIncidence_portAtom_naming]
      apply congrArg (data.layerCutAtomEquivIdentity layer)
      exact Subtype.ext atomEq
    · simpa only [data.layerCutRawIncidence_portSide_naming] using sideEq
    · rw [data.layerCutRawIncidence_portEdge_naming]
      apply congrArg (data.layerCutEdgeEquivIdentity layer)
      exact (data.layerPortCutEdge_eq_inl_iff layer layerPort edge).mpr edgeEq

/-- Equality of the named owners of retained edges is exactly equality
of their actual original line identities, not equality of assigned labels. -/
theorem layerCutRawIncidence_lineOfEdge_eq_naming_iff (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (first second : data.LayerIncidentEdge layer) :
    (data.layerCutRawIncidence h layer linkCount).lineOfEdge
        (data.layerCutEdgeEquivIdentity layer (Sum.inl first)) =
      (data.layerCutRawIncidence h layer linkCount).lineOfEdge
        (data.layerCutEdgeEquivIdentity layer (Sum.inl second)) ↔
      data.incidence.lineOfEdge first.1 = data.incidence.lineOfEdge second.1 := by
  rw [data.layerCutRawIncidence_lineOfEdge_naming,
    data.layerCutRawIncidence_lineOfEdge_naming]
  constructor
  · intro equal
    exact congrArg Subtype.val ((data.layerCutLineEquivIdentity layer).injective equal)
  · intro equal
    apply congrArg (data.layerCutLineEquivIdentity layer)
    exact Subtype.ext equal

/-- Named seriality at an actual layer atom preserves and reflects both
actual side incidences and equality of the actual original line owners. -/
theorem layerCutRawIncidence_serialAt_naming_iff (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (atom : {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer})
    (lower upper : data.LayerIncidentEdge layer) :
    (data.layerCutRawIncidence h layer linkCount).SerialAt
        (data.layerCutAtomEquivIdentity layer atom)
        (data.layerCutEdgeEquivIdentity layer (Sum.inl lower))
        (data.layerCutEdgeEquivIdentity layer (Sum.inl upper)) ↔
      data.incidence.SerialAt atom.1 lower.1 upper.1 := by
  rw [RawIncidence.serialAt_iff, RawIncidence.serialAt_iff,
    data.layerCutRawIncidence_edgeAtAtomOnSide_naming_iff,
    data.layerCutRawIncidence_edgeAtAtomOnSide_naming_iff,
    data.layerCutRawIncidence_lineOfEdge_eq_naming_iff]

/-- The actual induced form is bond exactly when the original edge is
an internal bond; the source specification is analyzed with its index generalized. -/
theorem layerIncidentEdgeForm_eq_bond_iff_internal (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (edge : data.LayerIncidentEdge layer) :
    data.layerIncidentEdgeForm layer edge = .bond ↔
      BondInternalToAtomSubmolecule data (data.layers.atomsAt layer) edge.1 := by
  constructor
  · intro bond
    have internalOfSpec : ∀ form,
        AtomSubmoleculeInducedEdgeForm data (data.layers.atomsAt layer) edge.1 form →
        form = .bond →
          BondInternalToAtomSubmolecule data (data.layers.atomsAt layer) edge.1 := by
      intro form specified equal
      cases specified with
      | internalBond internal => exact internal
      | crossingBond _ => exact False.elim (EdgeForm.noConfusion equal)
      | inheritedEnd notBond _ => exact False.elim (notBond equal)
    exact internalOfSpec _ (data.layerIncidentEdgeForm_spec layer edge) bond
  · exact data.layerIncidentEdgeForm_internal layer edge

/-- Every original port of a parent bond stays in the layer when both
actual endpoint atoms do. Original side-port uniqueness exhausts all ports. -/
theorem bondInternalToLayer_of_parentVia (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (edge : data.incidence.Edge)
    (parent child : {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer})
    (parentVia : data.incidence.ParentVia edge parent.1 child.1) :
    BondInternalToAtomSubmolecule data (data.layers.atomsAt layer) edge := by
  refine ⟨parentVia.1, ?_⟩
  intro port member
  have edgeEq := (data.incidence.mem_portsOfEdge edge port).mp member
  have incidence : data.incidence.EdgeAtAtomOnSide (data.incidence.portAtom port)
      (data.incidence.portSide port) edge :=
    (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, rfl, edgeEq⟩
  cases sideEq : data.incidence.portSide port with
  | bottom =>
      rw [sideEq] at incidence
      have atomEq := h.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
        incidence parentVia.2.1
      simpa only [atomEq] using parent.2
  | top =>
      rw [sideEq] at incidence
      have atomEq := h.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
        incidence parentVia.2.2
      simpa only [atomEq] using child.2

/-- An actual retained bond witnesses a named parent step exactly when
that very original edge witnesses the original parent step between these layer atoms. -/
theorem layerCutRawIncidence_parentVia_naming_iff (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (edge : data.LayerIncidentEdge layer)
    (parent child : {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer}) :
    (data.layerCutRawIncidence h layer linkCount).ParentVia
        (data.layerCutEdgeEquivIdentity layer (Sum.inl edge))
        (data.layerCutAtomEquivIdentity layer parent)
        (data.layerCutAtomEquivIdentity layer child) ↔
      data.incidence.ParentVia edge.1 parent.1 child.1 := by
  rw [RawIncidence.parentVia_iff, data.layerCutRawIncidence_edgeForm_naming,
    data.layerCutEdgeForm_inl,
    data.layerCutRawIncidence_edgeAtAtomOnSide_naming_iff,
    data.layerCutRawIncidence_edgeAtAtomOnSide_naming_iff]
  constructor
  · rintro ⟨bond, atParent, atChild⟩
    exact ⟨((data.layerIncidentEdgeForm_eq_bond_iff_internal layer edge).mp bond).1,
      atParent, atChild⟩
  · intro parentVia
    exact ⟨data.layerIncidentEdgeForm_internal layer edge
      (data.bondInternalToLayer_of_parentVia h layer edge.1 parent child parentVia),
      parentVia.2.1, parentVia.2.2⟩

end

end Boltzmann.Molecule.MoleculeData
