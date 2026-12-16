module

public import Boltzmann.Molecule.LayerCutMolecule
public import Boltzmann.Molecule.Definition320

/-!
# Actual atom-bond components of the temporal cut

The full original layer-atom carrier maps to the complete actual cut layer.
An actual target parent bond reflects through the existing full edge decoder,
which excludes induced empty slots. Conversely each original parent bond
between retained atoms is retained with its real side-incidence witnesses.
Thus both directions of induced bond connectivity preserve every intermediate
layer atom and descend to the actual atom-component quotient.

These are the atom-induced components in Definition 3.19, not the reflexive
line-based components that also represent isolated empty particle lines.
No target connectivity, representative, root, or forest premise is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

/-- Actual parent adjacency between named retained atoms is exactly the
original parent adjacency, with actual retained bond witnesses. -/
theorem layerCutRaw_parent_naming_iff (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (parent child : data.incidence.AtomIn (data.layers.atomsAt layer)) :
    (data.layerCutMoleculeData h layer).incidence.Parent
        (data.layerCutAtomEquivIdentity layer parent)
        (data.layerCutAtomEquivIdentity layer child) ↔
      data.incidence.Parent parent.1 child.1 := by
  constructor
  · intro relation
    simpa only [data.layerCutAtomEquivIdentity_symm_apply] using
      data.layerCutRawIncidence_parent_decode h layer (data.layerCutInitialLinkCount layer)
        (data.layerCutAtomEquivIdentity layer parent)
        (data.layerCutAtomEquivIdentity layer child) relation
  · rintro ⟨edge, parentVia⟩
    obtain ⟨port, atomEq, _sideEq, edgeEq⟩ :=
      (data.incidence.edgeAtAtomOnSide_iff _ _ _).mp parentVia.2.1
    let retained : data.LayerIncidentEdge layer :=
      ⟨edge, port, edgeEq, by rw [atomEq]; exact parent.2⟩
    exact ⟨data.layerCutEdgeEquivIdentity layer (Sum.inl retained),
      (data.layerCutRawIncidence_parentVia_naming_iff h layer
        (data.layerCutInitialLinkCount layer) retained parent child).mpr parentVia⟩

/-- Undirected adjacency reflects and preserves its actual parent witness. -/
theorem layerCutRaw_bondAdjacent_naming_iff (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (first second : data.incidence.AtomIn (data.layers.atomsAt layer)) :
    (data.layerCutMoleculeData h layer).incidence.BondAdjacent
        (data.layerCutAtomEquivIdentity layer first)
        (data.layerCutAtomEquivIdentity layer second) ↔
      data.incidence.BondAdjacent first.1 second.1 :=
  or_congr (data.layerCutRaw_parent_naming_iff h layer first second)
    (data.layerCutRaw_parent_naming_iff h layer second first)

/-- Every original retained atom and every actual local-layer atom are
matched by the same full finite atom-naming equivalence. -/
noncomputable def layerCutLayerAtomEquiv (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) :
    data.incidence.AtomIn (data.layers.atomsAt layer) ≃
      (data.layerCutMoleculeData h layer).incidence.AtomIn
        ((data.layerCutMoleculeData h layer).layers.atomsAt (data.layerCutSoleLayer layer)) where
  toFun atom := ⟨data.layerCutAtomEquivIdentity layer atom,
    (LayerData.mem_atomsAt _ _ _).mpr
      (data.layerCutLayerData_atomLayer_naming h layer (data.layerCutInitialLinkCount layer) atom)⟩
  invFun atom := (data.layerCutAtomEquivIdentity layer).symm atom.1
  left_inv atom := (data.layerCutAtomEquivIdentity layer).symm_apply_apply atom
  right_inv atom := Subtype.ext ((data.layerCutAtomEquivIdentity layer).apply_symm_apply atom.1)

/-- The induced atom-carrier map has exactly the fixed actual raw name. -/
@[simp] theorem layerCutLayerAtomEquiv_val (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (atom : data.incidence.AtomIn (data.layers.atomsAt layer)) :
    (data.layerCutLayerAtomEquiv h layer atom).1 =
      data.layerCutAtomEquivIdentity layer atom := rfl

/-- Every source induced bond path transports all its actual layer atoms. -/
theorem layerCutSameBondComponentWithin_toCut (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (first second : data.incidence.AtomIn (data.layers.atomsAt layer))
    (connected : data.incidence.SameBondComponentWithin (data.layers.atomsAt layer) first second) :
    (data.layerCutMoleculeData h layer).incidence.SameBondComponentWithin
      ((data.layerCutMoleculeData h layer).layers.atomsAt (data.layerCutSoleLayer layer))
      (data.layerCutLayerAtomEquiv h layer first)
      (data.layerCutLayerAtomEquiv h layer second) := by
  induction connected with
  | rel first second adjacent =>
      exact Relation.EqvGen.rel _ _
        ((data.layerCutRaw_bondAdjacent_naming_iff h layer first second).mpr adjacent)
  | refl => exact Relation.EqvGen.refl _
  | symm first second _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans first second third _ _ firstIH secondIH =>
      exact Relation.EqvGen.trans _ _ _ firstIH secondIH

/-- Every actual target induced bond path reflects through the complete
inverse atom map; target bonds use the original retained-edge decoder. -/
theorem layerCutSameBondComponentWithin_ofCut (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (first second : (data.layerCutMoleculeData h layer).incidence.AtomIn
      ((data.layerCutMoleculeData h layer).layers.atomsAt (data.layerCutSoleLayer layer)))
    (connected : (data.layerCutMoleculeData h layer).incidence.SameBondComponentWithin
      ((data.layerCutMoleculeData h layer).layers.atomsAt (data.layerCutSoleLayer layer)) first second) :
    data.incidence.SameBondComponentWithin (data.layers.atomsAt layer)
      ((data.layerCutLayerAtomEquiv h layer).symm first)
      ((data.layerCutLayerAtomEquiv h layer).symm second) := by
  induction connected with
  | rel first second adjacent =>
      apply Relation.EqvGen.rel
      rcases adjacent with parent | parent
      · exact Or.inl (data.layerCutRawIncidence_parent_decode h layer
          (data.layerCutInitialLinkCount layer) _ _ parent)
      · exact Or.inr (data.layerCutRawIncidence_parent_decode h layer
          (data.layerCutInitialLinkCount layer) _ _ parent)
  | refl => exact Relation.EqvGen.refl _
  | symm first second _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans first second third _ _ firstIH secondIH =>
      exact Relation.EqvGen.trans _ _ _ firstIH secondIH

/-- Exact induced atom connectivity, preserving both directions on the
complete retained atom carrier. -/
theorem layerCutSameBondComponentWithin_iff (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (first second : data.incidence.AtomIn (data.layers.atomsAt layer)) :
    (data.layerCutMoleculeData h layer).incidence.SameBondComponentWithin
        ((data.layerCutMoleculeData h layer).layers.atomsAt (data.layerCutSoleLayer layer))
        (data.layerCutLayerAtomEquiv h layer first)
        (data.layerCutLayerAtomEquiv h layer second) ↔
      data.incidence.SameBondComponentWithin (data.layers.atomsAt layer) first second := by
  constructor
  · intro connected
    simpa only [Equiv.symm_apply_apply] using
      data.layerCutSameBondComponentWithin_ofCut h layer _ _ connected
  · exact data.layerCutSameBondComponentWithin_toCut h layer first second

/-- The actual atom-bond layer component quotients are explicitly equivalent. -/
noncomputable def layerCutLayerComponentEquiv (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) :
    data.LayerComponent layer ≃
      (data.layerCutMoleculeData h layer).LayerComponent (data.layerCutSoleLayer layer) :=
  Quotient.congr (data.layerCutLayerAtomEquiv h layer)
    fun first second => (data.layerCutSameBondComponentWithin_iff h layer first second).symm

/-- The component map commutes with the owner of every actual retained atom. -/
@[simp] theorem layerCutLayerComponentEquiv_atomBondComponent (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (atom : data.incidence.AtomIn (data.layers.atomsAt layer)) :
    data.layerCutLayerComponentEquiv h layer
        (data.incidence.atomBondComponent (data.layers.atomsAt layer) atom) =
      (data.layerCutMoleculeData h layer).incidence.atomBondComponent
        ((data.layerCutMoleculeData h layer).layers.atomsAt (data.layerCutSoleLayer layer))
        (data.layerCutLayerAtomEquiv h layer atom) := rfl

end Boltzmann.Molecule.MoleculeData
