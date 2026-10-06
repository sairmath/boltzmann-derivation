module

public import Boltzmann.Molecule.LayerCutExactQuotients

/-!
# Actual C-atom carriers and exact cluster owners of the temporal cut

The original layer C-atoms and actual cut C-atoms correspond through the
same fixed finite atom naming.  Cluster ownership is transported using
an actual incident line, so no compatibility of arbitrary selected bottom
ports is assumed.  Restriction to each complete exact cluster then gives
the literal C-atom vertex equivalence, including empty vertex fibers.
No skeleton-edge, graph, recollision or representative claim is made here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- Complete actual C-atom carriers are equivalent through the fixed raw
atom naming, retaining both original C-kind and actual layer membership. -/
def layerCutLayerCAtomEquiv (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) :
    data.LayerCAtom layer ≃
      (data.layerCutMoleculeData h layer).LayerCAtom (data.layerCutSoleLayer layer) where
  toFun atom :=
    let retained : {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer} :=
      ⟨atom.1.1, (data.layers.mem_atomsAt layer atom.1.1).mpr atom.2⟩
    ⟨⟨data.layerCutAtomEquivIdentity layer retained,
      (data.layerCutRawIncidence_atomKind_naming h layer
        (data.layerCutInitialLinkCount layer) retained).trans atom.1.2⟩,
      data.layerCutLayerData_atomLayer_naming h layer
        (data.layerCutInitialLinkCount layer) retained⟩
  invFun atom :=
    let retained := (data.layerCutAtomEquivIdentity layer).symm atom.1.1
    ⟨⟨retained.1, by
      have kind := data.layerCutRawIncidence_atomKind_naming h layer
        (data.layerCutInitialLinkCount layer) retained
      dsimp only [retained] at kind
      rw [(data.layerCutAtomEquivIdentity layer).apply_symm_apply] at kind
      exact kind.symm.trans atom.1.2⟩,
      (data.layers.mem_atomsAt layer retained.1).mp retained.2⟩
  left_inv atom := by
    apply Subtype.ext
    apply Subtype.ext
    change ((data.layerCutAtomEquivIdentity layer).symm
      (data.layerCutAtomEquivIdentity layer
        ⟨atom.1.1, (data.layers.mem_atomsAt layer atom.1.1).mpr atom.2⟩)).1 = atom.1.1
    exact congrArg (fun retained :
      {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer} => retained.1)
      ((data.layerCutAtomEquivIdentity layer).symm_apply_apply
      ⟨atom.1.1, (data.layers.mem_atomsAt layer atom.1.1).mpr atom.2⟩)
  right_inv atom := by
    apply Subtype.ext
    apply Subtype.ext
    exact (data.layerCutAtomEquivIdentity layer).apply_symm_apply atom.1.1

/-- The actual cut C-atom has the fixed raw name of the same original atom. -/
@[simp] theorem layerCutLayerCAtomEquiv_val (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (atom : data.LayerCAtom layer) :
    (data.layerCutLayerCAtomEquiv h layer atom).1.1 =
      data.layerCutAtomEquivIdentity layer
        ⟨atom.1.1, (data.layers.mem_atomsAt layer atom.1.1).mpr atom.2⟩ := rfl

/-- The inverse C-atom map uses the same full actual atom decoder. -/
@[simp] theorem layerCutLayerCAtomEquiv_symm_val (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (atom : (data.layerCutMoleculeData h layer).LayerCAtom
      (data.layerCutSoleLayer layer)) :
    ((data.layerCutLayerCAtomEquiv h layer).symm atom).1.1 =
      ((data.layerCutAtomEquivIdentity layer).symm atom.1.1).1 := rfl

/-- The exact cluster owner of every actual cut C-atom is the transported
original owner.  An incident line removes all bottom-port choice dependence. -/
theorem layerCutExactClusterOfCAtom_map (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (atom : data.LayerCAtom layer) :
    (data.layerCutMoleculeData h layer).exactLayerClusterOfCAtom
        (data.layerCutMoleculeData_wellFormed h layer) (data.layerCutSoleLayer layer)
        (data.layerCutLayerCAtomEquiv h layer atom) =
      data.layerCutExactClusterEquiv h layer
        (data.exactLayerClusterOfCAtom h layer atom) := by
  let sourceLine := data.exactLayerCAtomLine h layer atom
  have sourceIncidence := data.atomOnLine_exactLayerCAtomLine h layer atom
  have targetIncidence : (data.layerCutMoleculeData h layer).incidence.AtomOnLine
      (data.layerCutLayerCAtomEquiv h layer atom).1.1
      (data.layerCutExactLineEquiv h layer sourceLine).1 :=
    (data.layerCutRawIncidence_atomOnLine_naming_iff h layer
      (data.layerCutInitialLinkCount layer)
      ⟨atom.1.1, (data.layers.mem_atomsAt layer atom.1.1).mpr atom.2⟩ sourceLine).mpr
      sourceIncidence
  change _ = data.layerCutExactClusterEquiv h layer
    (data.exactLayerClusterOfLine layer sourceLine)
  rw [layerCutExactClusterEquiv_clusterOfLine]
  exact ((data.layerCutMoleculeData h layer).exactLayerClusterOfLine_eq_clusterOfCAtom
    (data.layerCutMoleculeData_wellFormed h layer) (data.layerCutSoleLayer layer)
    (data.layerCutLayerCAtomEquiv h layer atom)
    (data.layerCutExactLineEquiv h layer sourceLine).1 targetIncidence).symm

/-- Each corresponding exact cluster has equivalent complete C-atom
vertex fibers, with no nonemptiness assumption. -/
def layerCutExactClusterCAtomEquiv (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (cluster : data.ExactLayerCluster layer) :
    data.ExactLayerClusterCAtom h layer cluster ≃
      (data.layerCutMoleculeData h layer).ExactLayerClusterCAtom
        (data.layerCutMoleculeData_wellFormed h layer) (data.layerCutSoleLayer layer)
        (data.layerCutExactClusterEquiv h layer cluster) :=
  (data.layerCutLayerCAtomEquiv h layer).subtypeEquiv
    fun atom => by
      rw [layerCutExactClusterOfCAtom_map]
      exact (data.layerCutExactClusterEquiv h layer).injective.eq_iff.symm

/-- Restriction to an exact cluster retains the same full C-atom map. -/
@[simp] theorem layerCutExactClusterCAtomEquiv_val (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (cluster : data.ExactLayerCluster layer)
    (atom : data.ExactLayerClusterCAtom h layer cluster) :
    (data.layerCutExactClusterCAtomEquiv h layer cluster atom).1 =
      data.layerCutLayerCAtomEquiv h layer atom.1 := rfl

/-- The inverse vertex-fiber map retains the same full C-atom inverse. -/
@[simp] theorem layerCutExactClusterCAtomEquiv_symm_val (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (cluster : data.ExactLayerCluster layer)
    (atom : (data.layerCutMoleculeData h layer).ExactLayerClusterCAtom
      (data.layerCutMoleculeData_wellFormed h layer) (data.layerCutSoleLayer layer)
      (data.layerCutExactClusterEquiv h layer cluster)) :
    ((data.layerCutExactClusterCAtomEquiv h layer cluster).symm atom).1 =
      (data.layerCutLayerCAtomEquiv h layer).symm atom.1 := rfl

/-- Vertex cardinality follows from the complete exact cluster C-atom
equivalence, not from an aggregate graph identity. -/
theorem layerCutExactClusterCAtom_card (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (cluster : data.ExactLayerCluster layer) :
    Fintype.card (data.ExactLayerClusterCAtom h layer cluster) =
      Fintype.card ((data.layerCutMoleculeData h layer).ExactLayerClusterCAtom
        (data.layerCutMoleculeData_wellFormed h layer) (data.layerCutSoleLayer layer)
        (data.layerCutExactClusterEquiv h layer cluster)) :=
  Fintype.card_congr (data.layerCutExactClusterCAtomEquiv h layer cluster)

end

end Boltzmann.Molecule.MoleculeData
