module

public import Boltzmann.Molecule.LayerCutOvConnectivity
public import Boltzmann.Molecule.LayerCutExactCAtoms
public import Boltzmann.Molecule.LayerCSkeletonBondCAnchors

/-!
# Actual ordered C-skeleton anchors in a temporal cut

Each canonical first and last edge has an actual C-atom incidence and is
therefore retained. The exact layer-restricted ov relation transports
those two edges to C-anchors in the actual cut. The existing canonical
ordered segment construction recovers both exact boundary edges and both
C-atom endpoint slots, without any ambient-to-layer converse.

Source: Definitions 3.1, 3.5--3.13 and 3.18, printed pages 25--31, and
the merge around (5.88), pages 57--58, of locked arXiv:2408.07818v3.
No target skeleton correspondence or representative qualification is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- The canonical original lower boundary is an actual retained layer edge. -/
def layerCSkeletonBondFirstRetained (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (bond : data.LayerCSkeletonBond h layer) : data.LayerIncidentEdge layer :=
  Classical.choose (data.layerIncidentEdge_exists_of_edgeAtAtomOnSide
    layer (data.layerCSkeletonBondLowerEndpoint h layer bond).1.1
    (data.layerCSkeletonBondLowerEndpoint h layer bond).2 .top
    (data.incidence.orientedCSkeletonEdge h.linePathWellFormed bond.1.1).firstEdge
    ((data.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
      (data.layerCSkeletonBondLowerCAtom_mem h layer bond)))

/-- Retention does not change the canonical original first edge identity. -/
@[simp] theorem layerCSkeletonBondFirstRetained_val (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (bond : data.LayerCSkeletonBond h layer) :
    (data.layerCSkeletonBondFirstRetained h layer bond).1 =
      (data.incidence.orientedCSkeletonEdge h.linePathWellFormed bond.1.1).firstEdge :=
  Classical.choose_spec (data.layerIncidentEdge_exists_of_edgeAtAtomOnSide
    layer (data.layerCSkeletonBondLowerEndpoint h layer bond).1.1
    (data.layerCSkeletonBondLowerEndpoint h layer bond).2 .top
    (data.incidence.orientedCSkeletonEdge h.linePathWellFormed bond.1.1).firstEdge
    ((data.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
      (data.layerCSkeletonBondLowerCAtom_mem h layer bond)))

/-- The canonical original upper boundary is an actual retained layer edge. -/
def layerCSkeletonBondLastRetained (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (bond : data.LayerCSkeletonBond h layer) : data.LayerIncidentEdge layer :=
  Classical.choose (data.layerIncidentEdge_exists_of_edgeAtAtomOnSide
    layer (data.layerCSkeletonBondUpperEndpoint h layer bond).1.1
    (data.layerCSkeletonBondUpperEndpoint h layer bond).2 .bottom
    (data.incidence.orientedCSkeletonEdge h.linePathWellFormed bond.1.1).lastEdge
    ((data.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
      (data.layerCSkeletonBondUpperCAtom_mem h layer bond)))

/-- Retention does not change the canonical original last edge identity. -/
@[simp] theorem layerCSkeletonBondLastRetained_val (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (bond : data.LayerCSkeletonBond h layer) :
    (data.layerCSkeletonBondLastRetained h layer bond).1 =
      (data.incidence.orientedCSkeletonEdge h.linePathWellFormed bond.1.1).lastEdge :=
  Classical.choose_spec (data.layerIncidentEdge_exists_of_edgeAtAtomOnSide
    layer (data.layerCSkeletonBondUpperEndpoint h layer bond).1.1
    (data.layerCSkeletonBondUpperEndpoint h layer bond).2 .bottom
    (data.incidence.orientedCSkeletonEdge h.linePathWellFormed bond.1.1).lastEdge
    ((data.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
      (data.layerCSkeletonBondUpperCAtom_mem h layer bond)))

/-- Actual C-atom incidence is preserved and reflected at every retained edge. -/
theorem layerCutCAtom_edgeAtAtomOnSide_iff (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (atom : data.LayerCAtom layer) (side : Side) (edge : data.LayerIncidentEdge layer) :
    (data.layerCutMoleculeData h layer).incidence.EdgeAtAtomOnSide
        (data.layerCutLayerCAtomEquiv h layer atom).1.1 side
        (data.layerCutEdgeEquivIdentity layer (Sum.inl edge)) ↔
      data.incidence.EdgeAtAtomOnSide atom.1.1 side edge.1 :=
  data.layerCutRawIncidence_edgeAtAtomOnSide_naming_iff h layer
    (data.layerCutInitialLinkCount layer)
    ⟨atom.1.1, (data.layers.mem_atomsAt layer _).mpr atom.2⟩ side edge

/-- Both canonical C-anchors determine an actual cut skeleton bond.
Its segment is the genuine canonically ordered maximal ov-segment. -/
def layerCutCSkeletonBondToCut (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (bond : data.LayerCSkeletonBond h layer) :
    (data.layerCutMoleculeData h layer).LayerCSkeletonBond
      (data.layerCutMoleculeData_wellFormed h layer) (data.layerCutSoleLayer layer) :=
  (data.layerCutMoleculeData h layer).layerCSkeletonBondOfCAnchors
    (data.layerCutMoleculeData_wellFormed h layer) (data.layerCutSoleLayer layer)
    (data.layerCutLayerCAtomEquiv h layer
      (data.layerCSkeletonBondLowerEndpoint h layer bond))
    (data.layerCutLayerCAtomEquiv h layer
      (data.layerCSkeletonBondUpperEndpoint h layer bond))
    (data.layerCutEdgeEquivIdentity layer
      (Sum.inl (data.layerCSkeletonBondFirstRetained h layer bond)))
    (data.layerCutEdgeEquivIdentity layer
      (Sum.inl (data.layerCSkeletonBondLastRetained h layer bond)))
    (by
      apply (data.layerCutCAtom_edgeAtAtomOnSide_iff h layer _ _ _).mpr
      rw [data.layerCSkeletonBondFirstRetained_val]
      exact (data.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
        (data.layerCSkeletonBondLowerCAtom_mem h layer bond))
    (by
      apply (data.layerCutCAtom_edgeAtAtomOnSide_iff h layer _ _ _).mpr
      rw [data.layerCSkeletonBondLastRetained_val]
      exact (data.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
        (data.layerCSkeletonBondUpperCAtom_mem h layer bond))
    (by
      apply (data.layerCutMoleculeData_sameLayerOvSegment_naming_iff h layer _ _).mpr
      rw [data.layerCSkeletonBondFirstRetained_val,
        data.layerCSkeletonBondLastRetained_val]
      exact bond.2.2)

/-- The actual cut canonical first edge is precisely the retained first edge name. -/
@[simp] theorem layerCutCSkeletonBondToCut_firstEdge (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (bond : data.LayerCSkeletonBond h layer) :
    ((data.layerCutMoleculeData h layer).incidence.orientedCSkeletonEdge
      (data.layerCutMoleculeData_wellFormed h layer).linePathWellFormed
      (data.layerCutCSkeletonBondToCut h layer bond).1.1).firstEdge =
      data.layerCutEdgeEquivIdentity layer
        (Sum.inl (data.layerCSkeletonBondFirstRetained h layer bond)) := by
  unfold layerCutCSkeletonBondToCut
  exact layerCSkeletonBondOfCAnchors_firstEdge _ _ _ _ _ _ _ _ _ _

/-- The actual cut canonical last edge is precisely the retained last edge name. -/
@[simp] theorem layerCutCSkeletonBondToCut_lastEdge (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (bond : data.LayerCSkeletonBond h layer) :
    ((data.layerCutMoleculeData h layer).incidence.orientedCSkeletonEdge
      (data.layerCutMoleculeData_wellFormed h layer).linePathWellFormed
      (data.layerCutCSkeletonBondToCut h layer bond).1.1).lastEdge =
      data.layerCutEdgeEquivIdentity layer
        (Sum.inl (data.layerCSkeletonBondLastRetained h layer bond)) := by
  unfold layerCutCSkeletonBondToCut
  exact layerCSkeletonBondOfCAnchors_lastEdge _ _ _ _ _ _ _ _ _ _

/-- The lower endpoint slot retains its original C-atom identity transport. -/
@[simp] theorem layerCutCSkeletonBondToCut_lowerEndpoint (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (bond : data.LayerCSkeletonBond h layer) :
    (data.layerCutMoleculeData h layer).layerCSkeletonBondLowerEndpoint
        (data.layerCutMoleculeData_wellFormed h layer) (data.layerCutSoleLayer layer)
        (data.layerCutCSkeletonBondToCut h layer bond) =
      data.layerCutLayerCAtomEquiv h layer
        (data.layerCSkeletonBondLowerEndpoint h layer bond) := by
  unfold layerCutCSkeletonBondToCut
  exact layerCSkeletonBondOfCAnchors_lowerEndpoint _ _ _ _ _ _ _ _ _ _

/-- The upper endpoint slot is transported separately, including possible loops. -/
@[simp] theorem layerCutCSkeletonBondToCut_upperEndpoint (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (bond : data.LayerCSkeletonBond h layer) :
    (data.layerCutMoleculeData h layer).layerCSkeletonBondUpperEndpoint
        (data.layerCutMoleculeData_wellFormed h layer) (data.layerCutSoleLayer layer)
        (data.layerCutCSkeletonBondToCut h layer bond) =
      data.layerCutLayerCAtomEquiv h layer
        (data.layerCSkeletonBondUpperEndpoint h layer bond) := by
  unfold layerCutCSkeletonBondToCut
  exact layerCSkeletonBondOfCAnchors_upperEndpoint _ _ _ _ _ _ _ _ _ _

end

end Boltzmann.Molecule.MoleculeData
