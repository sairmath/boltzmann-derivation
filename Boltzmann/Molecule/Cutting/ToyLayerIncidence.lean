module

public import Boltzmann.Molecule.Cutting.ToyLayerForest
public import Boltzmann.Molecule.LayerCutOriginalBondBoundaries

/-!
# Exact line-boundary uniqueness for Section 11.6

The layer-forest gluing proof requires that a particle line has at most one
bond leaving the chosen top layer downwards. This is discharged here from the
existing actual layer-cut line-end selector: two such bonds give the same
unique bottom end, and the existing retained-edge naming map is injective.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- One line cannot have two different bonds leaving the top layer. This
proves the line-boundary input of `LayerData.toyUpper_forest_of_no_exceptional`
from existing layer-cut construction, with exact original edge identities. -/
theorem toy_top_attachment_bond_unique (data : MoleculeData)
    (hdata : data.WellFormed) (orientation : data.incidence.BondOrientationWellFormed)
    (upper : AtomLayer data.layers.bounds)
    (first second : data.incidence.BondEdge)
    (hfirstParent : orientation.parentAtom first ∈ data.layers.atomsAt upper)
    (hsecondParent : orientation.parentAtom second ∈ data.layers.atomsAt upper)
    (hfirstChild : (data.layers.atomLayer (orientation.childAtom first)).1 < upper.1)
    (hsecondChild : (data.layers.atomLayer (orientation.childAtom second)).1 < upper.1)
    (hline : data.incidence.lineOfEdge first.1 = data.incidence.lineOfEdge second.1) :
    first = second := by
  let parentPort := fun bond : data.incidence.BondEdge => orientation.portOnSide bond .bottom
  let childPort := fun bond : data.incidence.BondEdge => orientation.portOnSide bond .top
  have parentPort_mem (bond : data.incidence.BondEdge)
      (hparent : orientation.parentAtom bond ∈ data.layers.atomsAt upper) :
      data.incidence.portAtom (parentPort bond) ∈ data.layers.atomsAt upper := hparent
  have childPort_not_mem (bond : data.incidence.BondEdge)
      (hchild : (data.layers.atomLayer (orientation.childAtom bond)).1 < upper.1) :
      data.incidence.portAtom (childPort bond) ∉ data.layers.atomsAt upper := by
    intro hmem
    have heq := (data.layers.mem_atomsAt upper _).mp hmem
    change data.layers.atomLayer (orientation.childAtom bond) = upper at heq
    rw [heq] at hchild
    exact (lt_irrefl upper.1) hchild
  let firstRetained : data.LayerIncidentEdge upper :=
    ⟨first.1, parentPort first, orientation.portEdge_portOnSide first .bottom,
      parentPort_mem first hfirstParent⟩
  let secondRetained : data.LayerIncidentEdge upper :=
    ⟨second.1, parentPort second, orientation.portEdge_portOnSide second .bottom,
      parentPort_mem second hsecondParent⟩
  have crossing (bond : data.incidence.BondEdge)
      (hp : orientation.parentAtom bond ∈ data.layers.atomsAt upper)
      (hc : (data.layers.atomLayer (orientation.childAtom bond)).1 < upper.1) :
      BondCrossesAtomSubmolecule data (data.layers.atomsAt upper) bond.1 := by
    refine ⟨bond.2, ⟨parentPort bond, ?_, parentPort_mem bond hp⟩,
      ⟨childPort bond, ?_, childPort_not_mem bond hc⟩⟩
    · exact (data.incidence.mem_portsOfEdge _ _).mpr (orientation.portEdge_portOnSide bond .bottom)
    · exact (data.incidence.mem_portsOfEdge _ _).mpr (orientation.portEdge_portOnSide bond .top)
  have firstName := data.layerCutCrossingBond_bottomEnd_naming hdata upper firstRetained
    (crossing first hfirstParent hfirstChild)
    ⟨orientation.parentAtom first, hfirstParent⟩
    (orientation.parentVia_endpoints first).2.1
  have secondName := data.layerCutCrossingBond_bottomEnd_naming hdata upper secondRetained
    (crossing second hsecondParent hsecondChild)
    ⟨orientation.parentAtom second, hsecondParent⟩
    (orientation.parentVia_endpoints second).2.1
  have sourceLine : data.layerIncidentEdgeLine hdata upper firstRetained =
      data.layerIncidentEdgeLine hdata upper secondRetained := Subtype.ext hline
  have edgeNames : data.layerCutEdgeEquivIdentity upper (.inl firstRetained) =
      data.layerCutEdgeEquivIdentity upper (.inl secondRetained) := by
    rw [← firstName, ← secondName, sourceLine]
  have retainedEq := Sum.inl.inj ((data.layerCutEdgeEquivIdentity upper).injective edgeNames)
  exact Subtype.ext (congrArg (fun edge : data.LayerIncidentEdge upper => edge.1) retainedEq)

/-- The upper-layer forest conclusion with line-boundary uniqueness discharged
from the existing well-formed molecule. The only forest premise is the selected
single layer, and the only middle premise is the stated absence of exceptional
components; middle trees need not contain an atom in the top layer. -/
theorem toyUpper_forest_of_no_exceptional (data : MoleculeData)
    (hdata : data.WellFormed) (orientation : data.incidence.BondOrientationWellFormed)
    (lower previous upper : AtomLayer data.layers.bounds)
    (horder : lower.1 < upper.1) (hprevious : upper.1 = previous.1 + 1)
    (htopForest : (data.incidence.inducedBondMultigraph orientation
      (data.layers.atomsAt upper)).IsForest)
    (hzero : data.layers.toyExceptionalComponents orientation
      (data.layers.toyMiddleAtoms lower upper)
      (data.layers.linesCrossingAt previous) = ∅) :
    (data.incidence.inducedBondMultigraph orientation
      (data.layers.toyUpperAtoms lower upper)).IsForest := by
  exact data.layers.toyUpper_forest_of_no_exceptional hdata.layerWellFormed orientation
    lower previous upper horder hprevious htopForest hzero
    (data.toy_top_attachment_bond_unique hdata orientation upper)

end
end Boltzmann.Molecule.MoleculeData
