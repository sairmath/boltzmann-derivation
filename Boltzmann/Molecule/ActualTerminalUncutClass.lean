module

public import Boltzmann.Molecule.ActualTerminalAtomPartition
public import Boltzmann.Molecule.OCreationDeletedClusters

/-!
# An uncut actual leaf splits no original maximal class

The leaf terminals in Definition 8.16 are the actual complete components,
not arbitrary atom cells. Actual serial ov-connectivity implies complete
component connectivity. Every original incident atom of one canonical
class therefore has the same leaf terminal owner. This proves the empty
split-class base case for the existing CutTree source construction.

No connectedness/fullness/nonempty premise is added. Isolated empty-edge
components are retained; this file changes no terminal or edge carrier.
Only existing incidence/component producers are composed, with no new
measure law, replacement tree or assumed component alignment.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalUncutClass

open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalAtomPartition ActualComponentCarrierPartition
open RawIncidence.OvSegment.AffectedSegmentPorts

noncomputable section

/-- The inverse actual atom partition at a leaf reads the original
complete-component owner; its sigma-fiber construction keeps this index. -/
theorem terminalOfOriginalAtom_leaf (data : MoleculeData) (wf : data.WellFormed)
    (atom : data.incidence.Atom) :
    terminalOfOriginalAtom (.leaf data wf) atom =
      data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts atom := rfl

/-- The literal port witness of segment membership places its atom in
the SAME complete component as the original segment edge. -/
theorem componentOfAtom_eq_componentOfEdge_of_mem_segmentAtoms
    {M : RawIncidence} (hbottom : M.AtomsHaveTwoBottomPorts)
    (edge : M.Edge) (atom : M.Atom) (member : atom ∈ M.segmentAtoms edge) :
    M.moleculeComponentOfAtom hbottom atom = M.moleculeComponentOfEdge edge := by
  obtain ⟨port, atomEq, sameSegment⟩ := (M.mem_segmentAtoms edge atom).mp member
  have incident : M.EdgeAtAtomOnSide atom (M.portSide port) (M.portEdge port) :=
    (M.edgeAtAtomOnSide_iff atom (M.portSide port) (M.portEdge port)).mpr
      ⟨port, atomEq, rfl, rfl⟩
  have sameComponent : M.moleculeComponentOfEdge edge =
      M.moleculeComponentOfEdge (M.portEdge port) :=
    (M.moleculeComponentOfEdge_eq_iff edge (M.portEdge port)).mpr
      sameSegment.sameDeletedCluster.sameMoleculeComponent
  exact (M.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence hbottom atom
    (M.portSide port) (M.portEdge port) incident).symm.trans sameComponent.symm

/-- Actual incident atoms of one canonical original class lie in the
same complete component, with no chosen path or alignment premise. -/
theorem originalClassAtoms_sameComponent (data : MoleculeData) (wf : data.WellFormed)
    (edgeClass : data.incidence.MaximalOvSegment) (first second : data.incidence.Atom)
    (firstIncident : first ∈ data.incidence.segmentAtoms
      (canonicalOriginalSegment wf.linePathWellFormed edgeClass).firstEdge)
    (secondIncident : second ∈ data.incidence.segmentAtoms
      (canonicalOriginalSegment wf.linePathWellFormed edgeClass).firstEdge) :
    data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts first =
      data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts second :=
  (componentOfAtom_eq_componentOfEdge_of_mem_segmentAtoms
    wf.atomsHaveTwoBottomPorts _ first firstIncident).trans
    (componentOfAtom_eq_componentOfEdge_of_mem_segmentAtoms
      wf.atomsHaveTwoBottomPorts _ second secondIncident).symm

/-- No original maximal class is split merely by taking the actual
complete components at an uncut leaf. -/
theorem not_originalClassSplit_leaf (data : MoleculeData) (wf : data.WellFormed)
    (edgeClass : data.incidence.MaximalOvSegment) :
    ¬ OriginalClassSplit (.leaf data wf) edgeClass := by
  rintro ⟨first, firstIncident, second, secondIncident, different⟩
  apply different
  change data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts first =
    data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts second
  exact originalClassAtoms_sameComponent data wf edgeClass first second
    firstIncident secondIncident

/-- The actual split-class source index is empty at every uncut leaf;
no spurious original-chain root is inserted for its component partition. -/
theorem originalSplitClass_leaf_isEmpty (data : MoleculeData) (wf : data.WellFormed) :
    IsEmpty (OriginalSplitClass (.leaf data wf)) :=
  ⟨fun edgeClass => not_originalClassSplit_leaf data wf edgeClass.val edgeClass.property⟩

end

end Boltzmann.Molecule.ActualTerminalUncutClass
