module

public import Boltzmann.Molecule.Definition83AffectedSegmentPorts
public import Boltzmann.Molecule.ODeletionCSkeleton
public import Boltzmann.Molecule.Cutting.OvSegmentAtomAncestor
public import Boltzmann.Molecule.Cutting.SegmentLinear
public import Boltzmann.Molecule.ODeletionOverlappingSiteClassification

/-!
# Actual original opposite ports and consecutive canonical atoms

Read a real port's atom in the canonical high-to-low list of its actual
maximal class. No bond membership is assumed. Two ports of that class,
bottom then top, have the same original edge precisely when their actual
atom indices are adjacent. Forward, opposite incidence forces a bond and
the existing indexed-endpoint theorem reads its two atoms. Backward, the
actual indexed bond gives ports which equal the supplied ports by their
same atom, same side and same original class.

Inherited nonbond ports are not discarded: they are admitted by the same
statement and cannot masquerade as an interior adjacent bond endpoint.
This is the original all-selected/untouched case needed when deletion
removes a class's last unselected atom. It is not a cut-edge or source-law
identity, and it imposes no affectedness or independent alignment premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalSelectedAdjacentPorts

open Classical RawIncidence.OvSegment
open RawIncidence.OvSegment.AffectedSegmentPorts

noncomputable section

private theorem portAtom_member {M : RawIncidence}
    (path : M.LinePathWellFormed) (segment : M.CSkeletonEdge)
    (port : M.Port) (member : M.portEdge port ∈ segment.val) :
    M.portAtom port ∈ M.segmentAtoms (canonicalOriginalSegment path segment).firstEdge := by
  have firstMember : (canonicalOriginalSegment path segment).firstEdge ∈ segment.val := by
    rw [← canonicalOriginalSegment_edges path segment]
    exact List.mem_toFinset.mpr (canonicalOriginalSegment path segment).firstEdge_mem
  exact (M.mem_segmentAtoms _ _).mpr
    ⟨port, rfl, M.sameMaximalOvSegment_of_mem_maximalOvSegment segment firstMember member⟩

/-- The real port atom's position in its actual canonical maximal-class
list; class membership is the supplied edge membership, not a new alignment. -/
def originalPortIndex {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (segment : M.CSkeletonEdge) (port : M.Port)
    (member : M.portEdge port ∈ segment.val) :
    Fin (atomsHighToLow (canonicalOriginalSegment path segment)).length :=
  (atomListIndexEquiv path acyclic (canonicalOriginalSegment path segment)
    (canonicalOriginalSegment_isMaximal path segment)).symm
      ⟨M.portAtom port, portAtom_member path segment port member⟩

/-- The canonical index decodes to the SAME original port atom. -/
theorem originalPortIndex_decode {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (segment : M.CSkeletonEdge) (port : M.Port)
    (member : M.portEdge port ∈ segment.val) :
    (atomListIndexEquiv path acyclic (canonicalOriginalSegment path segment)
      (canonicalOriginalSegment_isMaximal path segment)
      (originalPortIndex path acyclic segment port member)).val = M.portAtom port := by
  exact congrArg Subtype.val ((atomListIndexEquiv path acyclic
    (canonicalOriginalSegment path segment) (canonicalOriginalSegment_isMaximal path segment)).apply_symm_apply
      ⟨M.portAtom port, portAtom_member path segment port member⟩)

private theorem port_eq_of_atom_side_class {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (segment : M.CSkeletonEdge) (first last : M.Port)
    (firstMember : M.portEdge first ∈ segment.val)
    (lastMember : M.portEdge last ∈ segment.val)
    (atoms : M.portAtom first = M.portAtom last)
    (sides : M.portSide first = M.portSide last) : first = last :=
  M.port_eq_of_same_atom_side_line path acyclic atoms sides
    (M.lineOfEdge_eq_of_sameMaximalOvSegment
      (M.sameMaximalOvSegment_of_mem_maximalOvSegment segment firstMember lastMember))

/-- For real opposite-side ports on one maximal class, equality of original
edge identities is exactly adjacency in the real canonical atom order.
No bond, nonempty-class or cut-output alignment premise is accepted. -/
theorem original_opposite_ports_same_edge_iff_adjacent {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (segment : M.CSkeletonEdge) (first last : M.Port)
    (firstMember : M.portEdge first ∈ segment.val)
    (lastMember : M.portEdge last ∈ segment.val)
    (firstSide : M.portSide first = .bottom) (lastSide : M.portSide last = .top) :
    M.portEdge first = M.portEdge last ↔
      (originalPortIndex path acyclic segment first firstMember).val + 1 =
        (originalPortIndex path acyclic segment last lastMember).val := by
  let original := canonicalOriginalSegment path segment
  have maximal : original.IsMaximal := canonicalOriginalSegment_isMaximal path segment
  have nonemptyAtoms : (M.segmentAtoms original.firstEdge).Nonempty :=
    ⟨M.portAtom first, portAtom_member path segment first firstMember⟩
  let size := length_atomsHighToLow_eq_bonds_add_one path acyclic original maximal nonemptyAtoms
  let firstIndex := originalPortIndex path acyclic segment first firstMember
  let lastIndex := originalPortIndex path acyclic segment last lastMember
  constructor
  · intro edges
    have atFirst : M.EdgeAtAtomOnSide (M.portAtom first) .bottom (M.portEdge first) :=
      (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨first, rfl, firstSide, rfl⟩
    have atLast : M.EdgeAtAtomOnSide (M.portAtom last) .top (M.portEdge first) :=
      (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨last, rfl, lastSide, edges.symm⟩
    have bond : M.edgeForm (M.portEdge first) = .bond :=
      path.edgeForm_eq_bond_of_bottom_top_incidence atFirst atLast
    have inOriginal : M.portEdge first ∈ original.edges := by
      apply List.mem_toFinset.mp
      change M.portEdge first ∈ (canonicalOriginalSegment path segment).edges.toFinset
      rw [canonicalOriginalSegment_edges]
      exact firstMember
    let actualBond : OriginalBond original :=
      ⟨⟨M.portEdge first, bond⟩, (mem_bondsInSegment original _).mpr inOriginal⟩
    let index := (bondIndexEquiv original).symm actualBond
    have named : (bondIndexEquiv original index).val.val = M.portEdge first :=
      congrArg (fun edge : OriginalBond original => edge.val.val)
        ((bondIndexEquiv original).apply_symm_apply actualBond)
    have adjacent := AtomAncestor.parentVia_atomBondCountIndex_adjacent
      path acyclic original maximal nonemptyAtoms index
    rw [named] at adjacent
    have firstAtom : M.portAtom first =
        (atomBondCountIndexEquiv path acyclic original maximal nonemptyAtoms index.castSucc).val :=
      path.eq_atom_of_edgeAtAtomOnSide atFirst adjacent.2.1
    have lastAtom : M.portAtom last =
        (atomBondCountIndexEquiv path acyclic original maximal nonemptyAtoms index.succ).val :=
      path.eq_atom_of_edgeAtAtomOnSide atLast adjacent.2.2
    have firstEq : Fin.cast size firstIndex = index.castSucc := by
      apply (atomBondCountIndexEquiv path acyclic original maximal nonemptyAtoms).injective
      apply Subtype.ext
      change (atomListIndexEquiv path acyclic original maximal firstIndex).val = _
      exact (originalPortIndex_decode path acyclic segment first firstMember).trans firstAtom
    have lastEq : Fin.cast size lastIndex = index.succ := by
      apply (atomBondCountIndexEquiv path acyclic original maximal nonemptyAtoms).injective
      apply Subtype.ext
      change (atomListIndexEquiv path acyclic original maximal lastIndex).val = _
      exact (originalPortIndex_decode path acyclic segment last lastMember).trans lastAtom
    have firstValue := congrArg Fin.val firstEq
    have lastValue := congrArg Fin.val lastEq
    change firstIndex.val + 1 = lastIndex.val
    change firstIndex.val = index.val at firstValue
    change lastIndex.val = index.val + 1 at lastValue
    omega
  · intro adjacentIndices
    have firstBound : firstIndex.val < (bondEdgesHighToLow original).length := by
      have lastBound := lastIndex.isLt
      change lastIndex.val < (atomsHighToLow original).length at lastBound
      change firstIndex.val + 1 = lastIndex.val at adjacentIndices
      omega
    let index : Fin (bondEdgesHighToLow original).length := ⟨firstIndex.val, firstBound⟩
    have firstEq : Fin.cast size firstIndex = index.castSucc := Fin.ext rfl
    have lastEq : Fin.cast size lastIndex = index.succ := by
      apply Fin.ext
      exact adjacentIndices.symm
    let actualBond := (bondIndexEquiv original index).val
    let firstPort := path.bondOrientation.portOnSide actualBond .bottom
    let lastPort := path.bondOrientation.portOnSide actualBond .top
    have firstAtom : M.portAtom firstPort = M.portAtom first := by
      change path.bondOrientation.parentAtom actualBond = _
      rw [parentAtom_bondIndexEquiv_eq_atomBondCountIndexEquiv
        path acyclic original maximal nonemptyAtoms index, ← firstEq]
      exact originalPortIndex_decode path acyclic segment first firstMember
    have lastAtom : M.portAtom lastPort = M.portAtom last := by
      change path.bondOrientation.childAtom actualBond = _
      rw [childAtom_bondIndexEquiv_eq_atomBondCountIndexEquiv
        path acyclic original maximal nonemptyAtoms index, ← lastEq]
      exact originalPortIndex_decode path acyclic segment last lastMember
    have bondMember : actualBond.val ∈ segment.val := by
      rw [← canonicalOriginalSegment_edges path segment]
      exact List.mem_toFinset.mpr
        ((mem_bondsInSegment original actualBond).mp (bondIndexEquiv original index).property)
    have firstPortMember : M.portEdge firstPort ∈ segment.val := by
      rw [path.bondOrientation.portEdge_portOnSide]
      exact bondMember
    have lastPortMember : M.portEdge lastPort ∈ segment.val := by
      rw [path.bondOrientation.portEdge_portOnSide]
      exact bondMember
    have firstSame : first = firstPort :=
      port_eq_of_atom_side_class path acyclic segment first firstPort firstMember firstPortMember
        firstAtom.symm (firstSide.trans (path.bondOrientation.portSide_portOnSide actualBond .bottom).symm)
    have lastSame : last = lastPort :=
      port_eq_of_atom_side_class path acyclic segment last lastPort lastMember lastPortMember
        lastAtom.symm (lastSide.trans (path.bondOrientation.portSide_portOnSide actualBond .top).symm)
    rw [firstSame, lastSame, path.bondOrientation.portEdge_portOnSide,
      path.bondOrientation.portEdge_portOnSide]

end

end Boltzmann.Molecule.OriginalSelectedAdjacentPorts
