module

public import Boltzmann.Molecule.ActualSelectedCutPortFiber
public import Boltzmann.Molecule.OriginalSelectedAdjacentPorts

/-!
# Canonical original selected intervals classify actual cut-port fibers

The exact global cut-fiber alternatives are converted to ONE criterion on
the same canonical original atom list. Untouched classes with selected
endpoints are all-selected; their empty selected interval is actual
adjacency. Affected classes use the proved local selected-down fiber.
Original nonbond ports are not excluded: strict interior positions force
the actual bond association when that local branch is used.
This is incidence geometry, not an edge, owner, or source-measure equality.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.CanonicalSelectedCutPortFiber

open Classical RawIncidence.OvSegment
open RawIncidence.OvSegment.AffectedSegmentPorts RawIncidence.OvSegment.OriginalPortBridge
open RawIncidence.OvSegment.GeneralCutRaw RawIncidence.OvSegment.GeneralCutLinePath
open OriginalSelectedAdjacentPorts ActualSelectedCutPortFiber

noncomputable section

private theorem local_member {M : RawIncidence}
    (path : M.LinePathWellFormed) (segment : M.CSkeletonEdge)
    (port : OriginalBondPort (canonicalOriginalSegment path segment)) :
    M.portEdge port.val ∈ segment.val := by
  obtain ⟨bond, edge⟩ := port.property
  rw [edge, ← canonicalOriginalSegment_edges path segment]
  exact List.mem_toFinset.mpr ((mem_bondsInSegment _ bond.val).mp bond.property)

private theorem local_index {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (segment : M.CSkeletonEdge)
    (nonemptyAtoms : (M.segmentAtoms (canonicalOriginalSegment path segment).firstEdge).Nonempty)
    (port : OriginalBondPort (canonicalOriginalSegment path segment))
    (member : M.portEdge port.val ∈ segment.val) :
    ((orderedOriginalBondPortEquiv path (canonicalOriginalSegment path segment)).symm port).val.1 =
      Fin.cast (length_atomsHighToLow_eq_bonds_add_one path acyclic _
        (canonicalOriginalSegment_isMaximal path segment) nonemptyAtoms)
        (originalPortIndex path acyclic segment port.val member) := by
  apply (atomBondCountIndexEquiv path acyclic _
    (canonicalOriginalSegment_isMaximal path segment) nonemptyAtoms).injective
  apply Subtype.ext
  exact (orderedOriginalBondPortEquiv_symm_atom path acyclic _
    (canonicalOriginalSegment_isMaximal path segment) nonemptyAtoms port).trans
    (originalPortIndex_decode path acyclic segment port.val member).symm

private theorem local_gap_iff {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (segment : M.CSkeletonEdge)
    (nonemptyAtoms : (M.segmentAtoms (canonicalOriginalSegment path segment).firstEdge).Nonempty)
    (selection : Finset M.Atom)
    (first last : OriginalBondPort (canonicalOriginalSegment path segment))
    (firstMember : M.portEdge first.val ∈ segment.val)
    (lastMember : M.portEdge last.val ∈ segment.val) :
    (let coordinate := (orderedOriginalBondPortEquiv path (canonicalOriginalSegment path segment)).symm
     (coordinate first).val.1.val < (coordinate last).val.1.val ∧
       ∀ middle, (coordinate first).val.1.val < middle.val →
         middle.val < (coordinate last).val.1.val →
         (atomBondCountIndexEquiv path acyclic _ (canonicalOriginalSegment_isMaximal path segment)
           nonemptyAtoms middle).val ∉ selection) ↔
    (originalPortIndex path acyclic segment first.val firstMember).val <
      (originalPortIndex path acyclic segment last.val lastMember).val ∧
      ∀ middle, (originalPortIndex path acyclic segment first.val firstMember).val < middle.val →
        middle.val < (originalPortIndex path acyclic segment last.val lastMember).val →
        (atomListIndexEquiv path acyclic _ (canonicalOriginalSegment_isMaximal path segment)
          middle).val ∉ selection := by
  let size := length_atomsHighToLow_eq_bonds_add_one path acyclic _
    (canonicalOriginalSegment_isMaximal path segment) nonemptyAtoms
  dsimp only
  rw [local_index path acyclic segment nonemptyAtoms first firstMember,
    local_index path acyclic segment nonemptyAtoms last lastMember]
  constructor
  · rintro ⟨ordered, gap⟩
    refine ⟨ordered, ?_⟩
    intro middle below above
    exact gap (Fin.cast size middle) below above
  · rintro ⟨ordered, gap⟩
    refine ⟨ordered, ?_⟩
    intro middle below above
    exact gap (Fin.cast size.symm middle) below above

private theorem local_port_of_index {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (segment : M.CSkeletonEdge)
    (nonemptyAtoms : (M.segmentAtoms (canonicalOriginalSegment path segment).firstEdge).Nonempty)
    (port : M.Port) (member : M.portEdge port ∈ segment.val)
    (bondIndex : Fin (bondEdgesHighToLow (canonicalOriginalSegment path segment)).length)
    (side : Side) (sideEq : M.portSide port = side)
    (atomEq : (atomBondCountIndexEquiv path acyclic _
      (canonicalOriginalSegment_isMaximal path segment) nonemptyAtoms
      (match side with | .bottom => bondIndex.castSucc | .top => bondIndex.succ)).val =
        M.portAtom port) :
    ∃ namedPort : OriginalBondPort (canonicalOriginalSegment path segment), namedPort.val = port := by
  let original := canonicalOriginalSegment path segment
  let bond := bondIndexEquiv original bondIndex
  let namedPort := originalBondSideToPort path original (bond, side)
  have based : M.portAtom namedPort.val = M.portAtom port := by
    cases side with
    | bottom =>
        exact (parentAtom_bondIndexEquiv_eq_atomBondCountIndexEquiv path acyclic original
          (canonicalOriginalSegment_isMaximal path segment) nonemptyAtoms bondIndex).trans atomEq
    | top =>
        exact (childAtom_bondIndexEquiv_eq_atomBondCountIndexEquiv path acyclic original
          (canonicalOriginalSegment_isMaximal path segment) nonemptyAtoms bondIndex).trans atomEq
  refine ⟨namedPort, M.port_eq_of_same_atom_side_line path acyclic based ?_ ?_⟩
  · exact (originalBondSideToPort_side path original (bond, side)).trans sideEq.symm
  · exact M.lineOfEdge_eq_of_sameMaximalOvSegment
      (M.sameMaximalOvSegment_of_mem_maximalOvSegment segment
        (local_member path segment namedPort) member)

/-- Actual same-class selected bottom/top ports share a general-cut edge
exactly when their real canonical indices are consecutive among selected
atoms. No affectedness, bond association, or index-alignment input remains. -/
theorem selected_port_fiber_iff {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (selection : Finset M.Atom) (segment : M.CSkeletonEdge) (first last : M.Port)
    (firstMember : M.portEdge first ∈ segment.val)
    (lastMember : M.portEdge last ∈ segment.val)
    (firstSide : M.portSide first = .bottom) (lastSide : M.portSide last = .top)
    (firstSelected : M.portAtom first ∈ selection) (lastSelected : M.portAtom last ∈ selection) :
    (generalCutIncidence path acyclic selection).portEdge first =
      (generalCutIncidence path acyclic selection).portEdge last ↔
    (originalPortIndex path acyclic segment first firstMember).val <
      (originalPortIndex path acyclic segment last lastMember).val ∧
      ∀ middle, (originalPortIndex path acyclic segment first firstMember).val < middle.val →
        middle.val < (originalPortIndex path acyclic segment last lastMember).val →
        (atomListIndexEquiv path acyclic (canonicalOriginalSegment path segment)
          (canonicalOriginalSegment_isMaximal path segment) middle).val ∉ selection := by
  classical
  let original := canonicalOriginalSegment path segment
  let maximal := canonicalOriginalSegment_isMaximal path segment
  let firstIndex := originalPortIndex path acyclic segment first firstMember
  let lastIndex := originalPortIndex path acyclic segment last lastMember
  have firstAtomMember : M.portAtom first ∈ M.segmentAtoms original.firstEdge := by
    rw [← originalPortIndex_decode path acyclic segment first firstMember]
    exact (atomListIndexEquiv path acyclic original maximal firstIndex).property
  have nonemptyAtoms : (M.segmentAtoms original.firstEdge).Nonempty :=
    ⟨M.portAtom first, firstAtomMember⟩
  have firstClass : M.maximalOvSegmentOf (M.portEdge first) = segment :=
    (M.existsUnique_maximalOvSegment (M.portEdge first)).unique
      (M.mem_maximalOvSegmentOf _) firstMember
  rw [generalCut_selected_port_fiber path acyclic selection first last
    firstSide lastSide firstSelected lastSelected]
  constructor
  · rintro (⟨edge, firstEdge, lastEdge⟩ |
      ⟨⟨edgeClass, affected⟩, firstLocal, lastLocal, firstDecode, lastDecode, localGap⟩)
    · have adjacent := (original_opposite_ports_same_edge_iff_adjacent path acyclic
        segment first last firstMember lastMember firstSide lastSide).mp
          (firstEdge.trans lastEdge.symm)
      refine ⟨by omega, ?_⟩
      intro middle below above
      omega
    · have classEq : edgeClass = segment := by
        have actual := original_class_of_canonical_bond_port path edgeClass firstLocal
        rw [firstDecode] at actual
        exact actual.symm.trans firstClass
      subst edgeClass
      have canonical := (local_gap_iff path acyclic segment
        (affectedClass_atoms_nonempty path selection ⟨segment, affected⟩)
        selection firstLocal lastLocal (local_member path segment firstLocal)
        (local_member path segment lastLocal)).mp localGap
      simpa only [firstDecode, lastDecode] using canonical
  · rintro ⟨ordered, gap⟩
    by_cases affected : OriginalClassAffected path selection segment
    · let size := length_atomsHighToLow_eq_bonds_add_one path acyclic original maximal nonemptyAtoms
      have firstBound : firstIndex.val < (bondEdgesHighToLow original).length := by
        have lastBound := lastIndex.isLt
        change lastIndex.val < (atomsHighToLow original).length at lastBound
        change firstIndex.val < lastIndex.val at ordered
        omega
      let firstBond : Fin (bondEdgesHighToLow original).length := ⟨firstIndex.val, firstBound⟩
      have firstCast : Fin.cast size firstIndex = firstBond.castSucc := Fin.ext rfl
      have firstAtom : (atomBondCountIndexEquiv path acyclic original maximal nonemptyAtoms
          firstBond.castSucc).val = M.portAtom first := by
        rw [← firstCast]
        exact originalPortIndex_decode path acyclic segment first firstMember
      obtain ⟨firstLocal, firstDecode⟩ := local_port_of_index path acyclic segment nonemptyAtoms
        first firstMember firstBond .bottom firstSide firstAtom
      have lastPositive : 0 < lastIndex.val := by
        change firstIndex.val < lastIndex.val at ordered
        omega
      have lastBound : lastIndex.val - 1 < (bondEdgesHighToLow original).length := by
        have bounded := lastIndex.isLt
        change lastIndex.val < (atomsHighToLow original).length at bounded
        omega
      let lastBond : Fin (bondEdgesHighToLow original).length := ⟨lastIndex.val - 1, lastBound⟩
      have lastCast : Fin.cast size lastIndex = lastBond.succ := by
        apply Fin.ext
        change lastIndex.val = lastIndex.val - 1 + 1
        omega
      have lastAtom : (atomBondCountIndexEquiv path acyclic original maximal nonemptyAtoms
          lastBond.succ).val = M.portAtom last := by
        rw [← lastCast]
        exact originalPortIndex_decode path acyclic segment last lastMember
      obtain ⟨lastLocal, lastDecode⟩ := local_port_of_index path acyclic segment nonemptyAtoms
        last lastMember lastBond .top lastSide lastAtom
      refine Or.inr ⟨⟨segment, affected⟩, firstLocal, lastLocal, firstDecode, lastDecode, ?_⟩
      apply (local_gap_iff path acyclic segment
        (affectedClass_atoms_nonempty path selection ⟨segment, affected⟩)
        selection firstLocal lastLocal (local_member path segment firstLocal)
        (local_member path segment lastLocal)).mpr
      simpa only [firstDecode, lastDecode] using And.intro ordered gap
    · have allSelected : ∀ atom ∈ M.segmentAtoms original.firstEdge, atom ∈ selection := by
        intro atom member
        by_contra unselected
        exact affected ⟨⟨M.portAtom first, firstAtomMember, firstSelected⟩, ⟨atom, member, unselected⟩⟩
      have adjacent : firstIndex.val + 1 = lastIndex.val := by
        by_contra notAdjacent
        have nextBound : firstIndex.val + 1 < (atomsHighToLow original).length := by
          have lastBound := lastIndex.isLt
          change lastIndex.val < (atomsHighToLow original).length at lastBound
          change firstIndex.val < lastIndex.val at ordered
          omega
        let middle : Fin (atomsHighToLow original).length := ⟨firstIndex.val + 1, nextBound⟩
        have below : firstIndex.val < middle.val := by change firstIndex.val < firstIndex.val + 1; omega
        have above : middle.val < lastIndex.val := by
          change firstIndex.val + 1 < lastIndex.val
          change firstIndex.val < lastIndex.val at ordered
          omega
        exact gap middle below above
          (allSelected _ (atomListIndexEquiv path acyclic original maximal middle).property)
      have sameEdge := (original_opposite_ports_same_edge_iff_adjacent path acyclic
        segment first last firstMember lastMember firstSide lastSide).mpr adjacent
      have untouched : ¬ OriginalEdgeAffected path selection (M.portEdge first) := by
        rintro ⟨_, classAffected⟩
        rw [firstClass] at classAffected
        exact affected classAffected
      exact Or.inl ⟨⟨M.portEdge first, untouched⟩, rfl, sameEdge.symm⟩

end

end Boltzmann.Molecule.CanonicalSelectedCutPortFiber
