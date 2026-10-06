module

public import Boltzmann.Estimates.Section14FirstCutInternalBottom
public import Boltzmann.Molecule.LineCollisionGraph
public import Boltzmann.Molecule.LineTraversalRestriction
public import Boltzmann.Molecule.LineTraversalAtomOrder

/-!
# Original C ranks below a pending first-cut internal O input

The actual internal O belongs to an affected maximal O stretch ending at
selected terminal C. Its actual original traversal suffix contains no
other C atom. A nonselected C sharing that original line lies in the
strictly earlier prefix. This is the finite spectator address used to
preserve the pending O pins during the physical backward C recursion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14FirstCutPendingRank

open Classical Definition812OrderedCut
open RawIncidence.OvSegment AffectedSegmentPorts GeneralCutAnchors OriginalPortBridge
open Section14FirstCutInternalBottom ActualInternalCopyRoute

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)

local notation "M" => data.incidence
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "selection" => ({schedule.atomAt last} : Finset data.incidence.Atom)

private theorem selected_index_zero
    (hlast : last.val + 1 = (M).atomCount)
    (edgeClass : AffectedOriginalClass hp selection)
    (index : Fin ((bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length + 1))
    (selected : index ∈ affectedSelectedIndices hp ha selection edgeClass) : index = 0 := by
  have atLast : (atomBondCountIndexEquiv hp ha
      (canonicalOriginalSegment hp edgeClass.val)
      (canonicalOriginalSegment_isMaximal hp edgeClass.val)
      (affectedClass_atoms_nonempty hp selection edgeClass) index).val = schedule.atomAt last :=
    Finset.mem_singleton.mp ((mem_originalSelectedIndices hp ha _
      (canonicalOriginalSegment_isMaximal hp edgeClass.val)
      (affectedClass_atoms_nonempty hp selection edgeClass) selection index).mp selected)
  by_contra nonzero
  have positive : 0 < index.val := by
    by_contra notPositive
    exact nonzero (Fin.ext (by change index.val = 0; omega))
  let port := orderedOriginalBondPortEquiv hp (canonicalOriginalSegment hp edgeClass.val)
    (Incidence.topPort index positive)
  have owner : (M).portAtom port.val = schedule.atomAt last :=
    (orderedOriginalBondPortEquiv_atom hp ha _
      (canonicalOriginalSegment_isMaximal hp edgeClass.val)
      (affectedClass_atoms_nonempty hp selection edgeClass) _).trans atLast
  obtain ⟨bond, read⟩ := port.property
  have form : (M).edgeForm ((M).portEdge port.val) = .bond :=
    read ▸ bond.val.property
  have bottom := AllCSegmentSingleton.terminal_bond_port_bottom wf.linePathWellFormed.bondOrientation
    schedule last hlast port.val owner form
  have top := orderedOriginalBondPortEquiv_side hp
    (canonicalOriginalSegment hp edgeClass.val) (Incidence.topPort index positive)
  change (M).portSide port.val = .top at top
  rw [top] at bottom
  cases bottom

private theorem zero_selected
    (hlast : last.val + 1 = (M).atomCount)
    (edgeClass : AffectedOriginalClass hp selection) :
    (0 : Fin ((bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length + 1)) ∈
      affectedSelectedIndices hp ha selection edgeClass := by
  obtain ⟨index, selected⟩ := affectedSelectedIndices_nonempty hp ha selection edgeClass
  exact selected_index_zero data wf schedule last hlast edgeClass index selected ▸ selected


private theorem selected_last_incidence
    (hlast : last.val + 1 = (M).atomCount)
    (selectedC : (M).atomKind (schedule.atomAt last) = .C)
    (edgeClass : AffectedOriginalClass hp selection) :
    (M).EdgeAtAtomOnSide (schedule.atomAt last) .bottom
      (canonicalOriginalSegment hp edgeClass.val).lastEdge := by
  let segment := canonicalOriginalSegment hp edgeClass.val
  have positive := affectedOriginalBondCount_positive hp ha selection edgeClass
  let port := (orderedOriginalBondPortEquiv hp segment
    (Incidence.bottomPort 0 positive)).val
  have selected := (mem_originalSelectedIndices hp ha segment
    (canonicalOriginalSegment_isMaximal hp edgeClass.val)
    (affectedClass_atoms_nonempty hp selection edgeClass) selection 0).mp
      (zero_selected data wf schedule last hlast edgeClass)
  have owner : (M).portAtom port = schedule.atomAt last :=
    (orderedOriginalBondPortEquiv_atom hp ha segment
      (canonicalOriginalSegment_isMaximal hp edgeClass.val)
      (affectedClass_atoms_nonempty hp selection edgeClass) _).trans (Finset.mem_singleton.mp selected)
  have side : (M).portSide port = .bottom :=
    orderedOriginalBondPortEquiv_side hp segment (Incidence.bottomPort 0 positive)
  obtain ⟨upper, serial⟩ := (hp).exists_serialAt_portEdge (((M).mem_bottomPortsAt _ port).mpr ⟨owner, side⟩)
  have member : (M).portEdge port ∈ segment.edges := by
    obtain ⟨bond, edgeEq⟩ := (orderedOriginalBondPortEquiv hp segment (Incidence.bottomPort 0 positive)).property
    rw [edgeEq]
    exact (mem_bondsInSegment segment bond.val).mp bond.property
  have edgeEq := (M).eq_lastEdge_of_cAtom_above hp selectedC serial member
  exact edgeEq ▸ serial.1

private theorem suffix_collision_selected
    (hlast : last.val + 1 = (M).atomCount)
    (edgeClass : AffectedOriginalClass hp selection)
    (lastIncidence : (M).EdgeAtAtomOnSide (schedule.atomAt last) .bottom
      (canonicalOriginalSegment hp edgeClass.val).lastEdge)
    {incoming top : (M).Edge} {start : (M).Atom}
    (walk : (M).LineTraversal incoming start top)
    (member : incoming ∈ (canonicalOriginalSegment hp edgeClass.val).edges)
    {atom : (M).Atom} (atomMem : atom ∈ walk.atoms) (collision : (M).atomKind atom = .C) :
    atom = schedule.atomAt last := by
  induction walk generalizing atom with
  | @finish incoming top start serial =>
    simp only [RawIncidence.LineTraversal.atoms, List.mem_singleton] at atomMem
    subst atom
    have lowerEq := (M).eq_lastEdge_of_cAtom_above hp collision serial member
    exact (hp).eq_atom_of_edgeAtAtomOnSide (lowerEq ▸ serial.1) lastIncidence
  | @step incoming bond top child parent serial parentVia rest ih =>
    have childO : (M).atomKind child = .O := by
      cases kind : (M).atomKind child with
      | O => rfl
      | C =>
        have lowerEq := (M).eq_lastEdge_of_cAtom_above hp kind serial member
        have selected := (hp).eq_atom_of_edgeAtAtomOnSide (lowerEq ▸ serial.1) lastIncidence
        exact False.elim ((AllCSegmentSingleton.terminal_not_parent schedule last hlast parent)
          (selected ▸ (show (M).Parent parent child from ⟨bond, parentVia⟩)))
    have nextMem := (canonicalOriginalSegment_isMaximal hp edgeClass.val).mem_of_oSerialNext_of_mem
      hp member ⟨child, childO, serial⟩
    simp only [RawIncidence.LineTraversal.atoms, List.mem_cons] at atomMem
    rcases atomMem with rfl | atomMem
    · rw [childO] at collision
      cases collision
    · exact ih nextMem atomMem collision

private theorem collision_rank_before_internal
    (hlast : last.val + 1 = (M).atomCount)
    (selectedC : (M).atomKind (schedule.atomAt last) = .C)
    (edgeClass : AffectedOriginalClass hp selection)
    {lower upper : (M).Edge} {overlap : (M).Atom}
    (serial : (M).SerialAt overlap lower upper)
    (member : lower ∈ (canonicalOriginalSegment hp edgeClass.val).edges)
    (port : (M).Port) (collision : (M).atomKind ((M).portAtom port) = .C)
    (notSelected : (M).portAtom port ≠ schedule.atomAt last)
    (sameLine : (M).lineOfEdge ((M).portEdge port) = (M).lineOfEdge lower) :
    schedule.indexOf ((M).portAtom port) < schedule.indexOf overlap := by
  let line := (M).lineOfEdge lower
  have overlapOnLine : overlap ∈ (M).atomsOnLine line :=
    ((M).mem_atomsOnLine line overlap).mpr (by
      obtain ⟨p, atomEq, _, edgeEq⟩ := ((M).edgeAtAtomOnSide_iff _ _ _).mp serial.1
      exact ⟨p, atomEq, (congrArg (M).lineOfEdge edgeEq).trans rfl⟩)
  have bottomNonempty : (M).edgeForm ((hp).lineEnds.bottomEndOf line).val ≠ .emptyEnd := by
    intro empty
    have noAtoms := (M).atomsOnLine_eq_empty_of_bottom_emptyEnd hp line empty
    rw [noAtoms] at overlapOnLine
    exact Finset.notMem_empty overlap overlapOnLine
  obtain ⟨_, start, walk, _, _, full⟩ := (hp).exists_traversal_of_bottom_not_emptyEnd line bottomNonempty
  have coverage := (M).atomsOnLine_subset_traversal_atoms hp line walk full
  have overlapMem : overlap ∈ walk.atoms := List.mem_toFinset.mp (coverage overlapOnLine)
  have collisionMem : (M).portAtom port ∈ walk.atoms := List.mem_toFinset.mp
    (coverage (((M).mem_atomsOnLine line _).mpr ⟨port, rfl, sameLine⟩))
  obtain ⟨before, after, split⟩ := List.mem_iff_append.mp overlapMem
  obtain ⟨suffixLower, suffixStart, suffix, suffixAtoms, suffixEdges⟩ :=
    walk.exists_suffix_of_atoms_eq_append before (overlap :: after) split (by simp)
  obtain ⟨tail, head⟩ := suffix.exists_atoms_tail
  have startEq : suffixStart = overlap := (List.cons.inj (head.symm.trans suffixAtoms)).1
  subst suffixStart
  have suffixMember : suffixLower ∈ walk.edges := by
    have inDrop : suffixLower ∈ walk.edges.drop before.length := by
      rw [← suffixEdges]
      exact suffix.incoming_mem_edges
    exact List.mem_of_mem_drop inDrop
  have suffixLine := walk.lineOfEdge_eq_of_mem_edges ((hp).lineEnds.lineOfEdge_bottomEndOf line) suffixMember
  have suffixSerial : ∃ next, (M).SerialAt overlap suffixLower next := by
    cases suffix with
    | finish s => exact ⟨_, s⟩
    | step s _ _ => exact ⟨_, s⟩
  obtain ⟨next, suffixSerial⟩ := suffixSerial
  have lowerEq := ((M).serialAt_edges_eq_of_same_atom_line hp rfl suffixLine serial suffixSerial).1
  have noSuffix : (M).portAtom port ∉ overlap :: after := by
    intro mem
    have atomMem : (M).portAtom port ∈ suffix.atoms := by rw [suffixAtoms]; exact mem
    exact notSelected (suffix_collision_selected data wf schedule last hlast edgeClass
      (selected_last_incidence data wf schedule last hlast selectedC edgeClass) suffix
      (lowerEq ▸ member) atomMem collision)
  have beforeMem : (M).portAtom port ∈ before := by
    rw [split, List.mem_append] at collisionMem
    exact collisionMem.resolve_right noSuffix
  have ranks : walk.atoms.Pairwise (fun a b => schedule.indexOf a < schedule.indexOf b) := by
    letI : Trans (fun a b : (M).Atom => schedule.indexOf a < schedule.indexOf b)
        (fun a b => schedule.indexOf a < schedule.indexOf b)
        (fun a b => schedule.indexOf a < schedule.indexOf b) := ⟨fun h₁ h₂ => lt_trans h₁ h₂⟩
    rw [← List.isChain_iff_pairwise]
    exact walk.atoms_isChain_child.imp fun _ _ parent => schedule.indexOf_lt_of_parent parent
  rw [split, List.pairwise_append] at ranks
  exact ranks.2.2 _ beforeMem overlap (by simp)

/-- A nonselected original C sharing the SAME original internal-O line is
strictly below that O in the original schedule. This prevents a later
reverse C update from touching a still-pending frozen O input. -/
theorem original_collision_rank_before_internal_O
    (hlast : last.val + 1 = (M).atomCount)
    (selectedC : (M).atomKind (schedule.atomAt last) = .C)
    (entry : Σ edgeClass : AffectedOriginalClass hp selection,
      InternalUnselected (affectedSelectedIndices hp ha selection edgeClass))
    (port : (M).Port) (collision : (M).atomKind ((M).portAtom port) = .C)
    (notSelected : (M).portAtom port ≠ schedule.atomAt last)
    (sameLine : (M).lineOfEdge ((M).portEdge port) = (M).lineOfEdge ((M).portEdge
      (orderedOriginalBondPortEquiv hp (canonicalOriginalSegment hp entry.1.val)
        (Incidence.bottomPort entry.2.val entry.2.property.2.1)).val)) :
    schedule.indexOf ((M).portAtom port) < schedule.indexOf ((M).portAtom
      (orderedOriginalBondPortEquiv hp (canonicalOriginalSegment hp entry.1.val)
        (Incidence.topPort entry.2.val entry.2.property.1)).val) := by
  let segment := canonicalOriginalSegment hp entry.1.val
  let top := (orderedOriginalBondPortEquiv hp segment
    (Incidence.topPort entry.2.val entry.2.property.1)).val
  let bottom := (orderedOriginalBondPortEquiv hp segment
    (Incidence.bottomPort entry.2.val entry.2.property.2.1)).val
  have ports := internal_pair_original_ports data wf selection entry.1 entry.2
  have relation := (internal_o_pair_in_remainder data wf schedule last entry).2.1
  have serial : (M).SerialAt ((M).portAtom top) ((M).portEdge bottom) ((M).portEdge top) := by
    refine ⟨((M).edgeAtAtomOnSide_iff _ _ _).mpr ⟨bottom, ports.2.2.2.2.2.1.symm, ports.2.2.2.2.1, rfl⟩,
      ((M).edgeAtAtomOnSide_iff _ _ _).mpr ⟨top, rfl, ports.2.2.2.1, rfl⟩, ?_⟩
    exact relation.2.2.symm
  have member : (M).portEdge bottom ∈ segment.edges := by
    obtain ⟨bond, edgeEq⟩ := (orderedOriginalBondPortEquiv hp segment
      (Incidence.bottomPort entry.2.val entry.2.property.2.1)).property
    rw [edgeEq]
    exact (mem_bondsInSegment segment bond.val).mp bond.property
  exact collision_rank_before_internal data wf schedule last hlast selectedC entry.1
    serial member port collision notSelected sameLine

end
end Boltzmann.Molecule.Section14FirstCutPendingRank
