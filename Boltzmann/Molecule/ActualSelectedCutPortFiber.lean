module

public import Boltzmann.Molecule.Definition83GeneralCutSelection
public import Boltzmann.Molecule.Definition812SelectedDownArity

/-!
# Actual selected opposite-port fibers of the general cut

Within an actual original maximal class, two selected original bond ports
on opposite sides acquire the same local cut edge precisely when their
actual high-to-low atoms are consecutive among the selected atoms. The
reverse implication uses the already proved complete selected-down fiber,
not merely the existence of a convenient shared edge.

The global theorem gives the exact disjoint representation alternatives:
an untouched ORIGINAL edge, or two original ports in one genuinely affected
class with this consecutive-selected relation. Inherited nonbond ends stay
in the untouched branch. A class becoming unaffected after deletion must
therefore be compared through that branch, not assumed to remain affected.
The deletion index/gap transport and original untouched adjacency theorem
are separate consumers; no source, owner or measure identity is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSelectedCutPortFiber

open Classical RawIncidence.OvSegment
open RawIncidence.OvSegment.OriginalPortBridge RawIncidence.OvSegment.OriginalCutIncidence
open RawIncidence.OvSegment.AffectedSegmentPorts RawIncidence.OvSegment.GeneralCutRaw
open RawIncidence.OvSegment.GeneralCutArity RawIncidence.OvSegment.GeneralCutLinePath
open Definition812OrderedCut Definition812OrderedCut.Incidence Definition812OrderedCut.Arity

noncomputable section

private theorem ordered_selected_opposite_fiber {q : ℕ}
    (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (first last : OrderedPort q)
    (firstSide : portSide first = .bottom) (lastSide : portSide last = .top)
    (firstSelected : portAtom first ∈ A) (lastSelected : portAtom last ∈ A) :
    portEdge A nonempty first = portEdge A nonempty last ↔
      first.val.1.val < last.val.1.val ∧
        ∀ middle ∈ A, first.val.1.val < middle.val → middle.val < last.val.1.val → False := by
  rcases first with ⟨⟨firstAtom, firstSideValue⟩, firstValid⟩
  rcases last with ⟨⟨lastAtom, lastSideValue⟩, lastValid⟩
  change firstSideValue = .bottom at firstSide
  change lastSideValue = .top at lastSide
  subst firstSideValue
  subst lastSideValue
  change firstAtom ∈ A at firstSelected
  change lastAtom ∈ A at lastSelected
  change portEdge A nonempty (bottomPort firstAtom firstValid) =
      portEdge A nonempty (topPort lastAtom lastValid) ↔
    firstAtom.val < lastAtom.val ∧
      ∀ middle ∈ A, firstAtom.val < middle.val → middle.val < lastAtom.val → False
  constructor
  · intro same
    let down : SelectedDown A := ⟨firstAtom, firstSelected, firstValid⟩
    have topLabel : portEdge A nonempty (topPort lastAtom lastValid) =
        Sum.inl (Sum.inl down) :=
      same.symm.trans (portEdge_selected_bottom A nonempty firstAtom firstSelected firstValid)
    rcases (portEdge_eq_selectedDown_iff A nonempty down (topPort lastAtom lastValid)).mp
      topLabel with bottom | ⟨later, successor⟩
    · have impossible := congrArg portSide bottom
      cases impossible
    · have atomEq : lastAtom = selectedSuccessor A down later := congrArg portAtom successor
      rw [atomEq]
      exact ⟨(selectedSuccessor_mem_gt A down later).2,
        no_selected_between_successor A down later⟩
  · rintro ⟨ordered, gap⟩
    exact selected_consecutive_share_edge A nonempty firstAtom lastAtom
      firstSelected lastSelected ordered gap

/-- A same-class pair of literal selected ORIGINAL bond ports shares its
actual local cut edge iff the actual selected atom interval is empty. -/
theorem original_selected_port_fiber {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (maximal : segment.IsMaximal)
    (nonemptyAtoms : (M.segmentAtoms segment.firstEdge).Nonempty)
    (selection : Finset M.Atom)
    (selected : (selection ∩ M.segmentAtoms segment.firstEdge).Nonempty)
    (first last : OriginalBondPort segment)
    (firstSide : M.portSide first.val = .bottom) (lastSide : M.portSide last.val = .top)
    (firstSelected : M.portAtom first.val ∈ selection)
    (lastSelected : M.portAtom last.val ∈ selection) :
    originalBondCutPortEdge path acyclic segment maximal nonemptyAtoms selection selected first =
      originalBondCutPortEdge path acyclic segment maximal nonemptyAtoms selection selected last ↔
    let coordinate := (orderedOriginalBondPortEquiv path segment).symm
    (coordinate first).val.1.val < (coordinate last).val.1.val ∧
      ∀ middle, (coordinate first).val.1.val < middle.val →
        middle.val < (coordinate last).val.1.val →
        (atomBondCountIndexEquiv path acyclic segment maximal nonemptyAtoms middle).val ∉ selection := by
  let A := originalSelectedIndices path acyclic segment maximal nonemptyAtoms selection
  let nonempty := originalSelectedIndices_nonempty path acyclic segment maximal
    nonemptyAtoms selection selected
  let coordinate := (orderedOriginalBondPortEquiv path segment).symm
  have firstChosen : portAtom (coordinate first) ∈ A := by
    change (coordinate first).val.1 ∈ originalSelectedIndices path acyclic segment maximal
      nonemptyAtoms selection
    rw [mem_originalSelectedIndices, orderedOriginalBondPortEquiv_symm_atom]
    exact firstSelected
  have lastChosen : portAtom (coordinate last) ∈ A := by
    change (coordinate last).val.1 ∈ originalSelectedIndices path acyclic segment maximal
      nonemptyAtoms selection
    rw [mem_originalSelectedIndices, orderedOriginalBondPortEquiv_symm_atom]
    exact lastSelected
  have firstOrderedSide : portSide (coordinate first) = .bottom :=
    (orderedOriginalBondPortEquiv_symm_side path segment first).trans firstSide
  have lastOrderedSide : portSide (coordinate last) = .top :=
    (orderedOriginalBondPortEquiv_symm_side path segment last).trans lastSide
  change portEdge A nonempty (coordinate first) = portEdge A nonempty (coordinate last) ↔ _
  rw [ordered_selected_opposite_fiber A nonempty (coordinate first) (coordinate last)
    firstOrderedSide lastOrderedSide firstChosen lastChosen]
  constructor
  · rintro ⟨ordered, gap⟩
    refine ⟨ordered, ?_⟩
    intro middle below above member
    exact gap middle ((mem_originalSelectedIndices path acyclic segment maximal
      nonemptyAtoms selection middle).mpr member) below above
  · rintro ⟨ordered, gap⟩
    refine ⟨ordered, ?_⟩
    intro middle member below above
    exact gap middle below above ((mem_originalSelectedIndices path acyclic segment maximal
      nonemptyAtoms selection middle).mp member)

/-- The genuine GLOBAL opposite-selected-port fiber, with the untouched
and affected representation branches both retained. No shared-class,
same-edge or selected-order certificate is an input to this classification. -/
theorem generalCut_selected_port_fiber {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (selection : Finset M.Atom) (first last : M.Port)
    (firstSide : M.portSide first = .bottom) (lastSide : M.portSide last = .top)
    (firstSelected : M.portAtom first ∈ selection) (lastSelected : M.portAtom last ∈ selection) :
    (generalCutIncidence path acyclic selection).portEdge first =
        (generalCutIncidence path acyclic selection).portEdge last ↔
    (∃ edge : UntouchedOriginalEdge path selection,
      M.portEdge first = edge.val ∧ M.portEdge last = edge.val) ∨
    (∃ (edgeClass : AffectedOriginalClass path selection)
        (firstLocal lastLocal : OriginalBondPort (canonicalOriginalSegment path edgeClass.val)),
      firstLocal.val = first ∧ lastLocal.val = last ∧
      let coordinate := (orderedOriginalBondPortEquiv path
        (canonicalOriginalSegment path edgeClass.val)).symm
      (coordinate firstLocal).val.1.val < (coordinate lastLocal).val.1.val ∧
        ∀ middle, (coordinate firstLocal).val.1.val < middle.val →
          middle.val < (coordinate lastLocal).val.1.val →
          (atomBondCountIndexEquiv path acyclic (canonicalOriginalSegment path edgeClass.val)
            (canonicalOriginalSegment_isMaximal path edgeClass.val)
            (affectedClass_atoms_nonempty path selection edgeClass) middle).val ∉ selection) := by
  change (generalCutRaw path acyclic selection).portEdge first =
    (generalCutRaw path acyclic selection).portEdge last ↔ _
  constructor
  · intro same
    obtain ⟨untouched | ⟨edgeClass, edge⟩, named⟩ :=
      (generalCutEdgeNaming path acyclic selection).surjective
        ((generalCutRaw path acyclic selection).portEdge first)
    · exact Or.inl ⟨untouched,
        (generalCutRaw_untouched_fiber path acyclic selection untouched first).mp named.symm,
        (generalCutRaw_untouched_fiber path acyclic selection untouched last).mp
          (same.symm.trans named.symm)⟩
    · obtain ⟨firstLocal, firstDecode, firstIncident⟩ :=
        (generalCutRaw_affected_fiber path acyclic selection edgeClass edge first).mp named.symm
      obtain ⟨lastLocal, lastDecode, lastIncident⟩ :=
        (generalCutRaw_affected_fiber path acyclic selection edgeClass edge last).mp
          (same.symm.trans named.symm)
      have localSame := firstIncident.trans lastIncident.symm
      have firstLocalSide : M.portSide firstLocal.val = .bottom := firstDecode.symm ▸ firstSide
      have lastLocalSide : M.portSide lastLocal.val = .top := lastDecode.symm ▸ lastSide
      have firstLocalSelected : M.portAtom firstLocal.val ∈ selection := firstDecode.symm ▸ firstSelected
      have lastLocalSelected : M.portAtom lastLocal.val ∈ selection := lastDecode.symm ▸ lastSelected
      exact Or.inr ⟨edgeClass, firstLocal, lastLocal, firstDecode, lastDecode,
        (original_selected_port_fiber path acyclic (canonicalOriginalSegment path edgeClass.val)
          (canonicalOriginalSegment_isMaximal path edgeClass.val)
          (affectedClass_atoms_nonempty path selection edgeClass) selection
          (affectedClass_selected_nonempty path selection edgeClass)
          firstLocal lastLocal firstLocalSide lastLocalSide firstLocalSelected lastLocalSelected).mp
            localSame⟩
  · rintro (⟨untouched, firstEdge, lastEdge⟩ |
      ⟨edgeClass, firstLocal, lastLocal, firstDecode, lastDecode, ordered⟩)
    · exact ((generalCutRaw_untouched_fiber path acyclic selection untouched first).mpr firstEdge).trans
        ((generalCutRaw_untouched_fiber path acyclic selection untouched last).mpr lastEdge).symm
    · have firstLocalSide : M.portSide firstLocal.val = .bottom := firstDecode.symm ▸ firstSide
      have lastLocalSide : M.portSide lastLocal.val = .top := lastDecode.symm ▸ lastSide
      have firstLocalSelected : M.portAtom firstLocal.val ∈ selection := firstDecode.symm ▸ firstSelected
      have lastLocalSelected : M.portAtom lastLocal.val ∈ selection := lastDecode.symm ▸ lastSelected
      have localSame :=
        (original_selected_port_fiber path acyclic (canonicalOriginalSegment path edgeClass.val)
          (canonicalOriginalSegment_isMaximal path edgeClass.val)
          (affectedClass_atoms_nonempty path selection edgeClass) selection
          (affectedClass_selected_nonempty path selection edgeClass)
          firstLocal lastLocal firstLocalSide lastLocalSide firstLocalSelected lastLocalSelected).mpr
            ordered
      have firstWhole := generalCutRaw_portEdge_affected path acyclic selection ⟨edgeClass, firstLocal⟩
      have lastWhole := generalCutRaw_portEdge_affected path acyclic selection ⟨edgeClass, lastLocal⟩
      rw [firstDecode] at firstWhole
      rw [lastDecode] at lastWhole
      rw [firstWhole, lastWhole]
      exact congrArg (fun localEdge => generalCutEdgeNaming path acyclic selection
        (Sum.inr ⟨edgeClass, localEdge⟩)) localSame

end

end Boltzmann.Molecule.ActualSelectedCutPortFiber
