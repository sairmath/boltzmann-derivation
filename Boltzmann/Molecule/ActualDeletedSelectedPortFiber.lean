module

public import Boltzmann.Molecule.ActualDeletedPortIndices
public import Boltzmann.Molecule.CanonicalSelectedCutPortFiber
public import Boltzmann.Molecule.ActualCutClassReflection

/-!
# Actual selected cut-port fibers before and after O deletion

Delete an original unselected O site, and apply the actual general cut to
the SAME retained selection. The certified retained port map preserves and
reflects the full selected-port edge fibers. No same-class, side, order,
affectedness or edge-alignment certificate is supplied: those are derived
from literal readers and the original path certificates.
This is the nonempty free-edge quotient input, not a source-measure claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualDeletedSelectedPortFiber

open Classical RawIncidence.OvSegment
open RawIncidence.OvSegment.GeneralCutLinePath
open ActualDeletedCutAtomPortEquiv ActualDeletedPortIndices CanonicalSelectedCutPortFiber

noncomputable section

private theorem selected_map {source target : MoleculeData}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (port : RetainedODeletionPort deletion.site)
    (selected : source.incidence.portAtom port.val ∈ selection) :
    target.incidence.portAtom (deletion.portEquiv port) ∈ targetSelection deletion selection := by
  rw [deletion.portAtom_map]
  simpa only [targetSelection, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.symm_apply_apply] using selected

private theorem class_map {source target : MoleculeData}
    (deletion : ODeletion source target) (port : RetainedODeletionPort deletion.site) :
    target.incidence.maximalOvSegmentOf (target.incidence.portEdge (deletion.portEquiv port)) =
      deletion.cSkeletonEdgeEquiv (source.incidence.maximalOvSegmentOf
        (source.incidence.portEdge port.val)) := by
  rw [deletion.portEdge_map, deletion.cSkeletonEdgeEquiv_maximalOvSegmentOf]

private theorem cut_same_class {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (selection : Finset M.Atom) (first last : M.Port)
    (same : (generalCutIncidence path acyclic selection).portEdge first =
      (generalCutIncidence path acyclic selection).portEdge last) :
    M.maximalOvSegmentOf (M.portEdge first) = M.maximalOvSegmentOf (M.portEdge last) := by
  exact (ActualCutClassReflection.originalClass_port path acyclic selection first).symm.trans
    ((congrArg (ActualCutClassReflection.originalClass path acyclic selection) same).trans
      (ActualCutClassReflection.originalClass_port path acyclic selection last))

private theorem opposite_same_class_iff {source target : MoleculeData}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (outside : deletion.site.atom ∉ selection) (segment : source.incidence.CSkeletonEdge)
    (first last : RetainedODeletionPort deletion.site)
    (firstMember : source.incidence.portEdge first.val ∈ segment.val)
    (lastMember : source.incidence.portEdge last.val ∈ segment.val)
    (firstSide : source.incidence.portSide first.val = .bottom)
    (lastSide : source.incidence.portSide last.val = .top)
    (firstSelected : source.incidence.portAtom first.val ∈ selection)
    (lastSelected : source.incidence.portAtom last.val ∈ selection) :
    (generalCutIncidence deletion.targetWellFormed.linePathWellFormed
      deletion.targetWellFormed.parentAcyclic (targetSelection deletion selection)).portEdge
        (deletion.portEquiv first) =
    (generalCutIncidence deletion.targetWellFormed.linePathWellFormed
      deletion.targetWellFormed.parentAcyclic (targetSelection deletion selection)).portEdge
        (deletion.portEquiv last) ↔
    (generalCutIncidence deletion.sourceWellFormed.linePathWellFormed
      deletion.sourceWellFormed.parentAcyclic selection).portEdge first.val =
    (generalCutIncidence deletion.sourceWellFormed.linePathWellFormed
      deletion.sourceWellFormed.parentAcyclic selection).portEdge last.val := by
  rw [selected_port_fiber_iff deletion.targetWellFormed.linePathWellFormed
    deletion.targetWellFormed.parentAcyclic (targetSelection deletion selection)
    (deletion.cSkeletonEdgeEquiv segment) (deletion.portEquiv first) (deletion.portEquiv last)
    (mapped_port_member deletion segment first firstMember)
    (mapped_port_member deletion segment last lastMember)
    ((deletion.portSide_map first).trans firstSide) ((deletion.portSide_map last).trans lastSide)
    (selected_map deletion selection first firstSelected) (selected_map deletion selection last lastSelected),
    selected_port_fiber_iff deletion.sourceWellFormed.linePathWellFormed
    deletion.sourceWellFormed.parentAcyclic selection segment first.val last.val
    firstMember lastMember firstSide lastSide firstSelected lastSelected]
  exact and_congr
    (originalPortIndex_lt_iff deletion segment first last firstMember lastMember)
    (originalPortIndex_selected_gap_iff deletion segment selection outside
      first last firstMember lastMember)

private theorem same_side_iff {source target : MoleculeData}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (first last : RetainedODeletionPort deletion.site)
    (sides : source.incidence.portSide first.val = source.incidence.portSide last.val) :
    (generalCutIncidence deletion.targetWellFormed.linePathWellFormed
      deletion.targetWellFormed.parentAcyclic (targetSelection deletion selection)).portEdge
        (deletion.portEquiv first) =
    (generalCutIncidence deletion.targetWellFormed.linePathWellFormed
      deletion.targetWellFormed.parentAcyclic (targetSelection deletion selection)).portEdge
        (deletion.portEquiv last) ↔
    (generalCutIncidence deletion.sourceWellFormed.linePathWellFormed
      deletion.sourceWellFormed.parentAcyclic selection).portEdge first.val =
    (generalCutIncidence deletion.sourceWellFormed.linePathWellFormed
      deletion.sourceWellFormed.parentAcyclic selection).portEdge last.val := by
  let original := generalCutIncidence deletion.sourceWellFormed.linePathWellFormed
    deletion.sourceWellFormed.parentAcyclic selection
  let reduced := generalCutIncidence deletion.targetWellFormed.linePathWellFormed
    deletion.targetWellFormed.parentAcyclic (targetSelection deletion selection)
  constructor
  · intro same
    have mappedSides : reduced.portSide (deletion.portEquiv first) =
        reduced.portSide (deletion.portEquiv last) :=
      (deletion.portSide_map first).trans (sides.trans (deletion.portSide_map last).symm)
    have ports := reduced.port_eq_of_portEdge_of_portSide
      (generalCutIncidence_linePathWellFormed _ _ _) same mappedSides rfl rfl
    exact congrArg (fun p : RetainedODeletionPort deletion.site => original.portEdge p.val)
      (deletion.portEquiv.injective ports)
  · intro same
    have ports := original.port_eq_of_portEdge_of_portSide
      (generalCutIncidence_linePathWellFormed _ _ _) same sides rfl rfl
    exact congrArg (fun p : RetainedODeletionPort deletion.site => reduced.portEdge
      (deletion.portEquiv p)) (Subtype.ext ports)

/-- The full actual selected-port fiber equivalence. This removes supplied
same-class and side premises from the cut/deletion edge correspondence,
including classes which become untouched when the deleted site disappears. -/
theorem retained_selected_port_fiber_iff {source target : MoleculeData}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (outside : deletion.site.atom ∉ selection)
    (first last : RetainedODeletionPort deletion.site)
    (firstSelected : source.incidence.portAtom first.val ∈ selection)
    (lastSelected : source.incidence.portAtom last.val ∈ selection) :
    (generalCutIncidence deletion.targetWellFormed.linePathWellFormed
      deletion.targetWellFormed.parentAcyclic (targetSelection deletion selection)).portEdge
        (deletion.portEquiv first) =
    (generalCutIncidence deletion.targetWellFormed.linePathWellFormed
      deletion.targetWellFormed.parentAcyclic (targetSelection deletion selection)).portEdge
        (deletion.portEquiv last) ↔
    (generalCutIncidence deletion.sourceWellFormed.linePathWellFormed
      deletion.sourceWellFormed.parentAcyclic selection).portEdge first.val =
    (generalCutIncidence deletion.sourceWellFormed.linePathWellFormed
      deletion.sourceWellFormed.parentAcyclic selection).portEdge last.val := by
  by_cases classes : source.incidence.maximalOvSegmentOf (source.incidence.portEdge first.val) =
      source.incidence.maximalOvSegmentOf (source.incidence.portEdge last.val)
  · let segment := source.incidence.maximalOvSegmentOf (source.incidence.portEdge first.val)
    have firstMember : source.incidence.portEdge first.val ∈ segment.val :=
      source.incidence.mem_maximalOvSegmentOf _
    have lastMember : source.incidence.portEdge last.val ∈ segment.val := by
      change source.incidence.portEdge last.val ∈
        (source.incidence.maximalOvSegmentOf (source.incidence.portEdge first.val)).val
      rw [classes]
      exact source.incidence.mem_maximalOvSegmentOf _
    cases firstSide : source.incidence.portSide first.val with
    | bottom =>
      cases lastSide : source.incidence.portSide last.val with
      | bottom => exact same_side_iff deletion selection first last (firstSide.trans lastSide.symm)
      | top =>
          exact opposite_same_class_iff deletion selection outside segment first last
            firstMember lastMember firstSide lastSide firstSelected lastSelected
    | top =>
      cases lastSide : source.incidence.portSide last.val with
      | top => exact same_side_iff deletion selection first last (firstSide.trans lastSide.symm)
      | bottom =>
        exact eq_comm.trans ((opposite_same_class_iff deletion selection outside segment last first
          lastMember firstMember lastSide firstSide lastSelected firstSelected).trans eq_comm)
  · constructor
    · intro same
      have targetClasses := cut_same_class deletion.targetWellFormed.linePathWellFormed
        deletion.targetWellFormed.parentAcyclic (targetSelection deletion selection)
        (deletion.portEquiv first) (deletion.portEquiv last) same
      rw [class_map, class_map] at targetClasses
      exact (classes (deletion.cSkeletonEdgeEquiv.injective targetClasses)).elim
    · intro same
      exact (classes (cut_same_class deletion.sourceWellFormed.linePathWellFormed
        deletion.sourceWellFormed.parentAcyclic selection first.val last.val same)).elim

end

end Boltzmann.Molecule.ActualDeletedSelectedPortFiber
