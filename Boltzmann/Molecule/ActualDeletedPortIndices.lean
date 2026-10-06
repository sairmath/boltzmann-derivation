module

public import Boltzmann.Molecule.ActualDeletedSelectedOrder
public import Boltzmann.Molecule.OriginalSelectedAdjacentPorts

/-!
# Literal port-index transport through actual O deletion

The original port's maximal class is mapped by the certified deletion.
Its target canonical index is exactly the retained source index map, proved
by decoding the SAME port atom. Strict order and empty selected intervals
then transport for real ports, including classes which cease to be affected.
This supplies the actual fiber comparison, not a measure or anchor identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualDeletedPortIndices

open Classical RawIncidence.OvSegment
open RawIncidence.OvSegment.AffectedSegmentPorts
open ActualDeletedSelectedOrder OriginalSelectedAdjacentPorts ActualDeletedCutAtomPortEquiv

noncomputable section

/-- Actual retained ports belong to the actual mapped maximal class. -/
theorem mapped_port_member {source target : MoleculeData}
    (deletion : ODeletion source target) (segment : source.incidence.CSkeletonEdge)
    (port : RetainedODeletionPort deletion.site)
    (member : source.incidence.portEdge port.val ∈ segment.val) :
    target.incidence.portEdge (deletion.portEquiv port) ∈
      (deletion.cSkeletonEdgeEquiv segment).val := by
  rw [source.incidence.eq_maximalOvSegmentOf_of_mem segment member,
    deletion.cSkeletonEdgeEquiv_maximalOvSegmentOf, deletion.portEdge_map]
  exact target.incidence.mem_maximalOvSegmentOf _

private def retainedPortIndex {source target : MoleculeData}
    (deletion : ODeletion source target) (segment : source.incidence.CSkeletonEdge)
    (port : RetainedODeletionPort deletion.site)
    (member : source.incidence.portEdge port.val ∈ segment.val) :
    {index : Fin (atomsHighToLow (canonicalOriginalSegment
      deletion.sourceWellFormed.linePathWellFormed segment)).length //
      (atomListIndexEquiv deletion.sourceWellFormed.linePathWellFormed
        deletion.sourceWellFormed.parentAcyclic _ (canonicalOriginalSegment_isMaximal _ _)
        index).val ≠ deletion.site.atom} :=
  ⟨originalPortIndex deletion.sourceWellFormed.linePathWellFormed
    deletion.sourceWellFormed.parentAcyclic segment port.val member, by
      rw [originalPortIndex_decode]
      exact port.property⟩

/-- The target reader commutes with the genuine retained canonical index
map. No port/class/index alignment certificate is an input. -/
theorem originalPortIndex_map {source target : MoleculeData}
    (deletion : ODeletion source target) (segment : source.incidence.CSkeletonEdge)
    (port : RetainedODeletionPort deletion.site)
    (member : source.incidence.portEdge port.val ∈ segment.val) :
    originalPortIndex deletion.targetWellFormed.linePathWellFormed
        deletion.targetWellFormed.parentAcyclic (deletion.cSkeletonEdgeEquiv segment)
        (deletion.portEquiv port) (mapped_port_member deletion segment port member) =
      retainedClassIndexEquiv deletion segment (retainedPortIndex deletion segment port member) := by
  apply (atomListIndexEquiv deletion.targetWellFormed.linePathWellFormed
    deletion.targetWellFormed.parentAcyclic _ (canonicalOriginalSegment_isMaximal _ _)).injective
  apply Subtype.ext
  rw [originalPortIndex_decode, retainedClassIndexEquiv_decode, deletion.portAtom_map]
  apply congrArg deletion.atomEquiv
  apply Subtype.ext
  exact (originalPortIndex_decode deletion.sourceWellFormed.linePathWellFormed
    deletion.sourceWellFormed.parentAcyclic segment port.val member).symm

/-- Strict order of the literal retained port atoms is preserved and
reflected, not inferred from cardinalities of the two classes. -/
theorem originalPortIndex_lt_iff {source target : MoleculeData}
    (deletion : ODeletion source target) (segment : source.incidence.CSkeletonEdge)
    (first last : RetainedODeletionPort deletion.site)
    (firstMember : source.incidence.portEdge first.val ∈ segment.val)
    (lastMember : source.incidence.portEdge last.val ∈ segment.val) :
    (originalPortIndex deletion.targetWellFormed.linePathWellFormed
      deletion.targetWellFormed.parentAcyclic (deletion.cSkeletonEdgeEquiv segment)
      (deletion.portEquiv first) (mapped_port_member deletion segment first firstMember)).val <
    (originalPortIndex deletion.targetWellFormed.linePathWellFormed
      deletion.targetWellFormed.parentAcyclic (deletion.cSkeletonEdgeEquiv segment)
      (deletion.portEquiv last) (mapped_port_member deletion segment last lastMember)).val ↔
    (originalPortIndex deletion.sourceWellFormed.linePathWellFormed
      deletion.sourceWellFormed.parentAcyclic segment first.val firstMember).val <
    (originalPortIndex deletion.sourceWellFormed.linePathWellFormed
      deletion.sourceWellFormed.parentAcyclic segment last.val lastMember).val := by
  rw [originalPortIndex_map deletion segment first firstMember,
    originalPortIndex_map deletion segment last lastMember]
  exact retainedClassIndexEquiv_lt_iff deletion segment _ _

/-- The complete actual selected-gap condition between retained ports is
the SAME condition before and after deleting an unselected original atom.
All original class indices are quantified, not just bond interior indices. -/
theorem originalPortIndex_selected_gap_iff {source target : MoleculeData}
    (deletion : ODeletion source target) (segment : source.incidence.CSkeletonEdge)
    (selection : Finset source.incidence.Atom) (outside : deletion.site.atom ∉ selection)
    (first last : RetainedODeletionPort deletion.site)
    (firstMember : source.incidence.portEdge first.val ∈ segment.val)
    (lastMember : source.incidence.portEdge last.val ∈ segment.val) :
    let sourceSegment := canonicalOriginalSegment deletion.sourceWellFormed.linePathWellFormed segment
    let targetSegment := canonicalOriginalSegment deletion.targetWellFormed.linePathWellFormed
      (deletion.cSkeletonEdgeEquiv segment)
    (∀ middle,
      (originalPortIndex deletion.targetWellFormed.linePathWellFormed
        deletion.targetWellFormed.parentAcyclic (deletion.cSkeletonEdgeEquiv segment)
        (deletion.portEquiv first) (mapped_port_member deletion segment first firstMember)).val < middle.val →
      middle.val < (originalPortIndex deletion.targetWellFormed.linePathWellFormed
        deletion.targetWellFormed.parentAcyclic (deletion.cSkeletonEdgeEquiv segment)
        (deletion.portEquiv last) (mapped_port_member deletion segment last lastMember)).val →
      (atomListIndexEquiv deletion.targetWellFormed.linePathWellFormed
        deletion.targetWellFormed.parentAcyclic targetSegment
        (canonicalOriginalSegment_isMaximal _ _) middle).val ∉ targetSelection deletion selection) ↔
    (∀ middle,
      (originalPortIndex deletion.sourceWellFormed.linePathWellFormed
        deletion.sourceWellFormed.parentAcyclic segment first.val firstMember).val < middle.val →
      middle.val < (originalPortIndex deletion.sourceWellFormed.linePathWellFormed
        deletion.sourceWellFormed.parentAcyclic segment last.val lastMember).val →
      (atomListIndexEquiv deletion.sourceWellFormed.linePathWellFormed
        deletion.sourceWellFormed.parentAcyclic sourceSegment
        (canonicalOriginalSegment_isMaximal _ _) middle).val ∉ selection) := by
  dsimp only
  rw [originalPortIndex_map deletion segment first firstMember,
    originalPortIndex_map deletion segment last lastMember]
  exact selected_interval_empty_iff deletion segment selection outside
    (retainedPortIndex deletion segment first firstMember)
    (retainedPortIndex deletion segment last lastMember)

end

end Boltzmann.Molecule.ActualDeletedPortIndices
