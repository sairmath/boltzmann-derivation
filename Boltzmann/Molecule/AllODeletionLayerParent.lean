module

public import Boltzmann.Molecule.AllODeletionNormalForm
public import Boltzmann.Molecule.LayerCSkeletonBondCAnchors
public import Boltzmann.Molecule.ODeletionOverlappingSiteClassification

/-!
# Actual AllO parent bonds with both C-anchors in one original layer

A maximal O-serial segment between two C-atoms of the same physical layer
stays in that layer. This follows from the original parent-layer
monotonicity along the oriented segment. It is not an unrestricted
ambient-to-layer reachability assertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AllODeletion
open Classical
noncomputable section

private theorem layer_le_of_serial_path
    (data : MoleculeData) (h : data.WellFormed)
    {first last : data.incidence.Edge}
    (path : Relation.ReflTransGen data.incidence.OSerialNext first last)
    {lower upper : data.incidence.Atom}
    (lowerAt : data.incidence.EdgeAtAtomOnSide lower .top first)
    (upperAt : data.incidence.EdgeAtAtomOnSide upper .bottom last) :
    (data.layers.atomLayer lower).1 ≤ (data.layers.atomLayer upper).1 := by
  induction path generalizing upper with
  | refl =>
      exact h.parentLayersMonotone ⟨_,
        h.linePathWellFormed.edgeForm_eq_bond_of_bottom_top_incidence upperAt lowerAt,
        upperAt, lowerAt⟩
  | @tail middle last _ next ih =>
      obtain ⟨atom, _kind, bottom, top, _owner⟩ := next
      exact (ih bottom).trans (h.parentLayersMonotone ⟨_,
        h.linePathWellFormed.edgeForm_eq_bond_of_bottom_top_incidence upperAt top,
        upperAt, top⟩)

private theorem sameLayer_of_serial_path
    (data : MoleculeData) (h : data.WellFormed)
    {first last : data.incidence.Edge}
    (path : Relation.ReflTransGen data.incidence.OSerialNext first last)
    {lower upper : data.incidence.Atom}
    (lowerAt : data.incidence.EdgeAtAtomOnSide lower .top first)
    (upperAt : data.incidence.EdgeAtAtomOnSide upper .bottom last)
    (layer : AtomLayer data.layers.bounds)
    (lowerLayer : data.layers.atomLayer lower = layer)
    (upperLayer : data.layers.atomLayer upper = layer) :
    data.SameLayerOvSegment layer first last := by
  induction path generalizing upper with
  | refl => exact Relation.EqvGen.refl _
  | @tail middle last prior next ih =>
      obtain ⟨atom, kind, serial⟩ := next
      have lowerBound := layer_le_of_serial_path data h prior lowerAt serial.1
      have upperBound := h.parentLayersMonotone ⟨_,
        h.linePathWellFormed.edgeForm_eq_bond_of_bottom_top_incidence upperAt serial.2.1,
        upperAt, serial.2.1⟩
      have atomLayer : data.layers.atomLayer atom = layer := by
        apply Subtype.ext
        rw [lowerLayer] at lowerBound
        rw [upperLayer] at upperBound
        exact le_antisymm upperBound lowerBound
      exact Relation.EqvGen.trans _ _ _ (ih serial.1 atomLayer)
        (Relation.EqvGen.rel _ _ ⟨atom, atomLayer, kind, Or.inl serial⟩)

private theorem sameLayer_of_cAnchors
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (lower upper : data.LayerCAtom layer)
    (first last : data.incidence.Edge)
    (lowerAt : data.incidence.EdgeAtAtomOnSide lower.1.1 .top first)
    (upperAt : data.incidence.EdgeAtAtomOnSide upper.1.1 .bottom last)
    (same : data.incidence.SameMaximalOvSegment first last) :
    data.SameLayerOvSegment layer first last := by
  let segment := data.incidence.orientedCSkeletonEdge h.linePathWellFormed
    (data.incidence.maximalOvSegmentOf first)
  have firstName : segment.firstEdge = first := data.cAnchor_firstEdge h lower.1 first lowerAt
  have lastMem : last ∈ segment.edges := by
    rw [← List.mem_toFinset]
    change last ∈ (data.incidence.orientedCSkeletonEdge h.linePathWellFormed
      (data.incidence.maximalOvSegmentOf first)).edges.toFinset
    rw [data.incidence.orientedCSkeletonEdge_toFinset]
    exact (data.incidence.mem_maximalOvSegmentEdges first last).mpr same
  obtain ⟨port, portAtom, portSide, portEdge⟩ :=
    (data.incidence.edgeAtAtomOnSide_iff upper.1.1 .bottom last).mp upperAt
  obtain ⟨next, serial⟩ := h.linePathWellFormed.exists_serialAt_portEdge
    ((data.incidence.mem_bottomPortsAt upper.1.1 port).mpr ⟨portAtom, portSide⟩)
  rw [portEdge] at serial
  have lastName : segment.lastEdge = last :=
    (data.incidence.eq_lastEdge_of_cAtom_above h.linePathWellFormed upper.1.2 serial lastMem).symm
  have path : Relation.ReflTransGen data.incidence.OSerialNext first last := by
    rw [← firstName, ← lastName]
    exact List.relationReflTransGen_of_exists_isChain segment.edges segment.chain segment.nonempty
  exact sameLayer_of_serial_path data h path lowerAt upperAt layer lower.2 upper.2

private theorem parent_iff_cSkeleton_incidence
    {source target : MoleculeData} (deletion : AllODeletion source target)
    (parent child : source.incidence.CAtom) :
    target.incidence.Parent (deletion.cAtomEquiv parent).1 (deletion.cAtomEquiv child).1 ↔
      ∃ segment : source.incidence.CSkeletonEdge,
        source.incidence.CSkeletonEdgeIncidentAtOnSide segment parent.1 .bottom ∧
        source.incidence.CSkeletonEdgeIncidentAtOnSide segment child.1 .top := by
  constructor
  · rintro ⟨edge, _form, bottom, top⟩
    let segment := deletion.cSkeletonEdgeEquiv.symm (target.incidence.maximalOvSegmentOf edge)
    refine ⟨segment, ?_, ?_⟩
    · apply (deletion.cSkeletonEdgeIncidentAtOnSide_map_iff segment parent .bottom).mp
      change target.incidence.CSkeletonEdgeIncidentAtOnSide
        (deletion.cSkeletonEdgeEquiv (deletion.cSkeletonEdgeEquiv.symm _)) _ _
      rw [Equiv.apply_symm_apply]
      exact ⟨edge, target.incidence.mem_maximalOvSegmentOf edge, bottom⟩
    · apply (deletion.cSkeletonEdgeIncidentAtOnSide_map_iff segment child .top).mp
      change target.incidence.CSkeletonEdgeIncidentAtOnSide
        (deletion.cSkeletonEdgeEquiv (deletion.cSkeletonEdgeEquiv.symm _)) _ _
      rw [Equiv.apply_symm_apply]
      exact ⟨edge, target.incidence.mem_maximalOvSegmentOf edge, top⟩
  · rintro ⟨segment, bottom, top⟩
    let image := deletion.cSkeletonEdgeEquiv segment
    let edge := deletion.target_isCMolecule.cSkeletonEdgeEquivEdge image
    have singleton : target.incidence.maximalOvSegmentOf edge = image :=
      deletion.target_isCMolecule.cSkeletonEdgeEquivEdge.symm_apply_apply image
    have bottom' : target.incidence.EdgeAtAtomOnSide (deletion.cAtomEquiv parent).1 .bottom edge := by
      apply (deletion.target_isCMolecule.cSkeletonEdgeIncidentAtOnSide_maximalOvSegmentOf_iff
        edge (deletion.cAtomEquiv parent).1 .bottom).mp
      rw [singleton]
      exact (deletion.cSkeletonEdgeIncidentAtOnSide_map_iff segment parent .bottom).mpr bottom
    have top' : target.incidence.EdgeAtAtomOnSide (deletion.cAtomEquiv child).1 .top edge := by
      apply (deletion.target_isCMolecule.cSkeletonEdgeIncidentAtOnSide_maximalOvSegmentOf_iff
        edge (deletion.cAtomEquiv child).1 .top).mp
      rw [singleton]
      exact (deletion.cSkeletonEdgeIncidentAtOnSide_map_iff segment child .top).mpr top
    exact ⟨edge, deletion.target_wellFormed.linePathWellFormed.edgeForm_eq_bond_of_bottom_top_incidence
      bottom' top', bottom', top'⟩

/-- A parent bond of a genuine AllO target between two retained C-atoms of
one original layer is precisely a same-layer original O-serial connection
between their actual bottom and top edges. Both directions retain the
original oriented C-anchors; intermediate O-atoms cannot leave the layer. -/
theorem parent_iff_original_sameLayerOvSegment
    {source target : MoleculeData} (deletion : AllODeletion source target)
    (layer : AtomLayer source.layers.bounds)
    (parent child : source.LayerCAtom layer) :
    target.incidence.Parent (deletion.cAtomEquiv parent.1).1 (deletion.cAtomEquiv child.1).1 ↔
      ∃ first last : source.incidence.Edge,
        source.incidence.EdgeAtAtomOnSide parent.1.1 .bottom first ∧
        source.incidence.EdgeAtAtomOnSide child.1.1 .top last ∧
        source.SameLayerOvSegment layer first last := by
  rw [parent_iff_cSkeleton_incidence]
  constructor
  · rintro ⟨segment, ⟨first, firstMem, bottom⟩, ⟨last, lastMem, top⟩⟩
    obtain ⟨edge, edgeName⟩ := (source.incidence.mem_maximalOvSegments segment.1).mp segment.2
    rw [← edgeName] at firstMem lastMem
    have same := source.incidence.sameMaximalOvSegment_trans
      (source.incidence.sameMaximalOvSegment_symm
        ((source.incidence.mem_maximalOvSegmentEdges edge last).mp lastMem))
      ((source.incidence.mem_maximalOvSegmentEdges edge first).mp firstMem)
    exact ⟨first, last, bottom, top,
      Relation.EqvGen.symm _ _ (sameLayer_of_cAnchors source deletion.source_wellFormed
        layer child parent last first top bottom same)⟩
  · rintro ⟨first, last, bottom, top, same⟩
    refine ⟨source.incidence.maximalOvSegmentOf first,
      ⟨first, source.incidence.mem_maximalOvSegmentOf first, bottom⟩, last, ?_, top⟩
    exact (source.incidence.mem_maximalOvSegmentEdges first last).mpr
      (source.sameMaximalOvSegment_of_sameLayerOvSegment layer same)

end
end Boltzmann.Molecule.AllODeletion
