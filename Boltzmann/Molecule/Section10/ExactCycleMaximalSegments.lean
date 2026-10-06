module

public import Boltzmann.Molecule.Section10.ExactCycleSegmentCarriers

/-!
# The exact finite maximal-ov-segment partition of a genuine layer cycle

Proposition 10.4(3), locked source pages 96--97. The finite blocks are the
actual ambient maximal ov-segment identities. Their literal edge sets form
a disjoint partition of the original cycle edges. Every block has original
C-atoms at both ends, still on the same cycle and in the same layer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

variable (data : MoleculeData) (hdata : data.WellFormed)

/-- Cutting the original finite cycle at its C-atoms yields these actual
maximal ov-segment identities, rather than abstract edge placeholders. -/
def ExactLayerBondCycle.maximalSegments
    {layer : AtomLayer data.layers.bounds} (cycle : data.ExactLayerBondCycle layer) :
    Finset data.incidence.MaximalOvSegment := by
  classical
  exact (cycle.edgeSet data).image data.incidence.maximalOvSegmentOf

/-- Every selected maximal segment is contained in the original cycle. -/
theorem ExactLayerBondCycle.maximalSegment_subset
    {layer : AtomLayer data.layers.bounds} (cycle : data.ExactLayerBondCycle layer)
    (forest : data.ExactLayerClusterGraphIsForest hdata layer)
    {segment : data.incidence.MaximalOvSegment}
    (selected : segment ∈ cycle.maximalSegments data) :
    segment.1 ⊆ cycle.edgeSet data := by
  classical
  obtain ⟨edge, member, rfl⟩ := Finset.mem_image.mp selected
  exact cycle.maximalOvSegmentEdges_subset data hdata forest member

/-- Expanding the actual finite segment blocks recovers exactly the
original edge identities of the cycle, with neither loss nor added edges. -/
theorem ExactLayerBondCycle.edgeSet_eq_biUnion_maximalSegments
    {layer : AtomLayer data.layers.bounds} (cycle : data.ExactLayerBondCycle layer)
    (forest : data.ExactLayerClusterGraphIsForest hdata layer) :
    cycle.edgeSet data = (cycle.maximalSegments data).biUnion Subtype.val := by
  classical
  ext edge
  constructor
  · intro member
    apply Finset.mem_biUnion.mpr
    exact ⟨data.incidence.maximalOvSegmentOf edge,
      Finset.mem_image.mpr ⟨edge, member, rfl⟩,
      data.incidence.mem_maximalOvSegmentOf edge⟩
  · intro member
    obtain ⟨segment, selected, included⟩ := Finset.mem_biUnion.mp member
    exact cycle.maximalSegment_subset data hdata forest selected included

/-- Distinct selected maximal segments have disjoint ORIGINAL edge sets. -/
theorem ExactLayerBondCycle.maximalSegments_disjoint
    {layer : AtomLayer data.layers.bounds} (_cycle : data.ExactLayerBondCycle layer)
    (first second : data.incidence.MaximalOvSegment) (different : first ≠ second) :
    Disjoint first.1 second.1 :=
  data.incidence.disjoint_of_mem_maximalOvSegments_of_ne first.2 second.2
    (fun same => different (Subtype.ext same))

/-- The canonical first and last edges of each selected maximal segment
are genuinely bounded by original C-atoms on the same original cycle. -/
theorem ExactLayerBondCycle.maximalSegment_C_endpoints
    {layer : AtomLayer data.layers.bounds} (cycle : data.ExactLayerBondCycle layer)
    (forest : data.ExactLayerClusterGraphIsForest hdata layer)
    {segment : data.incidence.MaximalOvSegment}
    (selected : segment ∈ cycle.maximalSegments data) :
    ∃ lower upper : data.LayerCAtom layer,
      lower.1.1 ∈ cycle.atomSet data ∧ upper.1.1 ∈ cycle.atomSet data ∧
        data.incidence.EdgeAtAtomOnSide lower.1.1 .top
          (data.incidence.orientedCSkeletonEdge hdata.linePathWellFormed segment).firstEdge ∧
        data.incidence.EdgeAtAtomOnSide upper.1.1 .bottom
          (data.incidence.orientedCSkeletonEdge hdata.linePathWellFormed segment).lastEdge := by
  let oriented := data.incidence.orientedCSkeletonEdge hdata.linePathWellFormed segment
  have maximal := data.incidence.orientedCSkeletonEdge_isMaximal hdata.linePathWellFormed segment
  have firstMem : oriented.firstEdge ∈ segment.1 := by
    rw [← data.incidence.orientedCSkeletonEdge_toFinset hdata.linePathWellFormed segment]
    exact List.mem_toFinset.mpr oriented.firstEdge_mem
  have lastMem : oriented.lastEdge ∈ segment.1 := by
    rw [← data.incidence.orientedCSkeletonEdge_toFinset hdata.linePathWellFormed segment]
    exact List.mem_toFinset.mpr oriented.lastEdge_mem
  have subset := cycle.maximalSegment_subset data hdata forest selected
  obtain ⟨lower, _firstUpper, lowerMem, _, lowerInc, _⟩ :=
    cycle.edge_endpoints data (subset firstMem)
  obtain ⟨_lastLower, upper, _, upperMem, _, upperInc⟩ :=
    cycle.edge_endpoints data (subset lastMem)
  have lowerKind := maximal.atomKind_eq_C_of_top_incidence_firstEdge
    hdata.linePathWellFormed lowerInc
  have upperKind := maximal.atomKind_eq_C_of_bottom_incidence_lastEdge
    hdata.linePathWellFormed upperInc
  exact ⟨⟨⟨lower, lowerKind⟩, cycle.atomSet_layer data lowerMem⟩,
    ⟨⟨upper, upperKind⟩, cycle.atomSet_layer data upperMem⟩,
    lowerMem, upperMem, lowerInc, upperInc⟩

/-- The full canonical edge list of a cycle block passes only through
O-atoms of this same layer; ambient segment membership is not silently
substituted for layer-restricted ov-segment connectivity. -/
theorem ExactLayerBondCycle.maximalSegment_sameLayer
    {layer : AtomLayer data.layers.bounds} (cycle : data.ExactLayerBondCycle layer)
    (forest : data.ExactLayerClusterGraphIsForest hdata layer)
    {segment : data.incidence.MaximalOvSegment}
    (selected : segment ∈ cycle.maximalSegments data) :
    data.SameLayerOvSegment layer
      (data.incidence.orientedCSkeletonEdge hdata.linePathWellFormed segment).firstEdge
      (data.incidence.orientedCSkeletonEdge hdata.linePathWellFormed segment).lastEdge := by
  let oriented := data.incidence.orientedCSkeletonEdge hdata.linePathWellFormed segment
  have firstMem : oriented.firstEdge ∈ cycle.edgeSet data := by
    apply cycle.maximalSegment_subset data hdata forest selected
    rw [← data.incidence.orientedCSkeletonEdge_toFinset hdata.linePathWellFormed segment]
    exact List.mem_toFinset.mpr oriented.firstEdge_mem
  have step {first second : data.incidence.Edge}
      (next : data.incidence.OSerialNext first second)
      (prior : first ∈ cycle.edgeSet data ∧
        data.SameLayerOvSegment layer oriented.firstEdge first) :
      second ∈ cycle.edgeSet data ∧
        data.SameLayerOvSegment layer oriented.firstEdge second := by
    obtain ⟨atom, kind, serial⟩ := next
    have atomMem := cycle.atom_mem_of_edge_incidence data hdata prior.1 serial.1
    exact ⟨cycle.edgeSet_closed_oSerialAdjacent data hdata forest prior.1
        (Or.inl ⟨atom, kind, serial⟩),
      Relation.EqvGen.trans _ _ _ prior.2
        (Relation.EqvGen.rel _ _
          ⟨atom, cycle.atomSet_layer data atomMem, kind, Or.inl serial⟩)⟩
  exact (List.IsChain.induction
    (fun edge => edge ∈ cycle.edgeSet data ∧
      data.SameLayerOvSegment layer oriented.firstEdge edge)
    oriented.edges oriented.chain (fun {_ _} next prior => step next prior)
    (fun _ => ⟨firstMem, Relation.EqvGen.refl _⟩)
    oriented.lastEdge oriented.lastEdge_mem).2

end

end Boltzmann.Molecule.MoleculeData
