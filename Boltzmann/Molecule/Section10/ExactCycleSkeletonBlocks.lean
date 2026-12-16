module

public import Boltzmann.Molecule.Section10.ExactCycleMaximalSegments

/-!
# Actual layer C-skeleton bonds forming a genuine original cycle

Proposition 10.4(3), locked source pages 96--97. Each finite maximal
ov-segment block is packaged as the EXISTING LayerCSkeletonBond with the
same literal segment identity. Both original C-endpoints lie on the cycle
and belong to the exact cluster of one actual C-atom of that cycle.
The previously proved disjoint finite edge partition supplies coverage.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

variable (data : MoleculeData) (hdata : data.WellFormed)

/-- Every actual maximal cycle block is an original layer C-skeleton bond
with both endpoint atoms still on the literal cycle. -/
theorem ExactLayerBondCycle.maximalSegment_layerBond
    {layer : AtomLayer data.layers.bounds} (cycle : data.ExactLayerBondCycle layer)
    (forest : data.ExactLayerClusterGraphIsForest hdata layer)
    {segment : data.incidence.MaximalOvSegment}
    (selected : segment ∈ cycle.maximalSegments data) :
    ∃ bond : data.LayerCSkeletonBond hdata layer,
      bond.1.1 = segment ∧
        (data.layerCSkeletonBondLowerEndpoint hdata layer bond).1.1 ∈ cycle.atomSet data ∧
        (data.layerCSkeletonBondUpperEndpoint hdata layer bond).1.1 ∈ cycle.atomSet data := by
  obtain ⟨lower, upper, lowerMem, upperMem, lowerInc, upperInc⟩ :=
    cycle.maximalSegment_C_endpoints data hdata forest selected
  let oriented := data.incidence.orientedCSkeletonEdge hdata.linePathWellFormed segment
  have same := cycle.maximalSegment_sameLayer data hdata forest selected
  let bond := data.layerCSkeletonBondOfCAnchors hdata layer lower upper
    oriented.firstEdge oriented.lastEdge lowerInc upperInc same
  have firstMem : oriented.firstEdge ∈ segment.1 := by
    rw [← data.incidence.orientedCSkeletonEdge_toFinset hdata.linePathWellFormed segment]
    exact List.mem_toFinset.mpr oriented.firstEdge_mem
  have segmentEq : data.incidence.maximalOvSegmentOf oriented.firstEdge = segment :=
    (data.incidence.existsUnique_maximalOvSegment oriented.firstEdge).unique
      (data.incidence.mem_maximalOvSegmentOf oriented.firstEdge) firstMem
  refine ⟨bond, ?_, ?_, ?_⟩
  · exact segmentEq
  · simpa only [bond, layerCSkeletonBondOfCAnchors_lowerEndpoint] using lowerMem
  · simpa only [bond, layerCSkeletonBondOfCAnchors_upperEndpoint] using upperMem

/-- The existing layer skeleton bond carried by a selected maximal cycle
block. Its existence and endpoint incidences were proved above. -/
def ExactLayerBondCycle.segmentBond
    {layer : AtomLayer data.layers.bounds} (cycle : data.ExactLayerBondCycle layer)
    (forest : data.ExactLayerClusterGraphIsForest hdata layer)
    (segment : {segment : data.incidence.MaximalOvSegment //
      segment ∈ cycle.maximalSegments data}) :
    data.LayerCSkeletonBond hdata layer :=
  (cycle.maximalSegment_layerBond data hdata forest segment.2).choose

/-- Packaging a cycle block preserves the exact maximal-segment identity. -/
@[simp] theorem ExactLayerBondCycle.segmentBond_segment
    {layer : AtomLayer data.layers.bounds} (cycle : data.ExactLayerBondCycle layer)
    (forest : data.ExactLayerClusterGraphIsForest hdata layer)
    (segment : {segment : data.incidence.MaximalOvSegment //
      segment ∈ cycle.maximalSegments data}) :
    (cycle.segmentBond data hdata forest segment).1.1 = segment.1 :=
  (cycle.maximalSegment_layerBond data hdata forest segment.2).choose_spec.1

/-- Distinct literal cycle blocks stay distinct as original layer bonds. -/
theorem ExactLayerBondCycle.segmentBond_injective
    {layer : AtomLayer data.layers.bounds} (cycle : data.ExactLayerBondCycle layer)
    (forest : data.ExactLayerClusterGraphIsForest hdata layer) :
    Function.Injective (cycle.segmentBond data hdata forest) := by
  intro first second equal
  apply Subtype.ext
  have same := congrArg (fun bond : data.LayerCSkeletonBond hdata layer => bond.1.1) equal
  simpa only [ExactLayerBondCycle.segmentBond_segment] using same

/-- Both original endpoint identities of the packaged skeleton bond
occur on the original literal cycle. -/
theorem ExactLayerBondCycle.segmentBond_endpoints_mem
    {layer : AtomLayer data.layers.bounds} (cycle : data.ExactLayerBondCycle layer)
    (forest : data.ExactLayerClusterGraphIsForest hdata layer)
    (segment : {segment : data.incidence.MaximalOvSegment //
      segment ∈ cycle.maximalSegments data}) :
    (data.layerCSkeletonBondLowerEndpoint hdata layer
        (cycle.segmentBond data hdata forest segment)).1.1 ∈ cycle.atomSet data ∧
      (data.layerCSkeletonBondUpperEndpoint hdata layer
        (cycle.segmentBond data hdata forest segment)).1.1 ∈ cycle.atomSet data :=
  (cycle.maximalSegment_layerBond data hdata forest segment.2).choose_spec.2

/-- All original C-atoms on the cycle have exactly the same actual
cluster owner, witnessed by an original C-atom on that same cycle. -/
theorem ExactLayerBondCycle.C_atoms_same_exactCluster
    {layer : AtomLayer data.layers.bounds} (cycle : data.ExactLayerBondCycle layer)
    (forest : data.ExactLayerClusterGraphIsForest hdata layer) :
    ∃ anchor : data.LayerCAtom layer,
      anchor.1.1 ∈ cycle.atomSet data ∧
        ∀ atom : data.LayerCAtom layer, atom.1.1 ∈ cycle.atomSet data →
          data.exactLayerClusterOfCAtom hdata layer atom =
            data.exactLayerClusterOfCAtom hdata layer anchor := by
  obtain ⟨cluster, _owners, atoms⟩ := cycle.single_cluster_C_atoms data hdata forest
  have allAtoms (atom : data.LayerCAtom layer) (member : atom.1.1 ∈ cycle.atomSet data) :
      data.exactLayerClusterOfCAtom hdata layer atom = cluster := by
    obtain ⟨entry, included, equal⟩ := (cycle.mem_atomSet data _).mp member
    have kind : data.incidence.atomKind entry.1 = .C := by
      simpa only [equal] using atom.1.2
    have named : (⟨⟨entry.1, kind⟩, cycle.inLayer entry included⟩ : data.LayerCAtom layer) = atom :=
      Subtype.ext (Subtype.ext equal)
    exact named ▸ atoms entry included kind
  obtain ⟨entry, included, kind⟩ := cycle.exists_C_atom data hdata forest
  let anchor : data.LayerCAtom layer := ⟨⟨entry.1, kind⟩, cycle.inLayer entry included⟩
  have anchorMem : anchor.1.1 ∈ cycle.atomSet data :=
    (cycle.mem_atomSet data _).mpr ⟨entry, included, rfl⟩
  exact ⟨anchor, anchorMem, fun atom member =>
    (allAtoms atom member).trans (allAtoms anchor anchorMem).symm⟩

/-- Every actual maximal cycle block is a literal C-skeleton bond joining
two original C-atoms in the exact cluster of one actual cycle C-anchor. -/
theorem ExactLayerBondCycle.segmentBonds_same_exactCluster
    {layer : AtomLayer data.layers.bounds} (cycle : data.ExactLayerBondCycle layer)
    (forest : data.ExactLayerClusterGraphIsForest hdata layer) :
    ∃ anchor : data.LayerCAtom layer,
      anchor.1.1 ∈ cycle.atomSet data ∧
        ∀ segment : {segment : data.incidence.MaximalOvSegment //
          segment ∈ cycle.maximalSegments data},
          data.exactLayerClusterOfCAtom hdata layer
              (data.layerCSkeletonBondLowerEndpoint hdata layer
                (cycle.segmentBond data hdata forest segment)) =
            data.exactLayerClusterOfCAtom hdata layer anchor ∧
          data.exactLayerClusterOfCAtom hdata layer
              (data.layerCSkeletonBondUpperEndpoint hdata layer
                (cycle.segmentBond data hdata forest segment)) =
            data.exactLayerClusterOfCAtom hdata layer anchor := by
  obtain ⟨anchor, anchorMem, same⟩ := cycle.C_atoms_same_exactCluster data hdata forest
  refine ⟨anchor, anchorMem, ?_⟩
  intro segment
  have endpoints := cycle.segmentBond_endpoints_mem data hdata forest segment
  exact ⟨same _ endpoints.1, same _ endpoints.2⟩

/-- The source-facing finite C-atom cut of the original cycle: its actual
maximal ov-segment blocks cover exactly the original edges, are disjoint,
and are literal layer skeleton bonds between C-atoms in one exact cluster.
Both endpoint identities occur on the original cycle. -/
theorem ExactLayerBondCycle.ovSegment_partition
    {layer : AtomLayer data.layers.bounds} (cycle : data.ExactLayerBondCycle layer)
    (forest : data.ExactLayerClusterGraphIsForest hdata layer) :
    cycle.edgeSet data = (cycle.maximalSegments data).biUnion Subtype.val ∧
      (∀ first second : data.incidence.MaximalOvSegment,
        first ≠ second → Disjoint first.1 second.1) ∧
      ∃ anchor : data.LayerCAtom layer,
        anchor.1.1 ∈ cycle.atomSet data ∧
          ∀ segment : {segment : data.incidence.MaximalOvSegment //
            segment ∈ cycle.maximalSegments data},
            ∃ bond : data.LayerCSkeletonBond hdata layer,
              bond.1.1 = segment.1 ∧
                (data.layerCSkeletonBondLowerEndpoint hdata layer bond).1.1 ∈ cycle.atomSet data ∧
                (data.layerCSkeletonBondUpperEndpoint hdata layer bond).1.1 ∈ cycle.atomSet data ∧
                data.exactLayerClusterOfCAtom hdata layer
                    (data.layerCSkeletonBondLowerEndpoint hdata layer bond) =
                  data.exactLayerClusterOfCAtom hdata layer anchor ∧
                data.exactLayerClusterOfCAtom hdata layer
                    (data.layerCSkeletonBondUpperEndpoint hdata layer bond) =
                  data.exactLayerClusterOfCAtom hdata layer anchor := by
  obtain ⟨anchor, anchorMem, owners⟩ := cycle.segmentBonds_same_exactCluster data hdata forest
  refine ⟨cycle.edgeSet_eq_biUnion_maximalSegments data hdata forest,
    cycle.maximalSegments_disjoint data, anchor, anchorMem, ?_⟩
  intro segment
  have endpoints := cycle.segmentBond_endpoints_mem data hdata forest segment
  exact ⟨cycle.segmentBond data hdata forest segment,
    cycle.segmentBond_segment data hdata forest segment,
    endpoints.1, endpoints.2, (owners segment).1, (owners segment).2⟩

end

end Boltzmann.Molecule.MoleculeData

namespace Boltzmann.Molecule.LabeledMolecule

/-- Proposition 10.4(3) on the actual maximal-segment and layer-bond
carriers for BOTH source-exact families, including the error top layer. -/
theorem exactF_or_error_layerCycle_ovSegment_partition
    (M : LabeledMolecule) {parameters : MoleculeData.Definition320Parameters}
    (member : MoleculeData.ExactIsFRepresentative parameters M ∨
      MoleculeData.ExactIsFErrorRepresentative parameters M)
    (layer : AtomLayer M.data.layers.bounds) (cycle : M.data.ExactLayerBondCycle layer) :
    cycle.edgeSet M.data = (cycle.maximalSegments M.data).biUnion Subtype.val ∧
      (∀ first second : M.data.incidence.MaximalOvSegment,
        first ≠ second → Disjoint first.1 second.1) ∧
      ∃ anchor : M.data.LayerCAtom layer,
        anchor.1.1 ∈ cycle.atomSet M.data ∧
          ∀ segment : {segment : M.data.incidence.MaximalOvSegment //
            segment ∈ cycle.maximalSegments M.data},
            ∃ bond : M.data.LayerCSkeletonBond M.wellFormed layer,
              bond.1.1 = segment.1 ∧
                (M.data.layerCSkeletonBondLowerEndpoint M.wellFormed layer bond).1.1 ∈
                  cycle.atomSet M.data ∧
                (M.data.layerCSkeletonBondUpperEndpoint M.wellFormed layer bond).1.1 ∈
                  cycle.atomSet M.data ∧
                M.data.exactLayerClusterOfCAtom M.wellFormed layer
                    (M.data.layerCSkeletonBondLowerEndpoint M.wellFormed layer bond) =
                  M.data.exactLayerClusterOfCAtom M.wellFormed layer anchor ∧
                M.data.exactLayerClusterOfCAtom M.wellFormed layer
                    (M.data.layerCSkeletonBondUpperEndpoint M.wellFormed layer bond) =
                  M.data.exactLayerClusterOfCAtom M.wellFormed layer anchor := by
  apply cycle.ovSegment_partition M.data M.wellFormed
  rcases member with regular | error
  · exact regular.2.2.2.2.2.1.1 layer
  · exact error.2.2.2.2.2.2.1.1 layer

end Boltzmann.Molecule.LabeledMolecule
