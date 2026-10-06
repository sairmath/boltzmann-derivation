module

public import Boltzmann.HardSphere.ExactPenroseEquation529
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526RegularSplitCanonicalBoundary
public import Boltzmann.HardSphere.ExactPenroseEquation510ClusterDeletedEdgeBridge
public import Boltzmann.Molecule.ComponentRestrictionDeletedClusters

/-!
# Original allowed-prime pairs on the actual physical split

The full retained restriction and the actual creation trace define an
injective decoder from retained maximal ov-segments to original base edges.
Equation (5.22), applied directly to the original forest, puts both endpoints
of each original AL-prime index in that restriction. Their complete cluster
owners and reconstructed raw edges are then constructed, with both original
edge readers proved. No supplied equation-(5.29) boundary or edge-alignment
premise enters this construction.

The regular retained certificate fixes the existing one-layer carrier;
the separate Case-1 hypothesis belongs to the original forest. Arbitrary
certified stored cluster reconstructions are retained. This module does not
construct interaction contexts or a full equation-(5.29) boundary.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics

noncomputable section

private theorem creationChain_deletionEdgeMap
    {start target : LabeledMolecule}
    (chain : LabeledOCreationChain start target)
    (isC : start.data.IsCMolecule) :
    definition57AllODeletionEdgeMap (chain.toAllODeletion isC) =
      chain.edgeToStart := by
  funext edge
  induction chain with
  | nil => rfl
  | snoc prior created ih =>
      change definition57AllODeletionEdgeMap (prior.toAllODeletion isC)
          (created.creation.edgeMap edge) =
        prior.edgeToStart (created.creation.edgeMap edge)
      exact ih (created.creation.edgeMap edge)

private theorem fullSegment_edgeReader
    {N ell : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
    {G : Finset (Definition510PossibleOverlap base)}
    {schedule : Definition510OverlapSchedule base G} {target : LabeledMolecule}
    (trace : Definition510CreationTrace base G schedule target)
    (segment : target.data.incidence.CSkeletonEdge)
    {edge : target.data.incidence.Edge} (member : edge ∈ segment.1) :
    base.1.isCMolecule.cSkeletonEdgeEquivEdge
        (trace.allODeletion.cSkeletonEdgeEquiv segment) = trace.edgeToBase edge := by
  have imageMem := definition57AllODeletion_mem_cSkeletonEdgeEquiv
    trace.allODeletion segment member
  have edgeMap : definition57AllODeletionEdgeMap trace.allODeletion =
      trace.edgeToBase := creationChain_deletionEdgeMap trace.chain base.1.isCMolecule
  rw [edgeMap] at imageMem
  apply (base.1.isCMolecule.sameMaximalOvSegment_iff_eq _ _).mp
  exact base.1.data.incidence.sameMaximalOvSegment_of_mem_maximalOvSegment
    (trace.allODeletion.cSkeletonEdgeEquiv segment)
    (base.1.isCMolecule.cSkeletonEdgeRepresentative_mem _) imageMem

private theorem fullSegment_baseCluster
    {N ell : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
    {G : Finset (Definition510PossibleOverlap base)}
    {schedule : Definition510OverlapSchedule base G} {target : LabeledMolecule}
    (trace : Definition510CreationTrace base G schedule target)
    (segment : target.data.incidence.CSkeletonEdge) :
    trace.baseClusterEquivTargetDeletedCluster.symm
        (target.data.incidence.deletedClusterOfCSkeletonEdge segment) =
      base.1.data.incidence.moleculeComponentOfEdge
        (base.1.isCMolecule.cSkeletonEdgeEquivEdge
          (trace.allODeletion.cSkeletonEdgeEquiv segment)) := by
  obtain ⟨edge, member⟩ := segment.nonempty
  rw [← target.data.incidence.deletedClusterOfEdge_eq_deletedClusterOfCSkeletonEdge_of_mem
    segment member]
  change definition510BaseDeletedClusterEquiv base
      (trace.chain.deletedClusterEquiv.symm
        (target.data.incidence.deletedClusterOfEdge edge)) = _
  rw [trace.chain.deletedClusterEquiv_symm_deletedClusterOfEdge]
  change definition510BaseDeletedClusterEquiv base
      (base.1.data.incidence.deletedClusterOfEdge (trace.edgeToBase edge)) = _
  rw [definition510BaseDeletedClusterEquiv_apply_edge,
    fullSegment_edgeReader trace segment member]

namespace Definition510Equation525526PhysicalSplitBoundary

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N)


/-- The actual full-retained maximal-segment decoder into original base raw
edges. Injectivity holds for all retained segments, including empty ends. -/
def retainedSourceDeletedEdgeEmbedding :
    (split.realization.retainedWithExternalRoots).data.incidence.CSkeletonEdge ↪ (definition510Equation525PhysicalUnderlyingBase split.source.1).1.data.incidence.Edge where
  toFun segment := (definition510Equation525PhysicalUnderlyingBase split.source.1).1.isCMolecule.cSkeletonEdgeEquivEdge
    (split.trace.allODeletion.cSkeletonEdgeEquiv
      ((split.realization.retainedRestriction).cSkeletonEdgeEquivSelectedSource segment).1)
  inj' := by
    intro first second equal
    apply (split.realization.retainedRestriction).cSkeletonEdgeEquivSelectedSource.injective
    apply Subtype.ext
    exact split.trace.allODeletion.cSkeletonEdgeEquiv.injective
      ((definition510Equation525PhysicalUnderlyingBase split.source.1).1.isCMolecule.cSkeletonEdgeEquivEdge.injective equal)

/-- Every raw representative reads back to the same exact original base
edge through the actual restriction and creation trace. -/
theorem retainedSourceDeletedEdgeEmbedding_of_mem
    (segment : (split.realization.retainedWithExternalRoots).data.incidence.CSkeletonEdge)
    (edge : (split.realization.retainedWithExternalRoots).data.incidence.Edge) (member : edge ∈ segment.1) :
    split.retainedSourceDeletedEdgeEmbedding segment =
      split.trace.edgeToBase ((split.realization.retainedRestriction).edgeEquiv.symm edge).1 := by
  apply fullSegment_edgeReader
  rw [(split.realization.retainedRestriction).cSkeletonEdgeEquivSelectedSource_apply,
    (split.realization.retainedRestriction).cSkeletonEdgeMapSelectedSource_eq_maximalOvSegmentOf_of_mem segment member]
  exact split.source.2.2.1.data.incidence.mem_maximalOvSegmentOf _

/-- The actual decoder's line ancestry is the retained restriction reader
followed by the creation trace's exact particle-line equivalence. -/
theorem retainedSourceDeletedEdgeEmbedding_on_line
    (segment : (split.realization.retainedWithExternalRoots).data.incidence.CSkeletonEdge)
    (line : (split.realization.retainedWithExternalRoots).data.incidence.Line)
    (onLine : Definition57DeletedEdgeOnLine (split.realization.retainedWithExternalRoots).data segment line) :
    (definition510Equation525PhysicalUnderlyingBase split.source.1).1.data.incidence.lineOfEdge
        (split.retainedSourceDeletedEdgeEmbedding segment) =
      split.trace.chain.lineToStartEquiv ((split.realization.retainedRestriction).lineEquiv.symm line).1 := by
  change Definition57DeletedEdgeOnLine split.realization.retained.data segment line at onLine
  obtain ⟨edge, member, edgeLine⟩ := onLine
  rw [split.retainedSourceDeletedEdgeEmbedding_of_mem segment edge member]
  change (definition510BaseLabeledMolecule
    (definition510Equation525PhysicalUnderlyingBase split.source.1)).data.incidence.lineOfEdge
      (split.trace.chain.edgeToStart (split.realization.retainedRestriction.edgeEquiv.symm edge).1) = _
  rw [← Definition510CreationTrace.lineToStartEquiv_lineOfEdge]
  congr 1
  have lineMap := (split.realization.retainedRestriction).lineOfEdge_map ((split.realization.retainedRestriction).edgeEquiv.symm edge)
  rw [(split.realization.retainedRestriction).edgeEquiv.apply_symm_apply, edgeLine] at lineMap
  have inverse := congrArg (fun value => ((split.realization.retainedRestriction).lineEquiv.symm value).1) lineMap
  simpa only [Equiv.symm_apply_apply, ComponentRestrictionEdge.line] using inverse.symm

private def originalFullSegment (edge : (definition510Equation525PhysicalUnderlyingBase split.source.1).1.data.incidence.Edge) :
    split.source.2.2.1.data.incidence.CSkeletonEdge :=
  split.trace.allODeletion.cSkeletonEdgeEquiv.symm
    ((definition510Equation525PhysicalUnderlyingBase split.source.1).1.isCMolecule.cSkeletonEdgeEquivEdge.symm edge)

private theorem originalFullSegment_selected
    (edge : (definition510Equation525PhysicalUnderlyingBase split.source.1).1.data.incidence.Edge)
    (rooted : (definition510Equation525PhysicalUnderlyingBase split.source.1).1.data.incidence.moleculeComponentOfEdge edge ∈
      (definition510RootedTruncatedPenroseData (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N).rootedComponentUnion split.source.2.1.1) :
    split.source.2.2.1.data.incidence.deletedClusterToMoleculeComponent
        (split.source.2.2.1.data.incidence.deletedClusterOfCSkeletonEdge
          (originalFullSegment split edge)) ∈
      split.trace.targetRetainedComponents s_le_N := by
  apply (split.trace.mem_targetRetainedDeletedClusters_iff s_le_N _).mp
  apply (split.trace.mem_targetRetainedDeletedClusters_iff_base_mem_rootedComponentUnion
    s_le_N _).mpr
  rw [fullSegment_baseCluster]
  simpa only [originalFullSegment, Equiv.apply_symm_apply] using rooted

variable (regular : Definition57PhysicalExactIsFRepresentative
    parameters ell s (split.realization.retainedWithExternalRoots))


private def originalOwnedEndpoint
    (edge : (definition510Equation525PhysicalUnderlyingBase split.source.1).1.data.incidence.Edge)
    (rooted : (definition510Equation525PhysicalUnderlyingBase split.source.1).1.data.incidence.moleculeComponentOfEdge edge ∈
      (definition510RootedTruncatedPenroseData (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N).rootedComponentUnion split.source.2.1.1) :
    Definition57ExactClusterEdge (definition510Equation526PhysicalRegularSplitRetainedOneLayerMolecule split regular) := by
  let segment := (split.realization.retainedRestriction).cSkeletonEdgeEquivSelectedSource.symm
    ⟨originalFullSegment split edge, originalFullSegment_selected split edge rooted⟩
  refine ⟨(split.realization.retainedWithExternalRoots).data.incidence.deletedClusterOfCSkeletonEdge segment, segment, ?_⟩
  obtain ⟨representative, member⟩ := segment.nonempty
  exact ⟨representative, member,
    (split.realization.retainedWithExternalRoots).data.incidence.deletedClusterOfEdge_eq_deletedClusterOfCSkeletonEdge_of_mem
      segment member⟩

private theorem originalOwnedEndpoint_source
    (edge : (definition510Equation525PhysicalUnderlyingBase split.source.1).1.data.incidence.Edge)
    (rooted : (definition510Equation525PhysicalUnderlyingBase split.source.1).1.data.incidence.moleculeComponentOfEdge edge ∈
      (definition510RootedTruncatedPenroseData (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N).rootedComponentUnion split.source.2.1.1) :
    split.retainedSourceDeletedEdgeEmbedding
      (originalOwnedEndpoint split regular edge rooted).2.1 = edge := by
  simp only [originalOwnedEndpoint, retainedSourceDeletedEdgeEmbedding,
    Function.Embedding.coeFn_mk, Equiv.apply_symm_apply, originalFullSegment]

private theorem originalOwnedEndpoint_owner
    (edge : (definition510Equation525PhysicalUnderlyingBase split.source.1).1.data.incidence.Edge)
    (rooted : (definition510Equation525PhysicalUnderlyingBase split.source.1).1.data.incidence.moleculeComponentOfEdge edge ∈
      (definition510RootedTruncatedPenroseData (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N).rootedComponentUnion split.source.2.1.1) :
    split.trace.baseClusterEquivTargetDeletedCluster.symm
        ((split.realization.retainedRestriction).deletedClusterEquivSelectedSource
          (originalOwnedEndpoint split regular edge rooted).1).1 =
      (definition510Equation525PhysicalUnderlyingBase split.source.1).1.data.incidence.moleculeComponentOfEdge edge := by
  change split.trace.baseClusterEquivTargetDeletedCluster.symm
    ((split.realization.retainedRestriction).deletedClusterEquivSelectedSource
      (split.realization.retained.data.incidence.deletedClusterOfCSkeletonEdge _)).1 = _
  rw [(split.realization.retainedRestriction).deletedClusterEquivSelectedSource_deletedClusterOfCSkeletonEdge,
    fullSegment_baseCluster]
  exact congrArg (definition510Equation525PhysicalUnderlyingBase split.source.1).1.data.incidence.moleculeComponentOfEdge
    (originalOwnedEndpoint_source split regular edge rooted)

private theorem originalOwnedEndpoint_component_eq
    (first second : (definition510Equation525PhysicalUnderlyingBase split.source.1).1.data.incidence.Edge)
    (firstRooted : (definition510Equation525PhysicalUnderlyingBase split.source.1).1.data.incidence.moleculeComponentOfEdge first ∈
      (definition510RootedTruncatedPenroseData (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N).rootedComponentUnion split.source.2.1.1)
    (secondRooted : (definition510Equation525PhysicalUnderlyingBase split.source.1).1.data.incidence.moleculeComponentOfEdge second ∈
      (definition510RootedTruncatedPenroseData (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N).rootedComponentUnion split.source.2.1.1)
    (same : ((definition510RootedTruncatedPenroseData (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N).graphAt split.source.2.1.1).componentOf
        ((definition510Equation525PhysicalUnderlyingBase split.source.1).1.data.incidence.moleculeComponentOfEdge first) =
      ((definition510RootedTruncatedPenroseData (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N).graphAt split.source.2.1.1).componentOf
        ((definition510Equation525PhysicalUnderlyingBase split.source.1).1.data.incidence.moleculeComponentOfEdge second)) :
    definition57ExactComponentOfCluster (definition510Equation526PhysicalRegularSplitRetainedOneLayerMolecule split regular).molecule
        (originalOwnedEndpoint split regular first firstRooted).1 =
      definition57ExactComponentOfCluster (definition510Equation526PhysicalRegularSplitRetainedOneLayerMolecule split regular).molecule
        (originalOwnedEndpoint split regular second secondRooted).1 := by
  apply (split.realization.retainedRestriction).moleculeComponentEquivSelectedSource.injective
  apply Subtype.ext
  change (split.realization.retainedRestriction.moleculeComponentEquivSelectedSource
      (split.realization.retained.data.incidence.deletedClusterToMoleculeComponent
        (originalOwnedEndpoint split regular first firstRooted).1)).1 =
    (split.realization.retainedRestriction.moleculeComponentEquivSelectedSource
      (split.realization.retained.data.incidence.deletedClusterToMoleculeComponent
        (originalOwnedEndpoint split regular second secondRooted).1)).1
  rw [(split.realization.retainedRestriction).moleculeComponentEquivSelectedSource_deletedCluster,
    (split.realization.retainedRestriction).moleculeComponentEquivSelectedSource_deletedCluster]
  apply (split.trace.targetComponentEquivRootedGraphComponent s_le_N).injective
  change split.trace.targetComponentEquivRootedGraphComponent s_le_N
      (definition57ExactComponentOfCluster split.source.2.2.1
        (split.realization.retainedRestriction.deletedClusterEquivSelectedSource
          (originalOwnedEndpoint split regular first firstRooted).1).1) =
    split.trace.targetComponentEquivRootedGraphComponent s_le_N
      (definition57ExactComponentOfCluster split.source.2.2.1
        (split.realization.retainedRestriction.deletedClusterEquivSelectedSource
          (originalOwnedEndpoint split regular second secondRooted).1).1)
  rw [split.trace.targetComponentEquivRootedGraphComponent_componentOfCluster,
    split.trace.targetComponentEquivRootedGraphComponent_componentOfCluster,
    originalOwnedEndpoint_owner split regular first firstRooted,
    originalOwnedEndpoint_owner split regular second secondRooted]
  exact same

private def reconstructedRawEdge
    (clusters : Definition57ExactClusterReconstructionFamily N ell (definition510Equation526PhysicalRegularSplitRetainedOneLayerMolecule split regular))
    (endpoint : Definition57ExactClusterEdge (definition510Equation526PhysicalRegularSplitRetainedOneLayerMolecule split regular)) :
    (clusters.molecule endpoint.1).data.incidence.Edge :=
  (clusters.realizes endpoint.1).targetEdgeEquiv.symm
    ((clusters.realizes endpoint.1).sourceDeletedEdgeTargetEquiv endpoint.2)

private theorem reconstructedRawEdge_source
    (clusters : Definition57ExactClusterReconstructionFamily N ell (definition510Equation526PhysicalRegularSplitRetainedOneLayerMolecule split regular))
    (endpoint : Definition57ExactClusterEdge (definition510Equation526PhysicalRegularSplitRetainedOneLayerMolecule split regular)) :
    (clusters.realizes endpoint.1).deletedEdgeEquiv
        ((clusters.molecule endpoint.1).data.incidence.maximalOvSegmentOf
          (reconstructedRawEdge split regular clusters endpoint)) = endpoint.2 := by
  let reconstruction := clusters.realizes endpoint.1
  apply reconstruction.sourceDeletedEdgeTargetEquiv.injective
  calc
    _ = reconstruction.targetEdgeEquiv
        (reconstructedRawEdge split regular clusters endpoint) :=
      (reconstruction.targetEdgeEquiv_source _).symm
    _ = _ := reconstruction.targetEdgeEquiv.apply_symm_apply _

/-- Both endpoints of a regular AL-prime pair are original retained clusters. -/
theorem allowedPrime_baseComponents
    (small : (definition510RootedTruncatedPenroseData (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N).AllRootComponentsSmall parameters.Lambda split.source.2.1.1)
    (index : (Definition510AllowedPrimeIndex (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N parameters.Lambda split.two_le_Lambda split.source.2.1)) :
    (definition510Equation525PhysicalUnderlyingBase split.source.1).1.data.incidence.moleculeComponentOfEdge index.1.firstEdge ∈
        (definition510RootedTruncatedPenroseData (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N).rootedComponentUnion split.source.2.1.1 ∧
      (definition510Equation525PhysicalUnderlyingBase split.source.1).1.data.incidence.moleculeComponentOfEdge index.1.secondEdge ∈
        (definition510RootedTruncatedPenroseData (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N).rootedComponentUnion split.source.2.1.1 ∧
      ((definition510RootedTruncatedPenroseData (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N).graphAt split.source.2.1.1).componentOf
          ((definition510Equation525PhysicalUnderlyingBase split.source.1).1.data.incidence.moleculeComponentOfEdge index.1.firstEdge) =
        ((definition510RootedTruncatedPenroseData (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N).graphAt split.source.2.1.1).componentOf
          ((definition510Equation525PhysicalUnderlyingBase split.source.1).1.data.incidence.moleculeComponentOfEdge index.1.secondEdge) := by
  classical
  let data := (definition510RootedTruncatedPenroseData (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N)
  let forest := split.source.2.1.1
  obtain ⟨root, first, firstRooted, second, secondRooted, joins⟩ :=
    definition510Equation522 (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N parameters.Lambda split.two_le_Lambda
      split.source.2.1 small index.2
  have endpointsRooted : ∀ cluster ∈ data.clusterGraph.endpoints index.1,
      cluster ∈ data.rootComponentVertices forest root := by
    intro cluster member
    change data.clusterGraph.endpoints index.1 = Sym2.mk first second at joins
    rw [joins, Sym2.mem_iff] at member
    rcases member with rfl | rfl
    · exact firstRooted
    · exact secondRooted
  have originalFirstRooted :
      (definition510Equation525PhysicalUnderlyingBase split.source.1).1.data.incidence.moleculeComponentOfEdge index.1.firstEdge ∈
        data.rootComponentVertices forest root := by
    apply endpointsRooted
    change (definition510Equation525PhysicalUnderlyingBase split.source.1).1.data.incidence.moleculeComponentOfEdge index.1.firstEdge ∈
      Sym2.mk
        ((definition510Equation525PhysicalUnderlyingBase split.source.1).1.data.incidence.moleculeComponentOfEdge index.1.firstEdge)
        ((definition510Equation525PhysicalUnderlyingBase split.source.1).1.data.incidence.moleculeComponentOfEdge index.1.secondEdge)
    exact Sym2.mem_iff.mpr (Or.inl rfl)
  have originalSecondRooted :
      (definition510Equation525PhysicalUnderlyingBase split.source.1).1.data.incidence.moleculeComponentOfEdge index.1.secondEdge ∈
        data.rootComponentVertices forest root := by
    apply endpointsRooted
    change (definition510Equation525PhysicalUnderlyingBase split.source.1).1.data.incidence.moleculeComponentOfEdge index.1.secondEdge ∈
      Sym2.mk
        ((definition510Equation525PhysicalUnderlyingBase split.source.1).1.data.incidence.moleculeComponentOfEdge index.1.firstEdge)
        ((definition510Equation525PhysicalUnderlyingBase split.source.1).1.data.incidence.moleculeComponentOfEdge index.1.secondEdge)
    exact Sym2.mem_iff.mpr (Or.inr rfl)
  refine ⟨(data.mem_rootedComponentUnion_iff forest _).mpr
    ⟨root, originalFirstRooted⟩,
    (data.mem_rootedComponentUnion_iff forest _).mpr
      ⟨root, originalSecondRooted⟩, ?_⟩
  apply ((data.graphAt forest).componentOf_eq_iff _ _).mpr
  exact Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _
      ((data.mem_rootComponentVertices_iff forest root _).mp originalFirstRooted))
    ((data.mem_rootComponentVertices_iff forest root _).mp originalSecondRooted)

private theorem retainedPair_exists
    (small : (definition510RootedTruncatedPenroseData (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N).AllRootComponentsSmall parameters.Lambda split.source.2.1.1)
    (clusters : Definition57ExactClusterReconstructionFamily N ell (definition510Equation526PhysicalRegularSplitRetainedOneLayerMolecule split regular))
    (index : (Definition510AllowedPrimeIndex (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N parameters.Lambda split.two_le_Lambda split.source.2.1)) :
    ∃ pair : Definition510RetainedPotentialPairRealization (definition510Equation526PhysicalRegularSplitRetainedOneLayerMolecule split regular) clusters,
      split.retainedSourceDeletedEdgeEmbedding pair.first.2.1 = index.1.firstEdge ∧
        split.retainedSourceDeletedEdgeEmbedding pair.second.2.1 = index.1.secondEdge := by
  obtain ⟨firstRooted, secondRooted, same⟩ := allowedPrime_baseComponents split small index
  let first := originalOwnedEndpoint split regular index.1.firstEdge firstRooted
  let second := originalOwnedEndpoint split regular index.1.secondEdge secondRooted
  have distinct : first.1 ≠ second.1 := by
    intro equal
    apply index.1.endpoint_components_ne
    have image := congrArg
      (fun cluster => split.trace.baseClusterEquivTargetDeletedCluster.symm
        ((split.realization.retainedRestriction).deletedClusterEquivSelectedSource cluster).1) equal
    exact (originalOwnedEndpoint_owner split regular index.1.firstEdge firstRooted).symm.trans
      (image.trans (originalOwnedEndpoint_owner split regular index.1.secondEdge secondRooted))
  refine ⟨{
    first := first
    second := second
    clusters_ne := distinct
    component_eq := originalOwnedEndpoint_component_eq split regular
      index.1.firstEdge index.1.secondEdge firstRooted secondRooted same
    firstEdge := reconstructedRawEdge split regular clusters first
    secondEdge := reconstructedRawEdge split regular clusters second
    firstEdge_eq := reconstructedRawEdge_source split regular clusters first
    secondEdge_eq := reconstructedRawEdge_source split regular clusters second
  }, originalOwnedEndpoint_source split regular index.1.firstEdge firstRooted,
    originalOwnedEndpoint_source split regular index.1.secondEdge secondRooted⟩

/-- Construct the potential pair of one ORIGINAL AL-prime index in the
actual regular retained split, on the same arbitrary certified stored
reconstruction family. The original forest's Case-1 premise is explicit. -/
def retainedAllowedPrimePair
    (small : (definition510RootedTruncatedPenroseData (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N).AllRootComponentsSmall parameters.Lambda split.source.2.1.1)
    (clusters : Definition57ExactClusterReconstructionFamily N ell (definition510Equation526PhysicalRegularSplitRetainedOneLayerMolecule split regular))
    (index : (Definition510AllowedPrimeIndex (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N parameters.Lambda split.two_le_Lambda split.source.2.1)) :
    Definition510RetainedPotentialPairRealization (definition510Equation526PhysicalRegularSplitRetainedOneLayerMolecule split regular) clusters :=
  Classical.choose (retainedPair_exists split regular small clusters index)

/-- The constructed first endpoint reads back to the canonically oriented
first original base edge, without an alignment assumption. -/
theorem retainedAllowedPrimePair_first_source
    (small : (definition510RootedTruncatedPenroseData (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N).AllRootComponentsSmall parameters.Lambda split.source.2.1.1)
    (clusters : Definition57ExactClusterReconstructionFamily N ell (definition510Equation526PhysicalRegularSplitRetainedOneLayerMolecule split regular))
    (index : (Definition510AllowedPrimeIndex (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N parameters.Lambda split.two_le_Lambda split.source.2.1)) :
    split.retainedSourceDeletedEdgeEmbedding
        (split.retainedAllowedPrimePair regular small clusters index).first.2.1 =
      index.1.firstEdge :=
  (Classical.choose_spec (retainedPair_exists split regular small clusters index)).1

/-- The constructed second endpoint reads back to the canonically oriented
second original base edge, using its own exact reader. -/
theorem retainedAllowedPrimePair_second_source
    (small : (definition510RootedTruncatedPenroseData (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N).AllRootComponentsSmall parameters.Lambda split.source.2.1.1)
    (clusters : Definition57ExactClusterReconstructionFamily N ell (definition510Equation526PhysicalRegularSplitRetainedOneLayerMolecule split regular))
    (index : (Definition510AllowedPrimeIndex (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N parameters.Lambda split.two_le_Lambda split.source.2.1)) :
    split.retainedSourceDeletedEdgeEmbedding
        (split.retainedAllowedPrimePair regular small clusters index).second.2.1 =
      index.1.secondEdge :=
  (Classical.choose_spec (retainedPair_exists split regular small clusters index)).2

end Definition510Equation525526PhysicalSplitBoundary

end

end Boltzmann.HardSphere
