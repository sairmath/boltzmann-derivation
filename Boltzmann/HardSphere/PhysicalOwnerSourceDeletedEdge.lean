module

public import Boltzmann.HardSphere.PhysicalOwnerAllowedPrimeCarrier
public import Boltzmann.HardSphere.PhysicalRetainedSourceEdgeReader
public import Boltzmann.HardSphere.Definition514ArbitraryInputTransportComposition
public import Boltzmann.HardSphere.ComponentRestrictionClusterDeletedEdges

/-!
# Literal source-deleted edges in the sparse physical owner base

The actual retained component and the physical owner BASE are different
molecules. The first is a complete-component restriction of the supplied
retained O-joined molecule. The second is the canonical restriction of the
ORIGINAL base C-molecule to the exact rooted owner region.

For every maximal ov-segment of the actual retained component, decode its
literal original retained segment, apply the supplied boundary's unchanged
sourceDeletedEdge, and encode that raw edge in the physical owner base.
The exact base-cluster theorem proves the required membership, including
for the residual slot and singleton segments of atom-free lines. No edge
existence, selected-forest alignment, or source-map compatibility premise
is added.

The inverse reader returns that SAME supplied original raw edge. This is
not an assertion that sourceDeletedEdge is a creation-trace serial decoder:
the on-line law alone does not determine serial raw-edge identity. The
existing full physical link remains explicit; this file constructs neither
a local equation-(5.29) boundary nor local dynamics or an operator identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction

noncomputable section

namespace Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink

variable {N ell s d : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} {epsilon : ℝ} {tau : PositiveLayerWidth}
    {split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N}
    {regular : Definition57PhysicalExactIsFRepresentative parameters ell s
      split.realization.retainedWithExternalRoots}
    (link : Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink
      (d := d) split regular epsilon tau)
    (Hprev : Finset ℕ)
    (part : Option (Definition514SingleRoot link.realization.retainedExactFAtRoot Hprev))

local notation "Base" => definition510Equation525PhysicalUnderlyingBase (Sigma.fst split.source)
local notation "Retained" => link.realization.retained
local notation "Region" => link.retainedOwnerBaseRegion Hprev part
local notation "LocalM" => definition514ActualComponentOneLayerMolecule
  link.realization.retainedExactFAtRoot Hprev part
local notation "RetainedRestriction" => definition514ActualComponentRestriction
  link.realization.retainedExactFAtRoot Hprev part
local notation "BaseRestriction" => canonicalComponentRestrictionRealization
  (LabeledMolecule.wellFormed (definition510BaseLabeledMolecule Base)) Region

/-- Every actual local retained segment's supplied original source edge
belongs to the exact rooted owner BASE region. No serial edge is chosen. -/
theorem physicalOwnerSourceDeletedEdge_source_mem
    (segment : (LocalM).molecule.data.incidence.CSkeletonEdge) :
    link.realization.sourceDeletedEdge
        ((RetainedRestriction).cSkeletonEdgeEquivSelectedSource segment).1 ∈
      (Base).1.data.edgesInMoleculeComponents Region := by
  let sourceSegment := (RetainedRestriction).cSkeletonEdgeEquivSelectedSource segment
  let endpoint : Definition57ExactClusterEdge Retained :=
    ⟨(Retained).molecule.data.incidence.deletedClusterOfCSkeletonEdge sourceSegment.1,
      ⟨sourceSegment.1,
        (definition57ExactDeletedEdgeBelongsToCluster_iff_owner Retained _ _).mpr rfl⟩⟩
  apply ((Base).1.data.mem_edgesInMoleculeComponents_iff Region _).mpr
  exact (link.sourceDeletedEdge_baseCluster_mem_retainedOwnerBaseRegion_iff
    Hprev part endpoint).mpr sourceSegment.2

/-- The literal supplied source-deleted edge, now in the actual sparse
physical owner base. Only its proved restriction-membership proof is added. -/
def physicalOwnerSourceDeletedEdge
    (segment : (LocalM).molecule.data.incidence.CSkeletonEdge) :
    (link.physicalOwnerBaseMolecule Hprev part).data.incidence.Edge :=
  (BaseRestriction).edgeEquiv
    ⟨link.realization.sourceDeletedEdge
        ((RetainedRestriction).cSkeletonEdgeEquivSelectedSource segment).1,
      link.physicalOwnerSourceDeletedEdge_source_mem Hprev part segment⟩

/-- The inverse BASE raw-edge reader recovers the unchanged supplied
original sourceDeletedEdge of the literal retained segment decoder. -/
theorem physicalOwnerSourceDeletedEdge_decode
    (segment : (LocalM).molecule.data.incidence.CSkeletonEdge) :
    ((BaseRestriction).edgeEquiv.symm
        (link.physicalOwnerSourceDeletedEdge Hprev part segment)).1 =
      link.realization.sourceDeletedEdge
        ((RetainedRestriction).cSkeletonEdgeEquivSelectedSource segment).1 := by
  exact congrArg Subtype.val ((BaseRestriction).edgeEquiv.symm_apply_apply
    ⟨link.realization.sourceDeletedEdge
        ((RetainedRestriction).cSkeletonEdgeEquivSelectedSource segment).1,
      link.physicalOwnerSourceDeletedEdge_source_mem Hprev part segment⟩)

/-- The same exact decoder on complete cluster-owned endpoints agrees
with the existing literal retained-component endpoint embedding. -/
theorem physicalOwnerSourceDeletedEdge_decode_endpoint
    (endpoint : Definition57ExactClusterEdge LocalM) :
    ((BaseRestriction).edgeEquiv.symm
        (link.physicalOwnerSourceDeletedEdge Hprev part endpoint.2.1)).1 =
      link.realization.sourceDeletedEdge
        (definition57ExactClusterEdgeEmbeddingSelectedSource
          RetainedRestriction endpoint).2.1 :=
  link.physicalOwnerSourceDeletedEdge_decode Hprev part endpoint.2.1

end Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink

end

end Boltzmann.HardSphere
