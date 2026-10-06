module

public import Boltzmann.HardSphere.Definition57TerminalPrecedes
public import Boltzmann.HardSphere.Definition57TerminalPrimitiveStructure

/-!
# Primitive structure of literal terminal summands

This production module constructs each of the four primitive certificates for a
deleted cluster in either summand of the canonical terminal disjoint union,
then assembles the small top-level package.  Every raw map is the literal
coproduct injection.  No recursive target or source-deletion coherence is
asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.RawIncidence
open Definition57TerminalReconstruction

noncomputable section

/-! ## Left terminal summand -/

def definition57TerminalDisjointUnionClusterPrimitiveCarrierMaps_inl
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (leftWellFormed : left.WellFormed)
    (rightWellFormed : right.WellFormed)
    (cluster : left.incidence.DeletedCluster) :
    Definition57DeletedClusterPrimitiveCarrierMaps left
      (MoleculeData.disjointUnionData left right boundsEq)
      leftWellFormed
      (definition57TerminalDisjointUnionWellFormed left right boundsEq
        leftWellFormed rightWellFormed)
      cluster
      (RawIncidence.disjointUnionDeletedClusterInl
        left.incidence right.incidence cluster) where
  carriers := definition57TerminalDisjointUnionClusterSevenCarrierEquiv_inl
    left right boundsEq leftWellFormed rightWellFormed cluster
  atomMap := RawIncidence.inlAtom left.incidence right.incidence
  edgeMap := RawIncidence.inlEdge left.incidence right.incidence
  portMap := RawIncidence.inlPort left.incidence right.incidence
  lineMap := RawIncidence.inlLine left.incidence right.incidence
  bottomEndMap := RawIncidence.inlBottomEnd left.incidence right.incidence
  topEndMap := RawIncidence.inlTopEnd left.incidence right.incidence
  linkMap := RawIncidence.inlLink left.incidence right.incidence
  atomEquiv_val atom :=
    definition57TerminalDisjointUnionClusterAtomEquiv_inl_val
      left right boundsEq cluster atom
  edgeEquiv_val edge :=
    definition57TerminalDisjointUnionClusterEdgeEquiv_inl_val
      left right boundsEq cluster edge
  portEquiv_val port :=
    definition57TerminalDisjointUnionClusterPortEquiv_inl_val
      left right boundsEq cluster port
  lineEquiv_val line :=
    definition57TerminalDisjointUnionClusterLineEquiv_inl_val
      left right boundsEq leftWellFormed rightWellFormed cluster line
  bottomEndEquiv_val endEdge :=
    definition57TerminalDisjointUnionClusterBottomEndEquiv_inl_val
      left right boundsEq cluster endEdge
  topEndEquiv_val endEdge :=
    definition57TerminalDisjointUnionClusterTopEndEquiv_inl_val
      left right boundsEq cluster endEdge
  linkEquiv_val link :=
    definition57TerminalDisjointUnionClusterLinkEquiv_inl_val
      left right boundsEq cluster link

theorem definition57TerminalDisjointUnionClusterPrimitiveIncidenceLaws_inl
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (leftWellFormed : left.WellFormed)
    (rightWellFormed : right.WellFormed)
    (cluster : left.incidence.DeletedCluster) :
    Definition57DeletedClusterPrimitiveIncidenceLaws
      (definition57TerminalDisjointUnionClusterPrimitiveCarrierMaps_inl
        left right boundsEq leftWellFormed rightWellFormed cluster) where
  atomKind_map atom := RawIncidence.disjointUnion_atomKind_inl
    left.incidence right.incidence atom.1
  edgeForm_map edge := RawIncidence.disjointUnion_edgeForm_inl
    left.incidence right.incidence edge.1
  portEdge_map port := RawIncidence.disjointUnion_portEdge_inl
    left.incidence right.incidence port.1
  portAtom_map port := RawIncidence.disjointUnion_portAtom_inl
    left.incidence right.incidence port.1
  portSide_map port := RawIncidence.disjointUnion_portSide_inl
    left.incidence right.incidence port.1
  lineOfEdge_map edge := RawIncidence.disjointUnion_lineOfEdge_inl
    left.incidence right.incidence edge.1

theorem definition57TerminalDisjointUnionClusterPrimitiveLayerEndLaws_inl
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (leftWellFormed : left.WellFormed)
    (rightWellFormed : right.WellFormed)
    (cluster : left.incidence.DeletedCluster) :
    Definition57DeletedClusterPrimitiveLayerEndLaws
      (definition57TerminalDisjointUnionClusterPrimitiveCarrierMaps_inl
        left right boundsEq leftWellFormed rightWellFormed cluster) where
  bounds_eq := rfl
  atomLayer_map atom := by
    change ((MoleculeData.disjointUnionLayers left right boundsEq).atomLayer
      (RawIncidence.inlAtom left.incidence right.incidence atom.1)).1 =
        (left.layers.atomLayer atom.1).1
    rw [MoleculeData.disjointUnionLayers_atomLayer_inl]
  startLayer_map line := by
    change ((MoleculeData.disjointUnionLayers left right boundsEq).startLayer
      (RawIncidence.inlLine left.incidence right.incidence line.1)).1 =
        (left.layers.startLayer line.1).1
    rw [MoleculeData.disjointUnionLayers_startLayer_inl]
  finishLayer_map line := by
    change FinishLayer.exactCode
        ((MoleculeData.disjointUnionLayers left right boundsEq).finishLayer
          (RawIncidence.inlLine left.incidence right.incidence line.1)) =
      FinishLayer.exactCode (left.layers.finishLayer line.1)
    rw [MoleculeData.disjointUnionLayers_finishLayer_inl]
    rfl
  bottomEnd_edge_map _ := rfl
  topEnd_edge_map _ := rfl

theorem definition57TerminalDisjointUnionClusterPrimitiveLinkOrderRootLaws_inl
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (leftWellFormed : left.WellFormed)
    (rightWellFormed : right.WellFormed)
    (cluster : left.incidence.DeletedCluster) :
    Definition57DeletedClusterPrimitiveLinkOrderRootLaws
      (definition57TerminalDisjointUnionClusterPrimitiveCarrierMaps_inl
        left right boundsEq leftWellFormed rightWellFormed cluster) where
  linkEnds_map link := MoleculeData.disjointUnionLinks_linkEnds_inl
    left right link.1
  precedes_iff first second := definition57DisjointUnion_precedes_inl_iff
    left.incidence right.incidence first.1 second.1
  isRootLine_iff line := by
    change (MoleculeData.disjointUnionLayers left right boundsEq).IsRootLine
        (RawIncidence.inlLine left.incidence right.incidence line.1) ↔
      left.layers.IsRootLine line.1
    unfold LayerData.IsRootLine
    rw [MoleculeData.disjointUnionLayers_finishLayer_inl]
    rfl

/-- Complete nested primitive package for a left terminal summand cluster. -/
def definition57TerminalDisjointUnionClusterPrimitiveStructureEquiv_inl
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (leftWellFormed : left.WellFormed)
    (rightWellFormed : right.WellFormed)
    (cluster : left.incidence.DeletedCluster) :
    Definition57DeletedClusterPrimitiveStructureEquiv left
      (MoleculeData.disjointUnionData left right boundsEq)
      leftWellFormed
      (definition57TerminalDisjointUnionWellFormed left right boundsEq
        leftWellFormed rightWellFormed)
      cluster
      (RawIncidence.disjointUnionDeletedClusterInl
        left.incidence right.incidence cluster) where
  maps := definition57TerminalDisjointUnionClusterPrimitiveCarrierMaps_inl
    left right boundsEq leftWellFormed rightWellFormed cluster
  incidence := definition57TerminalDisjointUnionClusterPrimitiveIncidenceLaws_inl
    left right boundsEq leftWellFormed rightWellFormed cluster
  layerEnds := definition57TerminalDisjointUnionClusterPrimitiveLayerEndLaws_inl
    left right boundsEq leftWellFormed rightWellFormed cluster
  linkOrderRoot :=
    definition57TerminalDisjointUnionClusterPrimitiveLinkOrderRootLaws_inl
      left right boundsEq leftWellFormed rightWellFormed cluster

/-! ## Right terminal summand -/

def definition57TerminalDisjointUnionClusterPrimitiveCarrierMaps_inr
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (leftWellFormed : left.WellFormed)
    (rightWellFormed : right.WellFormed)
    (cluster : right.incidence.DeletedCluster) :
    Definition57DeletedClusterPrimitiveCarrierMaps right
      (MoleculeData.disjointUnionData left right boundsEq)
      rightWellFormed
      (definition57TerminalDisjointUnionWellFormed left right boundsEq
        leftWellFormed rightWellFormed)
      cluster
      (RawIncidence.disjointUnionDeletedClusterInr
        left.incidence right.incidence cluster) where
  carriers := definition57TerminalDisjointUnionClusterSevenCarrierEquiv_inr
    left right boundsEq leftWellFormed rightWellFormed cluster
  atomMap := RawIncidence.inrAtom left.incidence right.incidence
  edgeMap := RawIncidence.inrEdge left.incidence right.incidence
  portMap := RawIncidence.inrPort left.incidence right.incidence
  lineMap := RawIncidence.inrLine left.incidence right.incidence
  bottomEndMap := RawIncidence.inrBottomEnd left.incidence right.incidence
  topEndMap := RawIncidence.inrTopEnd left.incidence right.incidence
  linkMap := RawIncidence.inrLink left.incidence right.incidence
  atomEquiv_val atom :=
    definition57TerminalDisjointUnionClusterAtomEquiv_inr_val
      left right boundsEq cluster atom
  edgeEquiv_val edge :=
    definition57TerminalDisjointUnionClusterEdgeEquiv_inr_val
      left right boundsEq cluster edge
  portEquiv_val port :=
    definition57TerminalDisjointUnionClusterPortEquiv_inr_val
      left right boundsEq cluster port
  lineEquiv_val line :=
    definition57TerminalDisjointUnionClusterLineEquiv_inr_val
      left right boundsEq leftWellFormed rightWellFormed cluster line
  bottomEndEquiv_val endEdge :=
    definition57TerminalDisjointUnionClusterBottomEndEquiv_inr_val
      left right boundsEq cluster endEdge
  topEndEquiv_val endEdge :=
    definition57TerminalDisjointUnionClusterTopEndEquiv_inr_val
      left right boundsEq cluster endEdge
  linkEquiv_val link :=
    definition57TerminalDisjointUnionClusterLinkEquiv_inr_val
      left right boundsEq cluster link

theorem definition57TerminalDisjointUnionClusterPrimitiveIncidenceLaws_inr
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (leftWellFormed : left.WellFormed)
    (rightWellFormed : right.WellFormed)
    (cluster : right.incidence.DeletedCluster) :
    Definition57DeletedClusterPrimitiveIncidenceLaws
      (definition57TerminalDisjointUnionClusterPrimitiveCarrierMaps_inr
        left right boundsEq leftWellFormed rightWellFormed cluster) where
  atomKind_map atom := RawIncidence.disjointUnion_atomKind_inr
    left.incidence right.incidence atom.1
  edgeForm_map edge := RawIncidence.disjointUnion_edgeForm_inr
    left.incidence right.incidence edge.1
  portEdge_map port := RawIncidence.disjointUnion_portEdge_inr
    left.incidence right.incidence port.1
  portAtom_map port := RawIncidence.disjointUnion_portAtom_inr
    left.incidence right.incidence port.1
  portSide_map port := RawIncidence.disjointUnion_portSide_inr
    left.incidence right.incidence port.1
  lineOfEdge_map edge := RawIncidence.disjointUnion_lineOfEdge_inr
    left.incidence right.incidence edge.1

theorem definition57TerminalDisjointUnionClusterPrimitiveLayerEndLaws_inr
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (leftWellFormed : left.WellFormed)
    (rightWellFormed : right.WellFormed)
    (cluster : right.incidence.DeletedCluster) :
    Definition57DeletedClusterPrimitiveLayerEndLaws
      (definition57TerminalDisjointUnionClusterPrimitiveCarrierMaps_inr
        left right boundsEq leftWellFormed rightWellFormed cluster) where
  bounds_eq := boundsEq.symm
  atomLayer_map atom := by
    change ((MoleculeData.disjointUnionLayers left right boundsEq).atomLayer
      (RawIncidence.inrAtom left.incidence right.incidence atom.1)).1 =
        (right.layers.atomLayer atom.1).1
    rw [MoleculeData.disjointUnionLayers_atomLayer_inr,
      AtomLayer.val_cast]
  startLayer_map line := by
    change ((MoleculeData.disjointUnionLayers left right boundsEq).startLayer
      (RawIncidence.inrLine left.incidence right.incidence line.1)).1 =
        (right.layers.startLayer line.1).1
    rw [MoleculeData.disjointUnionLayers_startLayer_inr,
      AtomLayer.val_cast]
  finishLayer_map line := by
    change FinishLayer.exactCode
        ((MoleculeData.disjointUnionLayers left right boundsEq).finishLayer
          (RawIncidence.inrLine left.incidence right.incidence line.1)) =
      FinishLayer.exactCode (right.layers.finishLayer line.1)
    rw [MoleculeData.disjointUnionLayers_finishLayer_inr]
    exact FinishLayer.exactCode_cast boundsEq.symm
      (right.layers.finishLayer line.1)
  bottomEnd_edge_map _ := rfl
  topEnd_edge_map _ := rfl

theorem definition57TerminalDisjointUnionClusterPrimitiveLinkOrderRootLaws_inr
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (leftWellFormed : left.WellFormed)
    (rightWellFormed : right.WellFormed)
    (cluster : right.incidence.DeletedCluster) :
    Definition57DeletedClusterPrimitiveLinkOrderRootLaws
      (definition57TerminalDisjointUnionClusterPrimitiveCarrierMaps_inr
        left right boundsEq leftWellFormed rightWellFormed cluster) where
  linkEnds_map link := MoleculeData.disjointUnionLinks_linkEnds_inr
    left right link.1
  precedes_iff first second := definition57DisjointUnion_precedes_inr_iff
    left.incidence right.incidence first.1 second.1
  isRootLine_iff line := by
    change (MoleculeData.disjointUnionLayers left right boundsEq).IsRootLine
        (RawIncidence.inrLine left.incidence right.incidence line.1) ↔
      right.layers.IsRootLine line.1
    unfold LayerData.IsRootLine
    rw [MoleculeData.disjointUnionLayers_finishLayer_inr]
    exact FinishLayer.cast_eq_rootSentinel_iff boundsEq.symm
      (right.layers.finishLayer line.1)

/-- Complete nested primitive package for a right terminal summand cluster. -/
def definition57TerminalDisjointUnionClusterPrimitiveStructureEquiv_inr
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (leftWellFormed : left.WellFormed)
    (rightWellFormed : right.WellFormed)
    (cluster : right.incidence.DeletedCluster) :
    Definition57DeletedClusterPrimitiveStructureEquiv right
      (MoleculeData.disjointUnionData left right boundsEq)
      rightWellFormed
      (definition57TerminalDisjointUnionWellFormed left right boundsEq
        leftWellFormed rightWellFormed)
      cluster
      (RawIncidence.disjointUnionDeletedClusterInr
        left.incidence right.incidence cluster) where
  maps := definition57TerminalDisjointUnionClusterPrimitiveCarrierMaps_inr
    left right boundsEq leftWellFormed rightWellFormed cluster
  incidence := definition57TerminalDisjointUnionClusterPrimitiveIncidenceLaws_inr
    left right boundsEq leftWellFormed rightWellFormed cluster
  layerEnds := definition57TerminalDisjointUnionClusterPrimitiveLayerEndLaws_inr
    left right boundsEq leftWellFormed rightWellFormed cluster
  linkOrderRoot :=
    definition57TerminalDisjointUnionClusterPrimitiveLinkOrderRootLaws_inr
      left right boundsEq leftWellFormed rightWellFormed cluster

end

end Boltzmann.HardSphere
