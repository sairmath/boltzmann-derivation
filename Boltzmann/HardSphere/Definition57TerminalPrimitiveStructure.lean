module

public import Boltzmann.HardSphere.Definition57TerminalSummandCarrierGluing

/-!
# Primitive structure interface for terminal cluster carriers

This production module separates the exact primitive structure
carried by a deleted-cluster equivalence into four small certificates.  The
split preserves every carrier and every quantified law while avoiding one
pathological thirty-field dependent record.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Definition57TerminalReconstruction

noncomputable section

/-- Seven exact cluster carriers, seven ambient raw maps, and the exact
agreement of every restricted equivalence with its raw map. -/
structure Definition57DeletedClusterPrimitiveCarrierMaps
    (source target : MoleculeData)
    (sourceWellFormed : source.WellFormed)
    (targetWellFormed : target.WellFormed)
    (sourceCluster : source.incidence.DeletedCluster)
    (targetCluster : target.incidence.DeletedCluster) where
  carriers : Definition57DeletedClusterSevenCarrierEquiv source target
    sourceWellFormed targetWellFormed sourceCluster targetCluster
  atomMap : source.incidence.Atom → target.incidence.Atom
  edgeMap : source.incidence.Edge → target.incidence.Edge
  portMap : source.incidence.Port → target.incidence.Port
  lineMap : source.incidence.Line → target.incidence.Line
  bottomEndMap : source.incidence.BottomEnd → target.incidence.BottomEnd
  topEndMap : source.incidence.TopEnd → target.incidence.TopEnd
  linkMap : source.incidence.Link → target.incidence.Link
  atomEquiv_val : ∀ atom, (carriers.atomEquiv atom).1 = atomMap atom.1
  edgeEquiv_val : ∀ edge, (carriers.edgeEquiv edge).1 = edgeMap edge.1
  portEquiv_val : ∀ port, (carriers.portEquiv port).1 = portMap port.1
  lineEquiv_val : ∀ line, (carriers.lineEquiv line).1 = lineMap line.1
  bottomEndEquiv_val : ∀ endEdge,
    (carriers.bottomEndEquiv endEdge).1 = bottomEndMap endEdge.1
  topEndEquiv_val : ∀ endEdge,
    (carriers.topEndEquiv endEdge).1 = topEndMap endEdge.1
  linkEquiv_val : ∀ link, (carriers.linkEquiv link).1 = linkMap link.1

/-- Primitive raw-incidence fields preserved by fixed carrier maps. -/
structure Definition57DeletedClusterPrimitiveIncidenceLaws
    {source target : MoleculeData}
    {sourceWellFormed : source.WellFormed}
    {targetWellFormed : target.WellFormed}
    {sourceCluster : source.incidence.DeletedCluster}
    {targetCluster : target.incidence.DeletedCluster}
    (maps : Definition57DeletedClusterPrimitiveCarrierMaps source target
      sourceWellFormed targetWellFormed sourceCluster targetCluster) : Prop where
  atomKind_map : ∀ atom :
      Definition57DeletedTargetClusterAtom source sourceCluster,
    target.incidence.atomKind (maps.atomMap atom.1) =
      source.incidence.atomKind atom.1
  edgeForm_map : ∀ edge :
      Definition57DeletedTargetClusterEdge source sourceCluster,
    target.incidence.edgeForm (maps.edgeMap edge.1) =
      source.incidence.edgeForm edge.1
  portEdge_map : ∀ port :
      Definition57DeletedTargetClusterPort source sourceCluster,
    target.incidence.portEdge (maps.portMap port.1) =
      maps.edgeMap (source.incidence.portEdge port.1)
  portAtom_map : ∀ port :
      Definition57DeletedTargetClusterPort source sourceCluster,
    target.incidence.portAtom (maps.portMap port.1) =
      maps.atomMap (source.incidence.portAtom port.1)
  portSide_map : ∀ port :
      Definition57DeletedTargetClusterPort source sourceCluster,
    target.incidence.portSide (maps.portMap port.1) =
      source.incidence.portSide port.1
  lineOfEdge_map : ∀ edge :
      Definition57DeletedTargetClusterEdge source sourceCluster,
    target.incidence.lineOfEdge (maps.edgeMap edge.1) =
      maps.lineMap (source.incidence.lineOfEdge edge.1)

/-- Layer, lifespan, and raw end-carrier fields preserved by fixed maps. -/
structure Definition57DeletedClusterPrimitiveLayerEndLaws
    {source target : MoleculeData}
    {sourceWellFormed : source.WellFormed}
    {targetWellFormed : target.WellFormed}
    {sourceCluster : source.incidence.DeletedCluster}
    {targetCluster : target.incidence.DeletedCluster}
    (maps : Definition57DeletedClusterPrimitiveCarrierMaps source target
      sourceWellFormed targetWellFormed sourceCluster targetCluster) : Prop where
  bounds_eq : source.layers.bounds = target.layers.bounds
  atomLayer_map : ∀ atom :
      Definition57DeletedTargetClusterAtom source sourceCluster,
    (target.layers.atomLayer (maps.atomMap atom.1)).1 =
      (source.layers.atomLayer atom.1).1
  startLayer_map : ∀ line : Definition57DeletedTargetClusterLine source
      sourceWellFormed sourceCluster,
    (target.layers.startLayer (maps.lineMap line.1)).1 =
      (source.layers.startLayer line.1).1
  finishLayer_map : ∀ line : Definition57DeletedTargetClusterLine source
      sourceWellFormed sourceCluster,
    FinishLayer.exactCode (target.layers.finishLayer (maps.lineMap line.1)) =
      FinishLayer.exactCode (source.layers.finishLayer line.1)
  bottomEnd_edge_map : ∀ endEdge :
      Definition57DeletedTargetClusterBottomEnd source sourceCluster,
    (maps.bottomEndMap endEdge.1).1 = maps.edgeMap endEdge.1.1
  topEnd_edge_map : ∀ endEdge :
      Definition57DeletedTargetClusterTopEnd source sourceCluster,
    (maps.topEndMap endEdge.1).1 = maps.edgeMap endEdge.1.1

/-- Link endpoints, strict parent order, and root status preserved by fixed
maps. -/
structure Definition57DeletedClusterPrimitiveLinkOrderRootLaws
    {source target : MoleculeData}
    {sourceWellFormed : source.WellFormed}
    {targetWellFormed : target.WellFormed}
    {sourceCluster : source.incidence.DeletedCluster}
    {targetCluster : target.incidence.DeletedCluster}
    (maps : Definition57DeletedClusterPrimitiveCarrierMaps source target
      sourceWellFormed targetWellFormed sourceCluster targetCluster) : Prop where
  linkEnds_map : ∀ link :
      Definition57DeletedTargetClusterLink source sourceCluster,
    target.links.linkEnds (maps.linkMap link.1) =
      Sym2.map maps.bottomEndMap (source.links.linkEnds link.1)
  precedes_iff : ∀ first second :
      Definition57DeletedTargetClusterAtom source sourceCluster,
    target.incidence.Precedes
        (maps.atomMap first.1) (maps.atomMap second.1) ↔
      source.incidence.Precedes first.1 second.1
  isRootLine_iff : ∀ line : Definition57DeletedTargetClusterLine source
      sourceWellFormed sourceCluster,
    target.layers.IsRootLine (maps.lineMap line.1) ↔
      source.layers.IsRootLine line.1

/-- The complete primitive package, assembled only from four independently
checkable small certificates. -/
structure Definition57DeletedClusterPrimitiveStructureEquiv
    (source target : MoleculeData)
    (sourceWellFormed : source.WellFormed)
    (targetWellFormed : target.WellFormed)
    (sourceCluster : source.incidence.DeletedCluster)
    (targetCluster : target.incidence.DeletedCluster) where
  maps : Definition57DeletedClusterPrimitiveCarrierMaps source target
    sourceWellFormed targetWellFormed sourceCluster targetCluster
  incidence : Definition57DeletedClusterPrimitiveIncidenceLaws maps
  layerEnds : Definition57DeletedClusterPrimitiveLayerEndLaws maps
  linkOrderRoot : Definition57DeletedClusterPrimitiveLinkOrderRootLaws maps

end

end Boltzmann.HardSphere
