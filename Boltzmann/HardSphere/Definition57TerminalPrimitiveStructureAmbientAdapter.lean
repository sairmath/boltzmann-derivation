module

public import Boltzmann.HardSphere.Definition57TerminalPrimitiveStructure

/-!
# Ambient-isomorphism adapter for primitive terminal structure

This production module constructs the four small primitive
certificates from the already proved deleted-cluster carrier package of a
complete ambient molecule isomorphism.  It adds no summand or deletion claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Definition57TerminalReconstruction

noncomputable section

def definition57DeletedClusterPrimitiveCarrierMapsOfCarrierIso
    {source target : MoleculeData} {iso : MoleculeDataIso source target}
    {sourceWellFormed : source.WellFormed}
    {targetWellFormed : target.WellFormed}
    {sourceCluster : source.incidence.DeletedCluster}
    {targetCluster : target.incidence.DeletedCluster}
    (carrierIso : DeletedClusterCarrierIso source target iso
      sourceWellFormed targetWellFormed sourceCluster targetCluster) :
    Definition57DeletedClusterPrimitiveCarrierMaps source target
      sourceWellFormed targetWellFormed sourceCluster targetCluster where
  carriers := Definition57DeletedClusterSevenCarrierEquiv.ofCarrierIso carrierIso
  atomMap := iso.incidenceIso.atomEquiv
  edgeMap := iso.incidenceIso.edgeEquiv
  portMap := iso.incidenceIso.portEquiv
  lineMap := iso.incidenceIso.lineEquiv
  bottomEndMap := iso.incidenceIso.bottomEndEquiv
  topEndMap := iso.incidenceIso.topEndEquiv
  linkMap := iso.incidenceIso.linkEquiv
  atomEquiv_val := carrierIso.atomEquiv_val
  edgeEquiv_val := carrierIso.edgeEquiv_val
  portEquiv_val := carrierIso.portEquiv_val
  lineEquiv_val := carrierIso.lineEquiv_val
  bottomEndEquiv_val := carrierIso.bottomEndEquiv_val
  topEndEquiv_val := carrierIso.topEndEquiv_val
  linkEquiv_val := carrierIso.linkEquiv_val

theorem definition57DeletedClusterPrimitiveIncidenceLawsOfCarrierIso
    {source target : MoleculeData} {iso : MoleculeDataIso source target}
    {sourceWellFormed : source.WellFormed}
    {targetWellFormed : target.WellFormed}
    {sourceCluster : source.incidence.DeletedCluster}
    {targetCluster : target.incidence.DeletedCluster}
    (carrierIso : DeletedClusterCarrierIso source target iso
      sourceWellFormed targetWellFormed sourceCluster targetCluster) :
    Definition57DeletedClusterPrimitiveIncidenceLaws
      (definition57DeletedClusterPrimitiveCarrierMapsOfCarrierIso carrierIso) where
  atomKind_map atom := by
    change target.incidence.atomKind (iso.incidenceIso.atomEquiv atom.1) =
      source.incidence.atomKind atom.1
    rw [← carrierIso.atomEquiv_val atom]
    exact carrierIso.atomKind_map atom
  edgeForm_map edge := by
    change target.incidence.edgeForm (iso.incidenceIso.edgeEquiv edge.1) =
      source.incidence.edgeForm edge.1
    rw [← carrierIso.edgeEquiv_val edge]
    exact carrierIso.edgeForm_map edge
  portEdge_map port := by
    change target.incidence.portEdge (iso.incidenceIso.portEquiv port.1) =
      iso.incidenceIso.edgeEquiv (source.incidence.portEdge port.1)
    rw [← carrierIso.portEquiv_val port]
    let edge : Definition57DeletedTargetClusterEdge source sourceCluster :=
      ⟨source.incidence.portEdge port.1, port.2⟩
    change target.incidence.portEdge (carrierIso.portEquiv port).1 =
      iso.incidenceIso.edgeEquiv edge.1
    rw [← carrierIso.edgeEquiv_val edge]
    exact carrierIso.portEdge_map port
  portAtom_map port := by
    change target.incidence.portAtom (iso.incidenceIso.portEquiv port.1) =
      iso.incidenceIso.atomEquiv (source.incidence.portAtom port.1)
    rw [← carrierIso.portEquiv_val port]
    let atom : Definition57DeletedTargetClusterAtom source sourceCluster :=
      ⟨source.incidence.portAtom port.1, by
        rcases port.2 with hcluster
        exact ⟨port.1, rfl, hcluster⟩⟩
    change target.incidence.portAtom (carrierIso.portEquiv port).1 =
      iso.incidenceIso.atomEquiv atom.1
    rw [← carrierIso.atomEquiv_val atom]
    exact carrierIso.portAtom_map port
  portSide_map port := by
    change target.incidence.portSide (iso.incidenceIso.portEquiv port.1) =
      source.incidence.portSide port.1
    rw [← carrierIso.portEquiv_val port]
    exact carrierIso.portSide_map port
  lineOfEdge_map edge := by
    change target.incidence.lineOfEdge (iso.incidenceIso.edgeEquiv edge.1) =
      iso.incidenceIso.lineEquiv (source.incidence.lineOfEdge edge.1)
    rw [← carrierIso.edgeEquiv_val edge]
    let line : Definition57DeletedTargetClusterLine source sourceWellFormed
        sourceCluster :=
      ⟨source.incidence.lineOfEdge edge.1, by
        unfold definition57DeletedTargetClusterOfLine
        refine (RawIncidence.deletedClusterOfEdge_eq_of_lineOfEdge_eq
          source.incidence sourceWellFormed.linePathWellFormed ?_).trans edge.2
        exact sourceWellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf
          (source.incidence.lineOfEdge edge.1)⟩
    change target.incidence.lineOfEdge (carrierIso.edgeEquiv edge).1 =
      iso.incidenceIso.lineEquiv line.1
    rw [← carrierIso.lineEquiv_val line]
    exact carrierIso.lineOfEdge_map edge

theorem definition57DeletedClusterPrimitiveLayerEndLawsOfCarrierIso
    {source target : MoleculeData} {iso : MoleculeDataIso source target}
    {sourceWellFormed : source.WellFormed}
    {targetWellFormed : target.WellFormed}
    {sourceCluster : source.incidence.DeletedCluster}
    {targetCluster : target.incidence.DeletedCluster}
    (carrierIso : DeletedClusterCarrierIso source target iso
      sourceWellFormed targetWellFormed sourceCluster targetCluster) :
    Definition57DeletedClusterPrimitiveLayerEndLaws
      (definition57DeletedClusterPrimitiveCarrierMapsOfCarrierIso carrierIso) where
  bounds_eq := carrierIso.bounds_eq
  atomLayer_map atom := by
    change (target.layers.atomLayer (iso.incidenceIso.atomEquiv atom.1)).1 =
      (source.layers.atomLayer atom.1).1
    rw [← carrierIso.atomEquiv_val atom]
    exact carrierIso.atomLayer_map atom
  startLayer_map line := by
    change (target.layers.startLayer (iso.incidenceIso.lineEquiv line.1)).1 =
      (source.layers.startLayer line.1).1
    rw [← carrierIso.lineEquiv_val line]
    exact carrierIso.startLayer_map line
  finishLayer_map line := by
    change FinishLayer.exactCode
        (target.layers.finishLayer (iso.incidenceIso.lineEquiv line.1)) =
      FinishLayer.exactCode (source.layers.finishLayer line.1)
    rw [← carrierIso.lineEquiv_val line]
    exact carrierIso.finishLayer_map line
  bottomEnd_edge_map endEdge := by
    change (iso.incidenceIso.bottomEndEquiv endEdge.1).1 =
      iso.incidenceIso.edgeEquiv endEdge.1.1
    rw [← carrierIso.bottomEndEquiv_val endEdge]
    let edge : Definition57DeletedTargetClusterEdge source sourceCluster :=
      ⟨endEdge.1.1, endEdge.2⟩
    change (carrierIso.bottomEndEquiv endEdge).1.1 =
      iso.incidenceIso.edgeEquiv edge.1
    rw [← carrierIso.edgeEquiv_val edge]
    exact carrierIso.bottomEnd_edge_map endEdge
  topEnd_edge_map endEdge := by
    change (iso.incidenceIso.topEndEquiv endEdge.1).1 =
      iso.incidenceIso.edgeEquiv endEdge.1.1
    rw [← carrierIso.topEndEquiv_val endEdge]
    let edge : Definition57DeletedTargetClusterEdge source sourceCluster :=
      ⟨endEdge.1.1, endEdge.2⟩
    change (carrierIso.topEndEquiv endEdge).1.1 =
      iso.incidenceIso.edgeEquiv edge.1
    rw [← carrierIso.edgeEquiv_val edge]
    exact carrierIso.topEnd_edge_map endEdge

theorem definition57DeletedClusterPrimitiveLinkOrderRootLawsOfCarrierIso
    {source target : MoleculeData} {iso : MoleculeDataIso source target}
    {sourceWellFormed : source.WellFormed}
    {targetWellFormed : target.WellFormed}
    {sourceCluster : source.incidence.DeletedCluster}
    {targetCluster : target.incidence.DeletedCluster}
    (carrierIso : DeletedClusterCarrierIso source target iso
      sourceWellFormed targetWellFormed sourceCluster targetCluster) :
    Definition57DeletedClusterPrimitiveLinkOrderRootLaws
      (definition57DeletedClusterPrimitiveCarrierMapsOfCarrierIso carrierIso) where
  linkEnds_map link := by
    change target.links.linkEnds (iso.incidenceIso.linkEquiv link.1) =
      Sym2.map iso.incidenceIso.bottomEndEquiv
        (source.links.linkEnds link.1)
    rw [← carrierIso.linkEquiv_val link]
    exact carrierIso.linkEnds_map link
  precedes_iff first second := by
    change target.incidence.Precedes
        (iso.incidenceIso.atomEquiv first.1)
        (iso.incidenceIso.atomEquiv second.1) ↔
      source.incidence.Precedes first.1 second.1
    rw [← carrierIso.atomEquiv_val first, ← carrierIso.atomEquiv_val second]
    exact carrierIso.precedes_iff first second
  isRootLine_iff line := by
    change target.layers.IsRootLine (iso.incidenceIso.lineEquiv line.1) ↔
      source.layers.IsRootLine line.1
    rw [← carrierIso.lineEquiv_val line]
    exact carrierIso.isRootLine_iff line

/-- A complete ambient carrier isomorphism supplies all four nested primitive
certificates. -/
def Definition57DeletedClusterPrimitiveStructureEquiv.ofCarrierIso
    {source target : MoleculeData} {iso : MoleculeDataIso source target}
    {sourceWellFormed : source.WellFormed}
    {targetWellFormed : target.WellFormed}
    {sourceCluster : source.incidence.DeletedCluster}
    {targetCluster : target.incidence.DeletedCluster}
    (carrierIso : DeletedClusterCarrierIso source target iso
      sourceWellFormed targetWellFormed sourceCluster targetCluster) :
    Definition57DeletedClusterPrimitiveStructureEquiv source target
      sourceWellFormed targetWellFormed sourceCluster targetCluster where
  maps := definition57DeletedClusterPrimitiveCarrierMapsOfCarrierIso carrierIso
  incidence :=
    definition57DeletedClusterPrimitiveIncidenceLawsOfCarrierIso carrierIso
  layerEnds :=
    definition57DeletedClusterPrimitiveLayerEndLawsOfCarrierIso carrierIso
  linkOrderRoot :=
    definition57DeletedClusterPrimitiveLinkOrderRootLawsOfCarrierIso carrierIso

end

end Boltzmann.HardSphere
