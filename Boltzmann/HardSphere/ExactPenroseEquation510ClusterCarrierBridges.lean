module

public import Boltzmann.HardSphere.ExactPenroseEquation510ClusterReconstructionMolecule

/-!
# Carrier bridges between target-cluster and component-restriction subtypes

On a C-molecule, deleted clusters and complete components coincide, so the
target-cluster carriers of the equation-(5.10) reconstruction interface
are equivalent to the component-restriction carriers of the canonical
restriction.  This file proves the seven carrier bridges — edges, lines,
ports, atoms, bottom ends, top ends, and internal initial links — as
subtype equivalences over the proved membership equivalences.

These bridges let the canonical restriction namings serve as the
target-side equivalences of `Definition57ExactClusterReconstruction`.
Everything here is proved.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {data : MoleculeData} (hC : data.incidence.IsCMolecule)
  (cluster : data.incidence.DeletedCluster)

/-- On a C-molecule, cluster ownership of an edge is component ownership. -/
theorem definition57Exact_deletedClusterOfEdge_eq_iff_componentOfEdge
    (edge : data.incidence.Edge) :
    data.incidence.deletedClusterOfEdge edge = cluster ↔
      data.incidence.moleculeComponentOfEdge edge =
        hC.deletedClusterEquivMoleculeComponent cluster := by
  constructor
  · rintro rfl
    rfl
  · intro h
    apply hC.deletedClusterEquivMoleculeComponent.injective
    exact (show hC.deletedClusterEquivMoleculeComponent
        (data.incidence.deletedClusterOfEdge edge) =
      data.incidence.moleculeComponentOfEdge edge from rfl).trans h

/-- Edge bridge. -/
def definition57ExactClusterEdgeBridge :
    Definition57DeletedTargetClusterEdge data cluster ≃
      ComponentRestrictionEdge data
        {hC.deletedClusterEquivMoleculeComponent cluster} :=
  Equiv.subtypeEquivRight fun edge => by
    rw [data.mem_edgesInMoleculeComponents_iff]
    show _ ↔ data.incidence.moleculeComponentOfEdge edge ∈
      {hC.deletedClusterEquivMoleculeComponent cluster}
    rw [Finset.mem_singleton]
    exact definition57Exact_deletedClusterOfEdge_eq_iff_componentOfEdge
      hC cluster edge

/-- Port bridge. -/
def definition57ExactClusterPortBridge :
    Definition57DeletedTargetClusterPort data cluster ≃
      ComponentRestrictionPort data
        {hC.deletedClusterEquivMoleculeComponent cluster} :=
  Equiv.subtypeEquivRight fun port => by
    rw [data.mem_portsInMoleculeComponents_iff]
    show _ ↔ data.incidence.moleculeComponentOfEdge
        (data.incidence.portEdge port) ∈
      {hC.deletedClusterEquivMoleculeComponent cluster}
    rw [Finset.mem_singleton]
    exact definition57Exact_deletedClusterOfEdge_eq_iff_componentOfEdge
      hC cluster (data.incidence.portEdge port)

/-- Bottom-end bridge. -/
def definition57ExactClusterBottomEndBridge :
    Definition57DeletedTargetClusterBottomEnd data cluster ≃
      ComponentRestrictionBottomEnd data
        {hC.deletedClusterEquivMoleculeComponent cluster} :=
  Equiv.subtypeEquivRight fun endEdge => by
    show _ ↔ data.incidence.moleculeComponentOfEdge endEdge.1 ∈
      {hC.deletedClusterEquivMoleculeComponent cluster}
    rw [Finset.mem_singleton]
    exact definition57Exact_deletedClusterOfEdge_eq_iff_componentOfEdge
      hC cluster endEdge.1

/-- Top-end bridge. -/
def definition57ExactClusterTopEndBridge :
    Definition57DeletedTargetClusterTopEnd data cluster ≃
      ComponentRestrictionTopEnd data
        {hC.deletedClusterEquivMoleculeComponent cluster} :=
  Equiv.subtypeEquivRight fun endEdge => by
    show _ ↔ data.incidence.moleculeComponentOfEdge endEdge.1 ∈
      {hC.deletedClusterEquivMoleculeComponent cluster}
    rw [Finset.mem_singleton]
    exact definition57Exact_deletedClusterOfEdge_eq_iff_componentOfEdge
      hC cluster endEdge.1

/-- Internal-link bridge. -/
def definition57ExactClusterLinkBridge :
    Definition57DeletedTargetClusterLink data cluster ≃
      ComponentRestrictionLink data
        {hC.deletedClusterEquivMoleculeComponent cluster} :=
  Equiv.subtypeEquivRight fun link => by
    rw [data.mem_initialLinksInternalToMoleculeComponents_iff]
    constructor
    · intro h endEdge hincident
      show data.incidence.moleculeComponentOfEdge endEdge.1 ∈
        {hC.deletedClusterEquivMoleculeComponent cluster}
      rw [Finset.mem_singleton]
      exact (definition57Exact_deletedClusterOfEdge_eq_iff_componentOfEdge
        hC cluster endEdge.1).mp (h endEdge hincident)
    · intro h endEdge hincident
      refine (definition57Exact_deletedClusterOfEdge_eq_iff_componentOfEdge
        hC cluster endEdge.1).mpr ?_
      have hmem := h endEdge hincident
      change data.incidence.moleculeComponentOfEdge endEdge.1 ∈
        {hC.deletedClusterEquivMoleculeComponent cluster} at hmem
      exact Finset.mem_singleton.mp hmem

/-- Atom bridge. -/
def definition57ExactClusterAtomBridge :
    Definition57DeletedTargetClusterAtom data cluster ≃
      ComponentRestrictionAtom data
        {hC.deletedClusterEquivMoleculeComponent cluster} :=
  Equiv.subtypeEquivRight fun atom => by
    rw [data.mem_atomsInMoleculeComponents_iff]
    constructor
    · rintro ⟨port, hatom, hcluster⟩
      refine ⟨data.incidence.portEdge port,
        data.incidence.portSide port, ?_, ?_⟩
      · show data.incidence.moleculeComponentOfEdge
            (data.incidence.portEdge port) ∈
          {hC.deletedClusterEquivMoleculeComponent cluster}
        rw [Finset.mem_singleton]
        exact (definition57Exact_deletedClusterOfEdge_eq_iff_componentOfEdge
          hC cluster (data.incidence.portEdge port)).mp hcluster
      · refine ⟨port, ?_, rfl⟩
        rw [RawIncidence.portsAtAtomOnSide, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hatom, rfl⟩
    · rintro ⟨edge, side, hedge, hincident⟩
      rcases hincident with ⟨port, hport, hportEdge⟩
      rw [RawIncidence.portsAtAtomOnSide, Finset.mem_filter] at hport
      refine ⟨port, hport.2.1, ?_⟩
      rw [hportEdge]
      refine (definition57Exact_deletedClusterOfEdge_eq_iff_componentOfEdge
        hC cluster edge).mpr ?_
      have hmem : data.incidence.moleculeComponentOfEdge edge ∈
          {hC.deletedClusterEquivMoleculeComponent cluster} := hedge
      exact Finset.mem_singleton.mp hmem

/-- Line bridge, through the shared certified bottom end. -/
def definition57ExactClusterLineBridge (wellFormed : data.WellFormed) :
    Definition57DeletedTargetClusterLine data wellFormed cluster ≃
      ComponentRestrictionLine data wellFormed.lineEndWellFormed
        {hC.deletedClusterEquivMoleculeComponent cluster} :=
  Equiv.subtypeEquivRight fun line => by
    rw [data.mem_linesInMoleculeComponents_iff]
    show data.incidence.deletedClusterOfEdge
        (wellFormed.lineEndWellFormed.bottomEndOf line).1 = cluster ↔
      data.incidence.moleculeComponentOfEdge
          (wellFormed.lineEndWellFormed.bottomEndOf line).1 ∈
        {hC.deletedClusterEquivMoleculeComponent cluster}
    rw [Finset.mem_singleton]
    exact definition57Exact_deletedClusterOfEdge_eq_iff_componentOfEdge
      hC cluster (wellFormed.lineEndWellFormed.bottomEndOf line).1

end

end Boltzmann.HardSphere
