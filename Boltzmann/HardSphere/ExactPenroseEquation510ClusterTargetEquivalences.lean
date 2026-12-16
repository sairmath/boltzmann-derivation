module

public import Boltzmann.HardSphere.ExactPenroseEquation510ClusterCarrierBridges

/-!
# Target-side equivalences of the canonical cluster reconstruction

Stage 3b of the per-molecule equation-(5.10) carrier boundary inhabitants.
The canonical reconstructed cluster carrier is the canonical restriction
of the O-deleted target, so composing the restriction namings with the
carrier bridges yields the seven target-side equivalences demanded by the
reconstruction interface, each preserving the underlying identity.  The
first batch of commuting laws — atom kinds, edge forms, side-resolved
ports, line ownership, and layer bounds — follows from the corresponding
naming lemmas.

Everything here is proved; the remaining commuting laws and the
source-quotient equivalences are later stages.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction

noncomputable section

variable {ell : ℕ} (M : Definition57OneLayerMolecule ell)
  (globalDeletion : AllODeletedCMolecule M.molecule.data)
  (cluster : Definition57ExactCluster M.molecule)

/-- Target-side atom equivalence of the canonical reconstruction. -/
def definition57ExactClusterTargetAtomEquiv :
    (definition57ExactClusterReconstructionData
        M globalDeletion cluster).incidence.Atom ≃
      Definition57DeletedTargetClusterAtom globalDeletion.target
        (definition57AllODeletionCluster globalDeletion.deletion cluster) :=
  ((componentRestrictionAtomNaming globalDeletion.target
    {definition57ExactClusterTargetComponent M globalDeletion
      cluster}).symm).trans
    (definition57ExactClusterAtomBridge globalDeletion.isCMolecule
      (definition57AllODeletionCluster globalDeletion.deletion
        cluster)).symm

/-- Target-side edge equivalence of the canonical reconstruction. -/
def definition57ExactClusterTargetEdgeEquiv :
    (definition57ExactClusterReconstructionData
        M globalDeletion cluster).incidence.Edge ≃
      Definition57DeletedTargetClusterEdge globalDeletion.target
        (definition57AllODeletionCluster globalDeletion.deletion cluster) :=
  ((componentRestrictionEdgeNaming globalDeletion.target
    {definition57ExactClusterTargetComponent M globalDeletion
      cluster}).symm).trans
    (definition57ExactClusterEdgeBridge globalDeletion.isCMolecule
      (definition57AllODeletionCluster globalDeletion.deletion
        cluster)).symm

/-- Target-side port equivalence of the canonical reconstruction. -/
def definition57ExactClusterTargetPortEquiv :
    (definition57ExactClusterReconstructionData
        M globalDeletion cluster).incidence.Port ≃
      Definition57DeletedTargetClusterPort globalDeletion.target
        (definition57AllODeletionCluster globalDeletion.deletion cluster) :=
  ((componentRestrictionPortNaming globalDeletion.target
    {definition57ExactClusterTargetComponent M globalDeletion
      cluster}).symm).trans
    (definition57ExactClusterPortBridge globalDeletion.isCMolecule
      (definition57AllODeletionCluster globalDeletion.deletion
        cluster)).symm

/-- Target-side line equivalence of the canonical reconstruction. -/
def definition57ExactClusterTargetLineEquiv :
    (definition57ExactClusterReconstructionData
        M globalDeletion cluster).incidence.Line ≃
      Definition57DeletedTargetClusterLine globalDeletion.target
        globalDeletion.wellFormed
        (definition57AllODeletionCluster globalDeletion.deletion cluster) :=
  ((componentRestrictionLineNaming globalDeletion.target
    globalDeletion.wellFormed
    {definition57ExactClusterTargetComponent M globalDeletion
      cluster}).symm).trans
    (definition57ExactClusterLineBridge globalDeletion.isCMolecule
      (definition57AllODeletionCluster globalDeletion.deletion cluster)
      globalDeletion.wellFormed).symm

/-- Target-side bottom-end equivalence of the canonical reconstruction. -/
def definition57ExactClusterTargetBottomEndEquiv :
    (definition57ExactClusterReconstructionData
        M globalDeletion cluster).incidence.BottomEnd ≃
      Definition57DeletedTargetClusterBottomEnd globalDeletion.target
        (definition57AllODeletionCluster globalDeletion.deletion cluster) :=
  ((bottomEndNaming globalDeletion.wellFormed
    {definition57ExactClusterTargetComponent M globalDeletion
      cluster}).symm).trans
    (definition57ExactClusterBottomEndBridge globalDeletion.isCMolecule
      (definition57AllODeletionCluster globalDeletion.deletion
        cluster)).symm

/-- Target-side top-end equivalence of the canonical reconstruction. -/
def definition57ExactClusterTargetTopEndEquiv :
    (definition57ExactClusterReconstructionData
        M globalDeletion cluster).incidence.TopEnd ≃
      Definition57DeletedTargetClusterTopEnd globalDeletion.target
        (definition57AllODeletionCluster globalDeletion.deletion cluster) :=
  ((topEndNaming globalDeletion.wellFormed
    {definition57ExactClusterTargetComponent M globalDeletion
      cluster}).symm).trans
    (definition57ExactClusterTopEndBridge globalDeletion.isCMolecule
      (definition57AllODeletionCluster globalDeletion.deletion
        cluster)).symm

/-- Target-side link equivalence of the canonical reconstruction. -/
def definition57ExactClusterTargetLinkEquiv :
    (definition57ExactClusterReconstructionData
        M globalDeletion cluster).incidence.Link ≃
      Definition57DeletedTargetClusterLink globalDeletion.target
        (definition57AllODeletionCluster globalDeletion.deletion cluster) :=
  ((componentRestrictionLinkNaming globalDeletion.target
    {definition57ExactClusterTargetComponent M globalDeletion
      cluster}).symm).trans
    (definition57ExactClusterLinkBridge globalDeletion.isCMolecule
      (definition57AllODeletionCluster globalDeletion.deletion
        cluster)).symm

/-! ## First batch of commuting laws -/

/-- Atom kinds commute with the target-side atom equivalence. -/
theorem definition57ExactClusterTargetAtomKind_map
    (atom : (definition57ExactClusterReconstructionData
      M globalDeletion cluster).incidence.Atom) :
    globalDeletion.target.incidence.atomKind
        (definition57ExactClusterTargetAtomEquiv
          M globalDeletion cluster atom).1 =
      (definition57ExactClusterReconstructionData
        M globalDeletion cluster).incidence.atomKind atom := by
  have h := atomKind_naming globalDeletion.wellFormed
    {definition57ExactClusterTargetComponent M globalDeletion cluster}
    ((componentRestrictionAtomNaming globalDeletion.target
      {definition57ExactClusterTargetComponent M globalDeletion
        cluster}).symm atom)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- Edge forms commute with the target-side edge equivalence. -/
theorem definition57ExactClusterTargetEdgeForm_map
    (edge : (definition57ExactClusterReconstructionData
      M globalDeletion cluster).incidence.Edge) :
    globalDeletion.target.incidence.edgeForm
        (definition57ExactClusterTargetEdgeEquiv
          M globalDeletion cluster edge).1 =
      (definition57ExactClusterReconstructionData
        M globalDeletion cluster).incidence.edgeForm edge := by
  have h := edgeForm_naming globalDeletion.wellFormed
    {definition57ExactClusterTargetComponent M globalDeletion cluster}
    ((componentRestrictionEdgeNaming globalDeletion.target
      {definition57ExactClusterTargetComponent M globalDeletion
        cluster}).symm edge)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- Port sides commute with the target-side port equivalence. -/
theorem definition57ExactClusterTargetPortSide_map
    (port : (definition57ExactClusterReconstructionData
      M globalDeletion cluster).incidence.Port) :
    globalDeletion.target.incidence.portSide
        (definition57ExactClusterTargetPortEquiv
          M globalDeletion cluster port).1 =
      (definition57ExactClusterReconstructionData
        M globalDeletion cluster).incidence.portSide port := by
  have h := portSide_naming globalDeletion.wellFormed
    {definition57ExactClusterTargetComponent M globalDeletion cluster}
    ((componentRestrictionPortNaming globalDeletion.target
      {definition57ExactClusterTargetComponent M globalDeletion
        cluster}).symm port)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- Port-to-edge incidence commutes with the target-side equivalences. -/
theorem definition57ExactClusterTargetPortEdge_map
    (port : (definition57ExactClusterReconstructionData
      M globalDeletion cluster).incidence.Port) :
    globalDeletion.target.incidence.portEdge
        (definition57ExactClusterTargetPortEquiv
          M globalDeletion cluster port).1 =
      (definition57ExactClusterTargetEdgeEquiv M globalDeletion cluster
        ((definition57ExactClusterReconstructionData
          M globalDeletion cluster).incidence.portEdge port)).1 := by
  have h := portEdge_naming globalDeletion.wellFormed
    {definition57ExactClusterTargetComponent M globalDeletion cluster}
    ((componentRestrictionPortNaming globalDeletion.target
      {definition57ExactClusterTargetComponent M globalDeletion
        cluster}).symm port)
  rw [Equiv.apply_symm_apply] at h
  show globalDeletion.target.incidence.portEdge
      ((componentRestrictionPortNaming globalDeletion.target
        {definition57ExactClusterTargetComponent M globalDeletion
          cluster}).symm port).1 =
    ((componentRestrictionEdgeNaming globalDeletion.target
      {definition57ExactClusterTargetComponent M globalDeletion
        cluster}).symm
      ((definition57ExactClusterReconstructionData
        M globalDeletion cluster).incidence.portEdge port)).1
  have hedge :
      ((componentRestrictionPortNaming globalDeletion.target
        {definition57ExactClusterTargetComponent M globalDeletion
          cluster}).symm port).edge =
      (componentRestrictionEdgeNaming globalDeletion.target
        {definition57ExactClusterTargetComponent M globalDeletion
          cluster}).symm
        ((definition57ExactClusterReconstructionData
          M globalDeletion cluster).incidence.portEdge port) := by
    apply (componentRestrictionEdgeNaming globalDeletion.target
      {definition57ExactClusterTargetComponent M globalDeletion
        cluster}).injective
    rw [Equiv.apply_symm_apply]
    exact h.symm
  exact congrArg Subtype.val hedge

/-- Layer bounds of the canonical carrier are the target bounds. -/
theorem definition57ExactClusterTargetBounds_eq :
    (definition57ExactClusterReconstructionData
        M globalDeletion cluster).layers.bounds =
      globalDeletion.target.layers.bounds :=
  rfl

/-- Atom layers commute with the target-side atom equivalence. -/
theorem definition57ExactClusterTargetAtomLayer_map
    (atom : (definition57ExactClusterReconstructionData
      M globalDeletion cluster).incidence.Atom) :
    (globalDeletion.target.layers.atomLayer
        (definition57ExactClusterTargetAtomEquiv
          M globalDeletion cluster atom).1).1 =
      ((definition57ExactClusterReconstructionData
        M globalDeletion cluster).layers.atomLayer atom).1 := by
  have h := atomLayer_naming globalDeletion.wellFormed
    {definition57ExactClusterTargetComponent M globalDeletion cluster}
    ((componentRestrictionAtomNaming globalDeletion.target
      {definition57ExactClusterTargetComponent M globalDeletion
        cluster}).symm atom)
  rw [Equiv.apply_symm_apply] at h
  exact (congrArg Subtype.val h).symm

/-- Start layers commute with the target-side line equivalence. -/
theorem definition57ExactClusterTargetStartLayer_map
    (line : (definition57ExactClusterReconstructionData
      M globalDeletion cluster).incidence.Line) :
    (globalDeletion.target.layers.startLayer
        (definition57ExactClusterTargetLineEquiv
          M globalDeletion cluster line).1).1 =
      ((definition57ExactClusterReconstructionData
        M globalDeletion cluster).layers.startLayer line).1 := by
  have h := startLayer_naming globalDeletion.wellFormed
    {definition57ExactClusterTargetComponent M globalDeletion cluster}
    ((componentRestrictionLineNaming globalDeletion.target
      globalDeletion.wellFormed
      {definition57ExactClusterTargetComponent M globalDeletion
        cluster}).symm line)
  rw [Equiv.apply_symm_apply] at h
  exact (congrArg Subtype.val h).symm

/-- Finish layers commute with the target-side line equivalence. -/
theorem definition57ExactClusterTargetFinishLayer_map
    (line : (definition57ExactClusterReconstructionData
      M globalDeletion cluster).incidence.Line) :
    FinishLayer.exactCode
        (globalDeletion.target.layers.finishLayer
          (definition57ExactClusterTargetLineEquiv
            M globalDeletion cluster line).1) =
      FinishLayer.exactCode
        ((definition57ExactClusterReconstructionData
          M globalDeletion cluster).layers.finishLayer line) := by
  have h := finishLayer_naming globalDeletion.wellFormed
    {definition57ExactClusterTargetComponent M globalDeletion cluster}
    ((componentRestrictionLineNaming globalDeletion.target
      globalDeletion.wellFormed
      {definition57ExactClusterTargetComponent M globalDeletion
        cluster}).symm line)
  rw [Equiv.apply_symm_apply] at h
  exact (congrArg FinishLayer.exactCode h).symm

/-- Bottom-end edges commute with the target-side equivalences. -/
theorem definition57ExactClusterTargetBottomEnd_edge_map
    (endEdge : (definition57ExactClusterReconstructionData
      M globalDeletion cluster).incidence.BottomEnd) :
    (definition57ExactClusterTargetBottomEndEquiv
        M globalDeletion cluster endEdge).1.1 =
      (definition57ExactClusterTargetEdgeEquiv M globalDeletion cluster
        endEdge.1).1 := by
  have h := bottomEndNaming_edge globalDeletion.wellFormed
    (components := {(definition57ExactClusterTargetComponent M globalDeletion
      cluster)})
    ((bottomEndNaming globalDeletion.wellFormed
      {definition57ExactClusterTargetComponent M globalDeletion
        cluster}).symm endEdge)
  rw [Equiv.apply_symm_apply] at h
  have hedge :
      (componentRestrictionEdgeNaming globalDeletion.target
        {definition57ExactClusterTargetComponent M globalDeletion
          cluster}).symm endEdge.1 =
      ⟨((bottomEndNaming globalDeletion.wellFormed
          {definition57ExactClusterTargetComponent M globalDeletion
            cluster}).symm endEdge).1.1,
        (globalDeletion.target.mem_edgesInMoleculeComponents_iff _ _).mpr
          ((bottomEndNaming globalDeletion.wellFormed
            {definition57ExactClusterTargetComponent M globalDeletion
              cluster}).symm endEdge).2⟩ := by
    apply (componentRestrictionEdgeNaming globalDeletion.target
      {definition57ExactClusterTargetComponent M globalDeletion
        cluster}).injective
    rw [Equiv.apply_symm_apply]
    exact h
  exact (congrArg Subtype.val hedge).symm

/-- Top-end edges commute with the target-side equivalences. -/
theorem definition57ExactClusterTargetTopEnd_edge_map
    (endEdge : (definition57ExactClusterReconstructionData
      M globalDeletion cluster).incidence.TopEnd) :
    (definition57ExactClusterTargetTopEndEquiv
        M globalDeletion cluster endEdge).1.1 =
      (definition57ExactClusterTargetEdgeEquiv M globalDeletion cluster
        endEdge.1).1 := by
  have h := topEndNaming_edge globalDeletion.wellFormed
    (components := {(definition57ExactClusterTargetComponent M globalDeletion
      cluster)})
    ((topEndNaming globalDeletion.wellFormed
      {definition57ExactClusterTargetComponent M globalDeletion
        cluster}).symm endEdge)
  rw [Equiv.apply_symm_apply] at h
  have hedge :
      (componentRestrictionEdgeNaming globalDeletion.target
        {definition57ExactClusterTargetComponent M globalDeletion
          cluster}).symm endEdge.1 =
      ⟨((topEndNaming globalDeletion.wellFormed
          {definition57ExactClusterTargetComponent M globalDeletion
            cluster}).symm endEdge).1.1,
        (globalDeletion.target.mem_edgesInMoleculeComponents_iff _ _).mpr
          ((topEndNaming globalDeletion.wellFormed
            {definition57ExactClusterTargetComponent M globalDeletion
              cluster}).symm endEdge).2⟩ := by
    apply (componentRestrictionEdgeNaming globalDeletion.target
      {definition57ExactClusterTargetComponent M globalDeletion
        cluster}).injective
    rw [Equiv.apply_symm_apply]
    exact h
  exact (congrArg Subtype.val hedge).symm

/-- Line ownership commutes with the target-side equivalences. -/
theorem definition57ExactClusterTargetLineOfEdge_map
    (edge : (definition57ExactClusterReconstructionData
      M globalDeletion cluster).incidence.Edge) :
    globalDeletion.target.incidence.lineOfEdge
        (definition57ExactClusterTargetEdgeEquiv
          M globalDeletion cluster edge).1 =
      (definition57ExactClusterTargetLineEquiv M globalDeletion cluster
        ((definition57ExactClusterReconstructionData
          M globalDeletion cluster).incidence.lineOfEdge edge)).1 := by
  have h := lineOfEdge_naming globalDeletion.wellFormed
    {definition57ExactClusterTargetComponent M globalDeletion cluster}
    ((componentRestrictionEdgeNaming globalDeletion.target
      {definition57ExactClusterTargetComponent M globalDeletion
        cluster}).symm edge)
  rw [Equiv.apply_symm_apply] at h
  have hline :
      (componentRestrictionLineNaming globalDeletion.target
        globalDeletion.wellFormed
        {definition57ExactClusterTargetComponent M globalDeletion
          cluster}).symm
        ((definition57ExactClusterReconstructionData
          M globalDeletion cluster).incidence.lineOfEdge edge) =
      ((componentRestrictionEdgeNaming globalDeletion.target
        {definition57ExactClusterTargetComponent M globalDeletion
          cluster}).symm edge).line globalDeletion.wellFormed := by
    apply (componentRestrictionLineNaming globalDeletion.target
      globalDeletion.wellFormed
      {definition57ExactClusterTargetComponent M globalDeletion
        cluster}).injective
    rw [Equiv.apply_symm_apply]
    exact h
  exact (congrArg Subtype.val hline).symm

end

end Boltzmann.HardSphere
