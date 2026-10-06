module

public import Boltzmann.HardSphere.ExactPenroseEquation510CanonicalCarrierBoundary

/-!
# Every stored exact cluster reconstruction has its actual canonical carrier

A supplied equation-(5.10) cluster reconstruction records every carrier and
commuting law of its own all-O-deleted target. These data construct a full
`MoleculeDataIso` to that deletion's actual canonical cluster restriction.
The overridable `transportedCluster` field is first proved equal to the real
deletion image using a source deleted-edge representative and chain
naturality; its default value is NOT treated as a definitional identity.

All five carrier equivalences retain the same actual target identities.
The derived bottom/top-end maps commute with the stored ones, and the
initial-link law is proved by injectivity on the actual end carrier. Source
particle-line and deleted-edge ancestry are retained. Physical labels are
compared through the canonical source-line reader, without adding a global
label-bounds assumption or replacing the original reconstruction.

The source molecule and deletion are fixed throughout. This does not compare
deletions of different source molecules, commute deletion with component
restriction, transfer a physical indicator, or prove equation (5.59).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical

noncomputable section

private def throughFiberEquiv
    {A B C : Type*} {P Q : A → Prop}
    (first : B ≃ {value // P value}) (second : C ≃ {value // Q value})
    (membership : ∀ value, P value ↔ Q value) : B ≃ C :=
  first.trans ((Equiv.subtypeEquivRight membership).trans second.symm)

private theorem throughFiberEquiv_read
    {A B C : Type*} {P Q : A → Prop}
    (first : B ≃ {value // P value}) (second : C ≃ {value // Q value})
    (membership : ∀ value, P value ↔ Q value) (value : B) :
    (second (throughFiberEquiv first second membership value)).1 =
      (first value).1 :=
  congrArg (fun selected : {value // Q value} => selected.1)
    (second.apply_symm_apply ((Equiv.subtypeEquivRight membership) (first value)))

namespace Definition57ExactClusterReconstruction

variable {N ell : ℕ} {M : Definition57OneLayerMolecule ell}
    {cluster : Definition57ExactCluster M.molecule}
    {C : Definition53OneLayerCMolecule N ell}
    (R : Definition57ExactClusterReconstruction M cluster C)

/-- The stored target cluster is forced to be the real deletion image by
the source-to-target representative law. The field's default is overridable,
so this conclusion requires proof even for a supplied reconstruction. -/
theorem transportedCluster_eq :
    R.transportedCluster =
      definition57AllODeletionCluster R.globalDeletion.deletion cluster := by
  let representative := Quotient.out cluster
  let edge : Definition57ExactClusterDeletedEdge M cluster :=
    ⟨M.molecule.data.incidence.maximalOvSegmentOf representative,
      representative, M.molecule.data.incidence.mem_maximalOvSegmentOf representative,
      Quotient.out_eq cluster⟩
  have selectedOwner : definition57ExactClusterOfEdge M.molecule
      (Classical.choose edge.1.nonempty) = cluster :=
    definition57ExactDeletedEdgeBelongsToCluster_unique M edge.1
      ⟨Classical.choose edge.1.nonempty, Classical.choose_spec edge.1.nonempty, rfl⟩
      edge.2
  calc
    R.transportedCluster = R.globalDeletion.target.incidence.deletedClusterOfEdge
        (R.sourceDeletedEdgeTargetEquiv edge).1 :=
      (R.sourceDeletedEdgeTargetEquiv edge).2.symm
    _ = R.globalDeletion.target.incidence.deletedClusterOfEdge
        (definition57AllODeletionEdgeMap R.globalDeletion.deletion
          (Classical.choose edge.1.nonempty)) :=
      congrArg R.globalDeletion.target.incidence.deletedClusterOfEdge
        (R.sourceDeletedEdgeTargetEquiv_map edge)
    _ = definition57AllODeletionClusterEquiv R.globalDeletion.deletion
        (M.molecule.data.incidence.deletedClusterOfEdge
          (Classical.choose edge.1.nonempty)) :=
      definition57AllODeletion_deletedClusterOfEdge_map R.globalDeletion.deletion _
    _ = definition57AllODeletionCluster R.globalDeletion.deletion cluster :=
      congrArg (definition57AllODeletionClusterEquiv R.globalDeletion.deletion)
        selectedOwner

/-- Full molecule-data isomorphism to the actual canonical restriction of
the SAME deletion target. Every map preserves its actual target identity. -/
def canonicalDataIso :
    MoleculeDataIso C.data
      (definition57ExactClusterReconstructionData M R.globalDeletion cluster) := by
  let atomMap := throughFiberEquiv R.targetAtomEquiv
    (definition57ExactClusterTargetAtomEquiv M R.globalDeletion cluster)
    (by intro atom; rw [R.transportedCluster_eq])
  let edgeMap := throughFiberEquiv R.targetEdgeEquiv
    (definition57ExactClusterTargetEdgeEquiv M R.globalDeletion cluster)
    (by intro edge; rw [R.transportedCluster_eq])
  let portMap := throughFiberEquiv R.targetPortEquiv
    (definition57ExactClusterTargetPortEquiv M R.globalDeletion cluster)
    (by intro port; rw [R.transportedCluster_eq])
  let lineMap := throughFiberEquiv R.targetLineEquiv
    (definition57ExactClusterTargetLineEquiv M R.globalDeletion cluster)
    (by intro line; rw [R.transportedCluster_eq])
  let linkMap := throughFiberEquiv R.targetLinkEquiv
    (definition57ExactClusterTargetLinkEquiv M R.globalDeletion cluster)
    (by intro link; rw [R.transportedCluster_eq])
  have atom_read (atom : C.data.incidence.Atom) :
      (definition57ExactClusterTargetAtomEquiv M R.globalDeletion cluster
        (atomMap atom)).1 = (R.targetAtomEquiv atom).1 :=
    throughFiberEquiv_read _ _ _ atom
  have edge_read (edge : C.data.incidence.Edge) :
      (definition57ExactClusterTargetEdgeEquiv M R.globalDeletion cluster
        (edgeMap edge)).1 = (R.targetEdgeEquiv edge).1 :=
    throughFiberEquiv_read _ _ _ edge
  have port_read (port : C.data.incidence.Port) :
      (definition57ExactClusterTargetPortEquiv M R.globalDeletion cluster
        (portMap port)).1 = (R.targetPortEquiv port).1 :=
    throughFiberEquiv_read _ _ _ port
  have line_read (line : C.data.incidence.Line) :
      (definition57ExactClusterTargetLineEquiv M R.globalDeletion cluster
        (lineMap line)).1 = (R.targetLineEquiv line).1 :=
    throughFiberEquiv_read _ _ _ line
  have link_read (link : C.data.incidence.Link) :
      (definition57ExactClusterTargetLinkEquiv M R.globalDeletion cluster
        (linkMap link)).1 = (R.targetLinkEquiv link).1 :=
    throughFiberEquiv_read _ _ _ link
  let incidenceIso : RawIncidenceIso C.data.incidence
      (definition57ExactClusterReconstructionData M R.globalDeletion cluster).incidence :=
    { atomEquiv := atomMap
      edgeEquiv := edgeMap
      portEquiv := portMap
      lineEquiv := lineMap
      linkEquiv := linkMap
      atomKind_map := fun atom => by
        rw [← definition57ExactClusterTargetAtomKind_map, atom_read,
          R.targetAtomKind_map]
      edgeForm_map := fun edge => by
        rw [← definition57ExactClusterTargetEdgeForm_map, edge_read,
          R.targetEdgeForm_map]
      portEdge_map := fun port => by
        apply (definition57ExactClusterTargetEdgeEquiv
          M R.globalDeletion cluster).injective
        apply Subtype.ext
        rw [← definition57ExactClusterTargetPortEdge_map, port_read,
          R.targetPortEdge_map, edge_read]
      portAtom_map := fun port => by
        apply (definition57ExactClusterTargetAtomEquiv
          M R.globalDeletion cluster).injective
        apply Subtype.ext
        rw [← definition57ExactClusterTargetPortAtom_map, port_read,
          R.targetPortAtom_map, atom_read]
      portSide_map := fun port => by
        rw [← definition57ExactClusterTargetPortSide_map, port_read,
          R.targetPortSide_map]
      lineOfEdge_map := fun edge => by
        apply (definition57ExactClusterTargetLineEquiv
          M R.globalDeletion cluster).injective
        apply Subtype.ext
        rw [← definition57ExactClusterTargetLineOfEdge_map, edge_read,
          R.targetLineOfEdge_map, line_read] }
  have bottom_read (endEdge : C.data.incidence.BottomEnd) :
      (definition57ExactClusterTargetBottomEndEquiv M R.globalDeletion cluster
        (incidenceIso.bottomEndEquiv endEdge)).1 = (R.targetBottomEndEquiv endEdge).1 := by
    apply Subtype.ext
    rw [definition57ExactClusterTargetBottomEnd_edge_map,
      RawIncidenceIso.coe_bottomEndEquiv]
    exact (edge_read endEdge.1).trans (R.targetBottomEnd_edge_map endEdge).symm
  refine
    { incidenceIso := incidenceIso
      bounds_eq := R.targetBounds_eq.trans
        (definition57ExactClusterTargetBounds_eq M R.globalDeletion cluster).symm
      atomLayer_map := ?_
      startLayer_map := ?_
      finishLayer_map := ?_
      linkEnds_map := ?_ }
  · intro atom
    change ((definition57ExactClusterReconstructionData
      M R.globalDeletion cluster).layers.atomLayer (atomMap atom)).1 = _
    rw [← definition57ExactClusterTargetAtomLayer_map, atom_read, R.targetAtomLayer_map]
  · intro line
    change ((definition57ExactClusterReconstructionData
      M R.globalDeletion cluster).layers.startLayer (lineMap line)).1 = _
    rw [← definition57ExactClusterTargetStartLayer_map, line_read, R.targetStartLayer_map]
  · intro line
    change FinishLayer.exactCode ((definition57ExactClusterReconstructionData
      M R.globalDeletion cluster).layers.finishLayer (lineMap line)) = _
    rw [← definition57ExactClusterTargetFinishLayer_map, line_read, R.targetFinishLayer_map]
  · intro link
    apply Sym2.map.injective (f := fun endEdge =>
      (definition57ExactClusterTargetBottomEndEquiv M R.globalDeletion cluster endEdge).1)
      (fun first second heq => (definition57ExactClusterTargetBottomEndEquiv
        M R.globalDeletion cluster).injective (Subtype.ext heq))
    rw [← definition57ExactClusterTargetLinkEnds_map, link_read,
      R.targetLinkEnds_map, Sym2.map_map]
    apply congrArg (fun map : C.data.incidence.BottomEnd →
      R.globalDeletion.target.incidence.BottomEnd =>
        Sym2.map map (C.data.links.linkEnds link))
    funext endEdge
    exact (bottom_read endEdge).symm

/-- The full isomorphism reads exactly the original stored target line. -/
theorem canonicalDataIso_targetLine (line : C.data.incidence.Line) :
    (definition57ExactClusterTargetLineEquiv M R.globalDeletion cluster
      (R.canonicalDataIso.incidenceIso.lineEquiv line)).1 =
      (R.targetLineEquiv line).1 :=
  throughFiberEquiv_read R.targetLineEquiv
    (definition57ExactClusterTargetLineEquiv M R.globalDeletion cluster)
    (by intro sourceLine; rw [R.transportedCluster_eq]) line

/-- The full isomorphism reads exactly the original stored target edge. -/
theorem canonicalDataIso_targetEdge (edge : C.data.incidence.Edge) :
    (definition57ExactClusterTargetEdgeEquiv M R.globalDeletion cluster
      (R.canonicalDataIso.incidenceIso.edgeEquiv edge)).1 =
      (R.targetEdgeEquiv edge).1 :=
  throughFiberEquiv_read R.targetEdgeEquiv
    (definition57ExactClusterTargetEdgeEquiv M R.globalDeletion cluster)
    (by intro sourceEdge; rw [R.transportedCluster_eq]) edge

/-- The induced bottom-end map agrees on actual target bottom ends with
the stored reconstruction's independent bottom-end equivalence. -/
theorem canonicalDataIso_targetBottomEnd (endEdge : C.data.incidence.BottomEnd) :
    (definition57ExactClusterTargetBottomEndEquiv M R.globalDeletion cluster
      (R.canonicalDataIso.incidenceIso.bottomEndEquiv endEdge)).1 =
      (R.targetBottomEndEquiv endEdge).1 := by
  apply Subtype.ext
  rw [definition57ExactClusterTargetBottomEnd_edge_map,
    RawIncidenceIso.coe_bottomEndEquiv, R.canonicalDataIso_targetEdge]
  exact (R.targetBottomEnd_edge_map endEdge).symm

/-- The induced top-end map likewise retains the same actual target end,
including free/fixed and empty-end status. -/
theorem canonicalDataIso_targetTopEnd (endEdge : C.data.incidence.TopEnd) :
    (definition57ExactClusterTargetTopEndEquiv M R.globalDeletion cluster
      (R.canonicalDataIso.incidenceIso.topEndEquiv endEdge)).1 =
      (R.targetTopEndEquiv endEdge).1 := by
  apply Subtype.ext
  rw [definition57ExactClusterTargetTopEnd_edge_map,
    RawIncidenceIso.coe_topEndEquiv, R.canonicalDataIso_targetEdge]
  exact (R.targetTopEnd_edge_map endEdge).symm

/-- The canonical source-line reader of the mapped line is the ORIGINAL
stored source-line reader. Bottom-end transport is proved, not assumed. -/
theorem canonicalDataIso_sourceLine (line : C.data.incidence.Line) :
    definition57ExactClusterReconstructionLineEquiv M R.globalDeletion cluster
        (definition57AllODeletionBottomEndTransport_proved R.globalDeletion.deletion
          M.molecule.wellFormed R.globalDeletion.wellFormed)
        (R.canonicalDataIso.incidenceIso.lineEquiv line) = R.lineEquiv line := by
  apply Subtype.ext
  apply R.globalDeletion.deletion.lineEquiv.injective
  calc
    _ = (definition57ExactClusterTargetLineEquiv M R.globalDeletion cluster
        (R.canonicalDataIso.incidenceIso.lineEquiv line)).1 :=
      (definition57ExactCluster_targetLineEquiv_source M R.globalDeletion cluster
        (definition57AllODeletionBottomEndTransport_proved R.globalDeletion.deletion
          M.molecule.wellFormed R.globalDeletion.wellFormed) _).symm
    _ = (R.targetLineEquiv line).1 := R.canonicalDataIso_targetLine line
    _ = R.globalDeletion.deletion.lineEquiv (R.lineEquiv line).1 :=
      R.targetLineEquiv_source line

/-- Physical-label preservation through the canonical source-line reader.
No global source-label bounds are needed beyond the supplied reconstruction. -/
theorem canonicalDataIso_physicalLabel (line : C.data.incidence.Line) :
    (C.particleLabel line).1 = M.molecule.labels
      (definition57ExactClusterReconstructionLineEquiv M R.globalDeletion cluster
        (definition57AllODeletionBottomEndTransport_proved R.globalDeletion.deletion
          M.molecule.wellFormed R.globalDeletion.wellFormed)
        (R.canonicalDataIso.incidenceIso.lineEquiv line)).1 := by
  rw [R.canonicalDataIso_sourceLine]
  exact R.label_eq line

/-- The canonical deleted-edge source reader preserves the original
stored maximal-segment ancestry of every reconstructed raw edge. -/
theorem canonicalDataIso_sourceDeletedEdge (edge : C.data.incidence.Edge) :
    definition57ExactClusterReconstructionDeletedEdgeEquiv M R.globalDeletion cluster
      ((definition57ExactClusterReconstructionData M R.globalDeletion cluster
        ).incidence.maximalOvSegmentOf (R.canonicalDataIso.incidenceIso.edgeEquiv edge)) =
      R.deletedEdgeEquiv (C.data.incidence.maximalOvSegmentOf edge) := by
  apply (definition57ExactClusterSourceDeletedEdgeTargetEquiv
    M R.globalDeletion cluster).injective
  apply Subtype.ext
  rw [← definition57ExactCluster_targetEdgeEquiv_source,
    R.canonicalDataIso_targetEdge, R.targetEdgeEquiv_source,
    R.sourceDeletedEdgeTargetEquiv_map,
    definition57ExactClusterSourceDeletedEdgeTargetEquiv_map]

end Definition57ExactClusterReconstruction

end

end Boltzmann.HardSphere
