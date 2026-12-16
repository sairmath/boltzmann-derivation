module

public import Boltzmann.HardSphere.ExactPenroseEquation510BottomEndTransport
public import Boltzmann.HardSphere.ExactPenroseEquation510ClauseDischarge
public import Boltzmann.HardSphere.ExactPenroseEquation510UniformCarrierFamily

/-!
# The conditional canonical equation-(5.10) carrier boundary

The ambient realization of a one-layer molecule is constructed canonically
from the two ambient-label hypotheses: the particle set is the image of
the line labels, and the label equivalence is the induced bijection, with
the label clause holding definitionally.

The joined-pair presentation is constructed canonically for an arbitrary
reconstruction family: the Sym2 presentation and the joining O-atom are
chosen from the membership witness of the second-product index, and the
representing edges in the two reconstructed C-molecules are chosen from
the segments obtained by inverting the reconstruction's deleted-edge
equivalences, with the representation clauses closed by uniqueness of the
maximal ov-segment containing an edge.

Together with the conditional canonical reconstruction family these
assemble a conditional inhabitant of the complete equation-(5.10) carrier
boundary — the per-molecule input of the uniform certified factor family —
whose only named inputs are the two label hypotheses, the bottom-end
transport, and the bundled reconstruction clauses.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {N ell : ℕ} (M : Definition57OneLayerMolecule ell)

/-- The canonical ambient realization induced by the ambient-label
hypotheses: particles are the line labels themselves. -/
def definition57ExactCanonicalAmbientRealization
    (labelBounds : ∀ line : M.molecule.data.incidence.Line,
      M.molecule.labels line ∈ Finset.Icc 1 N)
    (labelInjective : Function.Injective M.molecule.labels) :
    Definition57ExactAmbientRealization N M where
  particleSet := Finset.image
    (fun line => (⟨M.molecule.labels line,
      labelBounds line⟩ : Definition46ParticleLabel N)) Finset.univ
  lineLabelEquiv := Equiv.ofBijective
    (fun line => ⟨⟨M.molecule.labels line, labelBounds line⟩,
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
    (by
      constructor
      · intro first second h
        have hval := congrArg Subtype.val (congrArg Subtype.val h)
        dsimp only at hval
        exact labelInjective hval
      · rintro ⟨⟨label, hlabel⟩, hmem⟩
        rcases Finset.mem_image.mp hmem with ⟨line, -, hline⟩
        exact ⟨line, Subtype.ext (Subtype.ext (congrArg Subtype.val hline))⟩)
  label_eq _ := rfl

/-- The canonical joined-pair presentation over an arbitrary reconstruction
family: presentation data are chosen from the index's membership witness,
and the representing edges are chosen from the inverted deleted-edge
segments, whose representation clauses hold by uniqueness of the containing
maximal ov-segment. -/
def definition57ExactCanonicalJoinedPairCarrierRealization
    (clusters : Definition57ExactClusterReconstructionFamily N ell M)
    (pair : Definition57ExactJoinedClusterEdgePair M) :
    Definition57ExactJoinedPairCarrierRealization M clusters pair :=
  let first := Classical.choose pair.2.1
  let hsecond := Classical.choose_spec pair.2.1
  let second := Classical.choose hsecond
  let hprops := Classical.choose_spec hsecond
  let firstSegment :=
    (clusters.realizes first.1).deletedEdgeEquiv.symm first.2
  let secondSegment :=
    (clusters.realizes second.1).deletedEdgeEquiv.symm second.2
  { first := first
    second := second
    clusters_ne := hprops.1
    pair_eq := hprops.2
    joiningAtom := Classical.choose pair.2.2
    joiningAtom_eq := Classical.choose_spec pair.2.2
    firstEdge := Classical.choose firstSegment.nonempty
    secondEdge := Classical.choose secondSegment.nonempty
    firstEdge_eq := by
      have hsegment :
          (clusters.molecule first.1).data.incidence.maximalOvSegmentOf
            (Classical.choose firstSegment.nonempty) = firstSegment :=
        ((clusters.molecule first.1).data.incidence.existsUnique_maximalOvSegment
          (Classical.choose firstSegment.nonempty)).unique
          ((clusters.molecule first.1).data.incidence.mem_maximalOvSegmentOf
            (Classical.choose firstSegment.nonempty))
          (Classical.choose_spec firstSegment.nonempty)
      rw [hsegment]
      exact (clusters.realizes first.1).deletedEdgeEquiv.apply_symm_apply
        first.2
    secondEdge_eq := by
      have hsegment :
          (clusters.molecule second.1).data.incidence.maximalOvSegmentOf
            (Classical.choose secondSegment.nonempty) = secondSegment :=
        ((clusters.molecule
          second.1).data.incidence.existsUnique_maximalOvSegment
          (Classical.choose secondSegment.nonempty)).unique
          ((clusters.molecule second.1).data.incidence.mem_maximalOvSegmentOf
            (Classical.choose secondSegment.nonempty))
          (Classical.choose_spec secondSegment.nonempty)
      rw [hsegment]
      exact (clusters.realizes second.1).deletedEdgeEquiv.apply_symm_apply
        second.2 }

variable (globalDeletion : AllODeletedCMolecule M.molecule.data)

/-- The conditional canonical equation-(5.10) carrier boundary: the
reconstruction family, the ambient realization, and the joined-pair
presentations are all canonical, so the only named inputs are the two
label hypotheses, the bottom-end transport, and the bundled reconstruction
clauses. -/
def definition57ExactCanonicalCarrierBoundary
    (labelBounds : ∀ line : M.molecule.data.incidence.Line,
      M.molecule.labels line ∈ Finset.Icc 1 N)
    (labelInjective : Function.Injective M.molecule.labels)
    (htransport : Definition57AllODeletionBottomEndTransport
      globalDeletion.deletion M.molecule.wellFormed
      globalDeletion.wellFormed)
    (clauses : Definition57ExactClusterReconstructionClauseHypotheses
      M globalDeletion htransport) :
    Definition57ExactEquation510CarrierBoundary N ell M where
  clusters := definition57ExactClusterCanonicalReconstructionFamily
    M globalDeletion labelBounds labelInjective htransport clauses
  ambient := definition57ExactCanonicalAmbientRealization
    M labelBounds labelInjective
  joinedPair := definition57ExactCanonicalJoinedPairCarrierRealization M
    (definition57ExactClusterCanonicalReconstructionFamily
      M globalDeletion labelBounds labelInjective htransport clauses)

/-- The conditional canonical carrier boundary from the two remaining
incidence clauses: the edge-on-line clause and both coherence laws of the
bundle are supplied by the discharge theorems, so the named inputs are the
two label hypotheses, the bottom-end transport, and the two incidence
transports. -/
def definition57ExactCanonicalCarrierBoundary_of_incidence
    (labelBounds : ∀ line : M.molecule.data.incidence.Line,
      M.molecule.labels line ∈ Finset.Icc 1 N)
    (labelInjective : Function.Injective M.molecule.labels)
    (htransport : Definition57AllODeletionBottomEndTransport
      globalDeletion.deletion M.molecule.wellFormed
      globalDeletion.wellFormed)
    (atomOnLine_iff : ∀ (cluster : Definition57ExactCluster M.molecule)
      (atom : (definition57ExactClusterReconstructionData
        M globalDeletion cluster).incidence.CAtom)
      (line : (definition57ExactClusterReconstructionData
        M globalDeletion cluster).incidence.Line),
      (definition57ExactClusterReconstructionData
          M globalDeletion cluster).incidence.AtomOnLine atom.1 line ↔
        M.molecule.data.incidence.AtomOnLine
          ((definition57ExactClusterReconstructionCAtomEquiv
            M globalDeletion cluster) atom).1.1
          ((definition57ExactClusterReconstructionLineEquiv
            M globalDeletion cluster htransport) line).1)
    (cAtomIncident_iff : ∀ (cluster : Definition57ExactCluster M.molecule)
      (atom : (definition57ExactClusterReconstructionData
        M globalDeletion cluster).incidence.CAtom)
      (edge : (definition57ExactClusterReconstructionData
        M globalDeletion cluster).incidence.CSkeletonEdge),
      Definition57CAtomIncidentToDeletedEdge
          (definition57ExactClusterReconstructionData
            M globalDeletion cluster)
          (definition57ExactClusterReconstructionData_wellFormed
            M globalDeletion cluster) atom edge ↔
        Definition57CAtomIncidentToDeletedEdge M.molecule.data
          M.molecule.wellFormed
          ((definition57ExactClusterReconstructionCAtomEquiv
            M globalDeletion cluster) atom).1
          ((definition57ExactClusterReconstructionDeletedEdgeEquiv
            M globalDeletion cluster) edge).1) :
    Definition57ExactEquation510CarrierBoundary N ell M :=
  definition57ExactCanonicalCarrierBoundary M globalDeletion
    labelBounds labelInjective htransport
    (definition57ExactClusterReconstructionClauseHypotheses_of_incidence
      M globalDeletion htransport atomOnLine_iff cAtomIncident_iff)

/-- The conditional canonical carrier boundary from the single remaining
incidence clause: every other clause of the bundle is supplied by the
discharge theorems, so the named inputs are the two label hypotheses, the
bottom-end transport, and the atom-on-line transport. -/
def definition57ExactCanonicalCarrierBoundary_of_atomOnLine
    (labelBounds : ∀ line : M.molecule.data.incidence.Line,
      M.molecule.labels line ∈ Finset.Icc 1 N)
    (labelInjective : Function.Injective M.molecule.labels)
    (htransport : Definition57AllODeletionBottomEndTransport
      globalDeletion.deletion M.molecule.wellFormed
      globalDeletion.wellFormed)
    (atomOnLine_iff : ∀ (cluster : Definition57ExactCluster M.molecule)
      (atom : (definition57ExactClusterReconstructionData
        M globalDeletion cluster).incidence.CAtom)
      (line : (definition57ExactClusterReconstructionData
        M globalDeletion cluster).incidence.Line),
      (definition57ExactClusterReconstructionData
          M globalDeletion cluster).incidence.AtomOnLine atom.1 line ↔
        M.molecule.data.incidence.AtomOnLine
          ((definition57ExactClusterReconstructionCAtomEquiv
            M globalDeletion cluster) atom).1.1
          ((definition57ExactClusterReconstructionLineEquiv
            M globalDeletion cluster htransport) line).1) :
    Definition57ExactEquation510CarrierBoundary N ell M :=
  definition57ExactCanonicalCarrierBoundary M globalDeletion
    labelBounds labelInjective htransport
    (definition57ExactClusterReconstructionClauseHypotheses_of_atomOnLine
      M globalDeletion htransport atomOnLine_iff)

/-- The conditional canonical carrier boundary from the three residual
named inputs: every clause of the reconstruction bundle is proved, so
only the two label hypotheses and the bottom-end transport remain. -/
def definition57ExactCanonicalCarrierBoundary_of_transport
    (labelBounds : ∀ line : M.molecule.data.incidence.Line,
      M.molecule.labels line ∈ Finset.Icc 1 N)
    (labelInjective : Function.Injective M.molecule.labels)
    (htransport : Definition57AllODeletionBottomEndTransport
      globalDeletion.deletion M.molecule.wellFormed
      globalDeletion.wellFormed) :
    Definition57ExactEquation510CarrierBoundary N ell M :=
  definition57ExactCanonicalCarrierBoundary M globalDeletion
    labelBounds labelInjective htransport
    (definition57ExactClusterReconstructionClauseHypotheses_proved
      M globalDeletion htransport)

/-- Every exact cluster of the molecule is reconstructible from the three
residual named inputs alone. -/
theorem definition57ExactClusterIsReconstructible_of_transport
    (labelBounds : ∀ line : M.molecule.data.incidence.Line,
      M.molecule.labels line ∈ Finset.Icc 1 N)
    (labelInjective : Function.Injective M.molecule.labels)
    (htransport : Definition57AllODeletionBottomEndTransport
      globalDeletion.deletion M.molecule.wellFormed
      globalDeletion.wellFormed)
    (cluster : Definition57ExactCluster M.molecule) :
    Definition57ExactClusterIsReconstructible N M cluster :=
  definition57ExactClusterIsReconstructible_canonical M globalDeletion
    labelBounds labelInjective htransport
    (definition57ExactClusterReconstructionClauseHypotheses_proved
      M globalDeletion htransport) cluster

/-- The conditional canonical uniform carrier boundary family: one
canonical carrier boundary for every one-layer molecule of the layer,
from a per-molecule choice of all-O-deletion realization and per-molecule
named hypotheses. -/
def definition57ExactCanonicalUniformCarrierBoundaryFamily
    (globalDeletion : ∀ M : Definition57OneLayerMolecule ell,
      AllODeletedCMolecule M.molecule.data)
    (labelBounds : ∀ (M : Definition57OneLayerMolecule ell)
      (line : M.molecule.data.incidence.Line),
      M.molecule.labels line ∈ Finset.Icc 1 N)
    (labelInjective : ∀ M : Definition57OneLayerMolecule ell,
      Function.Injective M.molecule.labels)
    (htransport : ∀ M : Definition57OneLayerMolecule ell,
      Definition57AllODeletionBottomEndTransport
        (globalDeletion M).deletion M.molecule.wellFormed
        (globalDeletion M).wellFormed)
    (clauses : ∀ M : Definition57OneLayerMolecule ell,
      Definition57ExactClusterReconstructionClauseHypotheses
        M (globalDeletion M) (htransport M)) :
    Definition57ExactEquation510UniformCarrierBoundaryFamily N ell :=
  fun M => definition57ExactCanonicalCarrierBoundary M (globalDeletion M)
    (labelBounds M) (labelInjective M) (htransport M) (clauses M)

/-- The conditional canonical carrier boundary from the two ambient-label
hypotheses alone: the bottom-end transport and every reconstruction clause
are proved. -/
def definition57ExactCanonicalCarrierBoundary_of_labels
    (labelBounds : ∀ line : M.molecule.data.incidence.Line,
      M.molecule.labels line ∈ Finset.Icc 1 N)
    (labelInjective : Function.Injective M.molecule.labels) :
    Definition57ExactEquation510CarrierBoundary N ell M :=
  definition57ExactCanonicalCarrierBoundary_of_transport M globalDeletion
    labelBounds labelInjective
    (definition57AllODeletionBottomEndTransport_proved
      globalDeletion.deletion M.molecule.wellFormed
      globalDeletion.wellFormed)

include globalDeletion in
/-- Every exact cluster of the molecule is reconstructible from an
all-O-deletion realization and the two ambient-label hypotheses alone. -/
theorem definition57ExactClusterIsReconstructible_of_labels
    (labelBounds : ∀ line : M.molecule.data.incidence.Line,
      M.molecule.labels line ∈ Finset.Icc 1 N)
    (labelInjective : Function.Injective M.molecule.labels)
    (cluster : Definition57ExactCluster M.molecule) :
    Definition57ExactClusterIsReconstructible N M cluster :=
  definition57ExactClusterIsReconstructible_of_transport M globalDeletion
    labelBounds labelInjective
    (definition57AllODeletionBottomEndTransport_proved
      globalDeletion.deletion M.molecule.wellFormed
      globalDeletion.wellFormed) cluster

/-- The conditional canonical uniform carrier boundary family from the
three residual named inputs, per molecule: a choice of all-O-deletion
realization, the two label hypotheses, and the bottom-end transport. -/
def definition57ExactCanonicalUniformCarrierBoundaryFamily_of_transport
    (globalDeletion : ∀ M : Definition57OneLayerMolecule ell,
      AllODeletedCMolecule M.molecule.data)
    (labelBounds : ∀ (M : Definition57OneLayerMolecule ell)
      (line : M.molecule.data.incidence.Line),
      M.molecule.labels line ∈ Finset.Icc 1 N)
    (labelInjective : ∀ M : Definition57OneLayerMolecule ell,
      Function.Injective M.molecule.labels)
    (htransport : ∀ M : Definition57OneLayerMolecule ell,
      Definition57AllODeletionBottomEndTransport
        (globalDeletion M).deletion M.molecule.wellFormed
        (globalDeletion M).wellFormed) :
    Definition57ExactEquation510UniformCarrierBoundaryFamily N ell :=
  fun M => definition57ExactCanonicalCarrierBoundary_of_transport
    M (globalDeletion M) (labelBounds M) (labelInjective M) (htransport M)

/-- The conditional canonical uniform carrier boundary family from a
per-molecule choice of all-O-deletion realization and the per-molecule
ambient-label hypotheses alone. -/
def definition57ExactCanonicalUniformCarrierBoundaryFamily_of_labels
    (globalDeletion : ∀ M : Definition57OneLayerMolecule ell,
      AllODeletedCMolecule M.molecule.data)
    (labelBounds : ∀ (M : Definition57OneLayerMolecule ell)
      (line : M.molecule.data.incidence.Line),
      M.molecule.labels line ∈ Finset.Icc 1 N)
    (labelInjective : ∀ M : Definition57OneLayerMolecule ell,
      Function.Injective M.molecule.labels) :
    Definition57ExactEquation510UniformCarrierBoundaryFamily N ell :=
  fun M => definition57ExactCanonicalCarrierBoundary_of_labels
    M (globalDeletion M) (labelBounds M) (labelInjective M)

end

end Boltzmann.HardSphere
