import Boltzmann.HardSphere.InteractionIndicators
import Boltzmann.Molecule.Definition320TError

/-!
# Penrose molecules from Definition 5.7

This file formalizes paper Definition 5.7.  It has three source-facing
parts.

* Equation (5.10) is the product of the truncated indicators of all
  C-clusters, one edge-interaction indicator for every unordered pair of
  post-deletion edges joined by at least one O-atom, and the indicator
  imposing the printed order on the certified overlap times of comparable
  O-atoms on one maximal ov-segment.
* Equations (5.11)--(5.15) are stated for real linear operators, with the
  pointwise absolute values in (5.12)--(5.13), the unsigned associated
  operator on their right-hand sides, and the printed order of operator
  composition retained literally.
* The labeled representative predicates for `F_Lambda`, `T_Lambda` when
  `s = 1`, and `F_Lambda^err` use exact one-based root labels `[s]`, an exact
  carrier of connected components including atom-free particle lines, the
  strict/non-strict component cluster caps, the unique saturated error
  component, the two per-cluster bounds, and the auxiliary cluster-graph
  forest condition.

The current molecule core derives the clusters obtained after deleting all
O-atoms, but it does not construct each derived cluster as a standalone
`MoleculeData`.  The only boundary retained for (5.10) is therefore an exact
carrier reconstruction: equivalences identify the particle lines, C-atoms,
and post-deletion edges of each standalone C-molecule with the corresponding
derived cluster, while preserving labels and incidence.  The events
themselves are not boundary predicates.  They are the concrete
`Definition53TruncatedMoleculeEvent` and `Definition53EdgeInteraction`
predicates, and every time used by `1_prec` carries a
`Definition53EdgePrecollisionAt` certificate.

Likewise, the paper postpones the artificial formula for `(S o 1)_M^Pen` to
equation (5.29).  This module records exactly the properties listed in
Definition 5.7(2); it does not claim an executable construction of the
Penrose operator.  The disconnected-union relation and variable-renaming
operation needed by (5.14)--(5.15) remain explicit dependencies because the
implemented molecule core has no total disjoint-union constructor.
-/

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators NNReal

noncomputable section

/-! ## Equation (5.10) -/

/-- The real indicator of a proposition, following Definition 1.6(5). -/
noncomputable def definition57PropositionIndicator (event : Prop) : ℝ := by
  classical
  exact if event then 1 else 0

@[simp]
theorem definition57PropositionIndicator_eq_one_iff (event : Prop) :
    definition57PropositionIndicator event = 1 ↔ event := by
  classical
  simp [definition57PropositionIndicator]

@[simp]
theorem definition57PropositionIndicator_eq_zero_iff (event : Prop) :
    definition57PropositionIndicator event = 0 ↔ ¬ event := by
  classical
  simp [definition57PropositionIndicator]

/-- The paper-wide domain of Definition 5.7: a labeled molecule with exactly
one fixed positive physical layer `ell`.  O-atoms are permitted. -/
structure Definition57OneLayerMolecule (ell : ℕ) where
  molecule : LabeledMolecule
  layer_positive : 1 ≤ ell
  lowestLayer_eq : molecule.data.layers.bounds.ellLo = ell
  highestLayer_eq : molecule.data.layers.bounds.ellHi = ell

namespace Definition57OneLayerMolecule

/-- The single-layer condition as the named representative predicate below. -/
theorem isSingleLayerAt {ell : ℕ}
    (M : Definition57OneLayerMolecule ell) :
    M.molecule.data.layers.bounds.ellLo = ell ∧
      M.molecule.data.layers.bounds.ellHi = ell :=
  ⟨M.lowestLayer_eq, M.highestLayer_eq⟩

end Definition57OneLayerMolecule

/-- A labeled molecule has only the physical layer `ell`.  Positivity of
`ell` is a separate source-domain condition carried by
`Definition57OneLayerMolecule` and by the representative predicates. -/
def Definition57IsSingleLayerAt (ell : ℕ) (M : LabeledMolecule) : Prop :=
  M.data.layers.bounds.ellLo = ell ∧
    M.data.layers.bounds.ellHi = ell

/-- The layer-O-atom carrier.  On a one-layer molecule this is equivalent to
the complete raw O-atom carrier. -/
abbrev Definition57LayerOAtom {ell : ℕ}
    (M : Definition57OneLayerMolecule ell) :=
  M.molecule.data.LayerOAtom M.molecule.data.layers.bounds.top

namespace Definition57OneLayerMolecule

/-- Regard any raw O-atom as an O-atom of the unique physical layer. -/
def layerOAtom {ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (atom : M.molecule.data.incidence.OAtom) : Definition57LayerOAtom M :=
  ⟨atom, by
    apply Subtype.ext
    have hlower := AtomLayer.lower_le
      (M.molecule.data.layers.atomLayer atom.1)
    have hupper := AtomLayer.le_upper
      (M.molecule.data.layers.atomLayer atom.1)
    have hbounds : M.molecule.data.layers.bounds.ellLo =
        M.molecule.data.layers.bounds.ellHi :=
      M.lowestLayer_eq.trans M.highestLayer_eq.symm
    change (M.molecule.data.layers.atomLayer atom.1).1 =
      M.molecule.data.layers.bounds.ellHi
    omega⟩

/-- Exact equivalence between all O-atoms and the unique-layer O-atoms. -/
def oAtomEquiv {ell : ℕ} (M : Definition57OneLayerMolecule ell) :
    M.molecule.data.incidence.OAtom ≃ Definition57LayerOAtom M where
  toFun := M.layerOAtom
  invFun atom := atom.1
  left_inv _ := rfl
  right_inv atom := by
    apply Subtype.ext
    rfl

end Definition57OneLayerMolecule

/-- Two O-atoms belong to a common maximal ov-segment when that segment is
incident to both atoms.  An O-atom has two branches, so the segment witness is
retained rather than assigning one preferred segment to the atom. -/
def Definition57OAtomsShareMaximalOvSegment {ell : ℕ}
    (M : Definition57OneLayerMolecule ell)
    (first second : Definition57LayerOAtom M) : Prop :=
  ∃ segment : M.molecule.data.incidence.MaximalOvSegment,
    segment.IncidentAt first.1.1 ∧ segment.IncidentAt second.1.1

/-- The ordering clause denoted by `1_prec` in (5.10).  Its time function is
not accepted as semantics until it is accompanied by the pre-collision
certificates below. -/
def Definition57OverlapOrderEvent {ell : ℕ}
    (M : Definition57OneLayerMolecule ell)
    (overlapTime : Definition57LayerOAtom M → ℝ≥0) : Prop :=
  ∀ first second : Definition57LayerOAtom M,
    M.molecule.data.incidence.Precedes first.1.1 second.1.1 →
      Definition57OAtomsShareMaximalOvSegment M first second →
        overlapTime first < overlapTime second

/-! ### Exact reconstruction of the post-deletion C-clusters -/

/-- A maximal ov-segment belongs to a derived cluster when one of its
retained C-endpoints belongs to that cluster. -/
def Definition57DeletedEdgeBelongsToCluster {ell : ℕ}
    (M : Definition57OneLayerMolecule ell)
    (cluster : M.molecule.data.LayerCluster M.molecule.wellFormed
      M.molecule.data.layers.bounds.top)
    (edge : M.molecule.data.incidence.CSkeletonEdge) : Prop :=
  ∃ atom : M.molecule.data.LayerCAtom
      M.molecule.data.layers.bounds.top,
    M.molecule.data.layerClusterOf M.molecule.wellFormed
        M.molecule.data.layers.bounds.top atom = cluster ∧
      atom.1 ∈ M.molecule.data.incidence.cSkeletonEndpoints
        M.molecule.wellFormed.linePathWellFormed edge

/-- Particle-line carrier of one cluster obtained after deleting O-atoms. -/
abbrev Definition57ClusterLine {ell : ℕ}
    (M : Definition57OneLayerMolecule ell)
    (cluster : M.molecule.data.LayerCluster M.molecule.wellFormed
      M.molecule.data.layers.bounds.top) :=
  {line : M.molecule.data.incidence.Line //
    line ∈ M.molecule.data.layerClusterLines M.molecule.wellFormed
      M.molecule.data.layers.bounds.top cluster}

/-- Retained C-atom carrier of one post-deletion cluster. -/
abbrev Definition57ClusterCAtom {ell : ℕ}
    (M : Definition57OneLayerMolecule ell)
    (cluster : M.molecule.data.LayerCluster M.molecule.wellFormed
      M.molecule.data.layers.bounds.top) :=
  {atom : M.molecule.data.LayerCAtom M.molecule.data.layers.bounds.top //
    M.molecule.data.layerClusterOf M.molecule.wellFormed
      M.molecule.data.layers.bounds.top atom = cluster}

/-- Post-deletion edge carrier of one derived cluster. -/
abbrev Definition57ClusterDeletedEdge {ell : ℕ}
    (M : Definition57OneLayerMolecule ell)
    (cluster : M.molecule.data.LayerCluster M.molecule.wellFormed
      M.molecule.data.layers.bounds.top) :=
  {edge : M.molecule.data.incidence.CSkeletonEdge //
    Definition57DeletedEdgeBelongsToCluster M cluster edge}

/-- A maximal ov-segment lies on a specified particle line. -/
def Definition57DeletedEdgeOnLine (data : MoleculeData)
    (edge : data.incidence.CSkeletonEdge)
    (line : data.incidence.Line) : Prop :=
  ∃ representative ∈ edge.1,
    data.incidence.lineOfEdge representative = line

/-- A retained C-atom is a boundary endpoint of a post-deletion edge. -/
def Definition57CAtomIncidentToDeletedEdge (data : MoleculeData)
    (h : data.WellFormed)
    (atom : data.incidence.CAtom)
    (edge : data.incidence.CSkeletonEdge) : Prop :=
  atom ∈ data.incidence.cSkeletonEndpoints
    h.linePathWellFormed edge

/-- The sole unresolved construction behind (5.10): a standalone
Definition-5.3 C-molecule is exactly one cluster obtained by deleting all
O-atoms.  The three equivalences are exhaustive, and the remaining fields
preserve the particle labels and the incidence relations needed to identify
the standalone edges with the printed post-deletion edges. -/
structure Definition57ClusterReconstruction
    {N ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (cluster : M.molecule.data.LayerCluster M.molecule.wellFormed
      M.molecule.data.layers.bounds.top)
    (reconstructed : Definition53OneLayerCMolecule N ell) where
  lineEquiv : reconstructed.data.incidence.Line ≃
    Definition57ClusterLine M cluster
  cAtomEquiv : reconstructed.data.incidence.CAtom ≃
    Definition57ClusterCAtom M cluster
  deletedEdgeEquiv : reconstructed.data.incidence.CSkeletonEdge ≃
    Definition57ClusterDeletedEdge M cluster
  label_eq : ∀ line,
    (reconstructed.particleLabel line).1 =
      M.molecule.labels (lineEquiv line).1
  atomOnLine_iff : ∀ atom line,
    reconstructed.data.incidence.AtomOnLine atom.1 line ↔
      M.molecule.data.incidence.AtomOnLine
        (cAtomEquiv atom).1.1.1 (lineEquiv line).1
  deletedEdgeOnLine_iff : ∀ edge line,
    Definition57DeletedEdgeOnLine reconstructed.data edge line ↔
      Definition57DeletedEdgeOnLine M.molecule.data
        (deletedEdgeEquiv edge).1 (lineEquiv line).1
  cAtomIncident_iff : ∀ atom edge,
    Definition57CAtomIncidentToDeletedEdge reconstructed.data
        reconstructed.wellFormed atom edge ↔
      Definition57CAtomIncidentToDeletedEdge M.molecule.data
        M.molecule.wellFormed
        (cAtomEquiv atom).1.1 (deletedEdgeEquiv edge).1

/-! ### The duplicate-free unordered edge-pair index -/

/-- One O-atom realizes an unordered pair of post-deletion edges in two
distinct derived clusters.  The O-atom remains data here only to certify the
relation "joined by an O-atom"; it is not the index of the product. -/
structure Definition57OAtomJoinedEdgePairRealization
    {ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (atom : Definition57LayerOAtom M)
    (pair : Sym2 M.molecule.data.incidence.CSkeletonEdge) where
  firstCluster : M.molecule.data.LayerCluster M.molecule.wellFormed
    M.molecule.data.layers.bounds.top
  secondCluster : M.molecule.data.LayerCluster M.molecule.wellFormed
    M.molecule.data.layers.bounds.top
  clusters_ne : firstCluster ≠ secondCluster
  firstLine : M.molecule.data.incidence.Line
  secondLine : M.molecule.data.incidence.Line
  lines_ne : firstLine ≠ secondLine
  firstMeets : M.molecule.data.LayerOLineBranchMeetsCluster
    M.molecule.wellFormed M.molecule.data.layers.bounds.top
    atom firstLine firstCluster
  secondMeets : M.molecule.data.LayerOLineBranchMeetsCluster
    M.molecule.wellFormed M.molecule.data.layers.bounds.top
    atom secondLine secondCluster
  allBranches : ∀ line : M.molecule.data.incidence.Line,
    M.molecule.data.incidence.OLineBranch atom.1 line →
      line = firstLine ∨ line = secondLine
  firstDeletedEdge : M.molecule.data.incidence.CSkeletonEdge
  secondDeletedEdge : M.molecule.data.incidence.CSkeletonEdge
  firstBranchSegment : M.molecule.data.incidence.OLineBranchSegment
    atom.1 firstLine firstDeletedEdge
  secondBranchSegment : M.molecule.data.incidence.OLineBranchSegment
    atom.1 secondLine secondDeletedEdge
  firstDeletedEdge_mem :
    Definition57DeletedEdgeBelongsToCluster M firstCluster firstDeletedEdge
  secondDeletedEdge_mem :
    Definition57DeletedEdgeBelongsToCluster M secondCluster secondDeletedEdge
  pair_eq : pair = Sym2.mk firstDeletedEdge secondDeletedEdge

namespace Definition57OAtomJoinedEdgePairRealization

/-- The branch data certifies the exact two derived cluster endpoints. -/
theorem joinsClusters {ell : ℕ} {M : Definition57OneLayerMolecule ell}
    {atom : Definition57LayerOAtom M}
    {pair : Sym2 M.molecule.data.incidence.CSkeletonEdge}
    (realization : Definition57OAtomJoinedEdgePairRealization M atom pair) :
    M.molecule.data.LayerOAtomJoinsClusters M.molecule.wellFormed
      M.molecule.data.layers.bounds.top atom
      realization.firstCluster realization.secondCluster :=
  ⟨realization.firstLine, realization.secondLine,
    realization.lines_ne, realization.firstMeets, realization.secondMeets,
    realization.allBranches⟩

end Definition57OAtomJoinedEdgePairRealization

/-- A specified O-atom joins a specified unordered post-deletion edge pair. -/
def Definition57OAtomJoinsDeletedEdgePair
    {ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (atom : Definition57LayerOAtom M)
    (pair : Sym2 M.molecule.data.incidence.CSkeletonEdge) : Prop :=
  Nonempty (Definition57OAtomJoinedEdgePairRealization M atom pair)

/-- The exact second-product carrier in (5.10): unordered post-deletion edge
pairs joined by at least one O-atom.  Since the O-atom witness is inside the
subtype predicate, parallel O-atoms joining the same pair cannot duplicate a
factor. -/
abbrev Definition57JoinedEdgePair {ell : ℕ}
    (M : Definition57OneLayerMolecule ell) :=
  {pair : Sym2 M.molecule.data.incidence.CSkeletonEdge //
    ∃ atom : Definition57LayerOAtom M,
      Definition57OAtomJoinsDeletedEdgePair M atom pair}

noncomputable instance definition57JoinedEdgePairFintype
    {ell : ℕ} (M : Definition57OneLayerMolecule ell) :
    Fintype (Definition57JoinedEdgePair M) :=
  Fintype.ofFinite _

/-- A fixed standalone reconstruction for every post-deletion cluster. -/
structure Definition57ClusterReconstructionFamily
    (N ell : ℕ) (M : Definition57OneLayerMolecule ell) where
  molecule : (cluster : M.molecule.data.LayerCluster M.molecule.wellFormed
    M.molecule.data.layers.bounds.top) → Definition53OneLayerCMolecule N ell
  realizes : ∀ cluster,
    Definition57ClusterReconstruction M cluster (molecule cluster)

/-- A presentation of one unordered joined pair by the corresponding two
reconstructed Definition-5.3 edges.  The presentation is chosen once per
unordered pair, not once per joining atom. -/
structure Definition57JoinedEdgePairCarrierRealization
    {N ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (clusters : Definition57ClusterReconstructionFamily N ell M)
    (pair : Definition57JoinedEdgePair M) where
  joiningAtom : Definition57LayerOAtom M
  joining : Definition57OAtomJoinedEdgePairRealization
    M joiningAtom pair.1
  firstEdge : (clusters.molecule joining.firstCluster).data.incidence.Edge
  secondEdge : (clusters.molecule joining.secondCluster).data.incidence.Edge
  firstEdge_eq :
    (clusters.realizes joining.firstCluster).deletedEdgeEquiv
        ((clusters.molecule joining.firstCluster).data.incidence.maximalOvSegmentOf
          firstEdge) =
      ⟨joining.firstDeletedEdge, joining.firstDeletedEdge_mem⟩
  secondEdge_eq :
    (clusters.realizes joining.secondCluster).deletedEdgeEquiv
        ((clusters.molecule joining.secondCluster).data.incidence.maximalOvSegmentOf
          secondEdge) =
      ⟨joining.secondDeletedEdge, joining.secondDeletedEdge_mem⟩

/-- The exact unordered edge pair represented by each O-atom.  Parallel
O-atoms may map to the same pair and remain distinct only in `1_prec`. -/
structure Definition57OAtomPairCarrierRealization
    {ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (atom : Definition57LayerOAtom M) where
  pair : Definition57JoinedEdgePair M
  joining : Definition57OAtomJoinedEdgePairRealization M atom pair.1

/-- The complete carrier-only boundary for equation (5.10).  Surjectivity of
`atomPair` prevents the chosen atom presentations from omitting any joined
edge pair, while its noninjectivity permits parallel O-atoms without
duplicating the product. -/
structure Definition57Equation510CarrierBoundary
    (N ell : ℕ) (M : Definition57OneLayerMolecule ell) where
  clusters : Definition57ClusterReconstructionFamily N ell M
  joinedPair : (pair : Definition57JoinedEdgePair M) →
    Definition57JoinedEdgePairCarrierRealization M clusters pair
  atomPair : (atom : Definition57LayerOAtom M) →
    Definition57OAtomPairCarrierRealization M atom
  atomPair_surjective : ∀ pair : Definition57JoinedEdgePair M,
    ∃ atom : Definition57LayerOAtom M, (atomPair atom).pair = pair

/-- Backward-compatible name emphasizing that no event predicate remains at
the boundary: only exact carrier reconstruction is supplied. -/
abbrev Definition57Equation510SemanticBoundary :=
  Definition57Equation510CarrierBoundary

/-! ### Concrete Definition-5.3 dynamic realizations -/

/-- The fixed disjoint molecule pair reconstructed from two distinct
clusters. -/
def definition57DisjointMoleculePair
    {N ell : ℕ} (first second : Definition53OneLayerCMolecule N ell)
    (hdisjoint : Disjoint first.particleSet second.particleSet) :
    Definition53DisjointMoleculePair N ell where
  first := first
  second := second
  particleSets_disjoint := hdisjoint

/-- A Definition-5.3 interaction context whose two molecule carriers are
fixed definitionally.  This wrapper avoids treating an arbitrary phase-space
predicate as an edge-interaction event. -/
structure Definition57FixedInteractionContext
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (first second : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N) where
  particleSets_disjoint : Disjoint first.particleSet second.particleSet
  firstReduction : Definition53MoleculeReductionWitness truncated first z0
  secondReduction : Definition53MoleculeReductionWitness truncated second z0
  absoluteComposedTrajectory : RawTrajectory d
    (Fintype.card (Definition51SubsetLabel
      (definition57DisjointMoleculePair first second
        particleSets_disjoint).unionParticleSet))
  absoluteComposedAdmissible :
    AdmissibleTrajectory epsilon absoluteComposedTrajectory
  agreesWithElapsedComposition : ∀ elapsed : ℝ≥0,
    elapsed ∈ Set.Icc 0 tau →
      absoluteComposedTrajectory
          (definition53AbsoluteTime ell tau elapsed) =
        definition53ComposedUnionTrajectory truncated
          (definition57DisjointMoleculePair first second
            particleSets_disjoint) z0 elapsed

namespace Definition57FixedInteractionContext

/-- Forget the fixed-carrier wrapper and obtain Definition 5.3's context. -/
def toDefinition53InteractionContext
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {first second : Definition53OneLayerCMolecule N ell}
    {z0 : Definition51FullConfiguration d N}
    (context : Definition57FixedInteractionContext truncated first second z0) :
    Definition53InteractionContext d N ell epsilon tau Lambda Gamma rule where
  truncated := truncated
  molecules := definition57DisjointMoleculePair first second
    context.particleSets_disjoint
  initialConfiguration := z0
  firstReduction := context.firstReduction
  secondReduction := context.secondReduction
  absoluteComposedTrajectory := context.absoluteComposedTrajectory
  absoluteComposedAdmissible := context.absoluteComposedAdmissible
  agreesWithElapsedComposition := context.agreesWithElapsedComposition

end Definition57FixedInteractionContext

/-- A concrete witness for one second-product factor.  Its proposition is
literally Definition 5.3's edge interaction, with both prerequisite cluster
reductions included in the fixed interaction context. -/
structure Definition57JoinedEdgePairInteractionWitness
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57Equation510CarrierBoundary N ell M)
    (z0 : Definition51FullConfiguration d N)
    (pair : Definition57JoinedEdgePair M) where
  context : Definition57FixedInteractionContext truncated
    (boundary.clusters.molecule
      (boundary.joinedPair pair).joining.firstCluster)
    (boundary.clusters.molecule
      (boundary.joinedPair pair).joining.secondCluster) z0
  interaction : Definition53EdgeInteraction
    context.toDefinition53InteractionContext
    (boundary.joinedPair pair).firstEdge
    (boundary.joinedPair pair).secondEdge

/-- The concrete Definition-5.3 event in one second-product factor. -/
def Definition57JoinedEdgePairInteractionEvent
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57Equation510CarrierBoundary N ell M)
    (z0 : Definition51FullConfiguration d N)
    (pair : Definition57JoinedEdgePair M) : Prop :=
  Nonempty (Definition57JoinedEdgePairInteractionWitness
    truncated M boundary z0 pair)

/-- A schedule for `1_prec` in which every assigned time is an actual
pre-collisional time of the reconstructed Definition-5.3 edge pair belonging
to that O-atom.  Distinct parallel O-atoms retain separate time entries even
though their interaction factor is indexed only once. -/
structure Definition57CertifiedOverlapSchedule
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57Equation510CarrierBoundary N ell M)
    (z0 : Definition51FullConfiguration d N) where
  interaction : (atom : Definition57LayerOAtom M) →
    Definition57JoinedEdgePairInteractionWitness truncated M boundary z0
      (boundary.atomPair atom).pair
  overlapTime : Definition57LayerOAtom M → ℝ≥0
  actualPrecollision : ∀ atom : Definition57LayerOAtom M,
    Definition53EdgePrecollisionAt
      (interaction atom).context.toDefinition53InteractionContext
      (boundary.joinedPair (boundary.atomPair atom).pair).firstEdge
      (boundary.joinedPair (boundary.atomPair atom).pair).secondEdge
      (overlapTime atom)
  ordered : Definition57OverlapOrderEvent M overlapTime

namespace Definition57CertifiedOverlapSchedule

/-- Every assigned time lies in the elapsed one-layer interval `[0,tau]`. -/
theorem overlapTime_mem_interval
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {M : Definition57OneLayerMolecule ell}
    {boundary : Definition57Equation510CarrierBoundary N ell M}
    {z0 : Definition51FullConfiguration d N}
    (schedule : Definition57CertifiedOverlapSchedule
      truncated M boundary z0)
    (atom : Definition57LayerOAtom M) :
    schedule.overlapTime atom ∈ Set.Icc 0 tau :=
  (schedule.actualPrecollision atom).1

/-- An O-atom time is not merely a natural overlap: the interaction witness
forces the Definition-4.3 governing value to be true there, so the overlap is
the non-truncated Definition-5.3 interaction represented by the O-atom. -/
theorem governingValue_eq_true
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {M : Definition57OneLayerMolecule ell}
    {boundary : Definition57Equation510CarrierBoundary N ell M}
    {z0 : Definition51FullConfiguration d N}
    (schedule : Definition57CertifiedOverlapSchedule
      truncated M boundary z0)
    (atom : Definition57LayerOAtom M) :
    definition53ComposedGoverningValue
        (schedule.interaction atom).context.toDefinition53InteractionContext
        (boundary.joinedPair (boundary.atomPair atom).pair).firstEdge
        (boundary.joinedPair (boundary.atomPair atom).pair).secondEdge
        (schedule.overlapTime atom) = true := by
  cases hvalue : definition53ComposedGoverningValue
      (schedule.interaction atom).context.toDefinition53InteractionContext
      (boundary.joinedPair (boundary.atomPair atom).pair).firstEdge
      (boundary.joinedPair (boundary.atomPair atom).pair).secondEdge
      (schedule.overlapTime atom) with
  | false =>
      exact False.elim ((schedule.interaction atom).interaction
        (Or.inr ⟨schedule.overlapTime atom,
          schedule.actualPrecollision atom, hvalue⟩))
  | true => rfl

end Definition57CertifiedOverlapSchedule

/-- The concrete event represented by `1_prec`: existence of an ordered
schedule of certified actual overlap times. -/
def Definition57CertifiedOverlapOrderEvent
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57Equation510CarrierBoundary N ell M)
    (z0 : Definition51FullConfiguration d N) : Prop :=
  Nonempty (Definition57CertifiedOverlapSchedule truncated M boundary z0)

/-- The complete concrete event on the right-hand side of (5.10). -/
def Definition57TruncatedMoleculeEvent
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57Equation510CarrierBoundary N ell M)
    (z0 : Definition51FullConfiguration d N) : Prop :=
  (∀ cluster,
    Definition53TruncatedMoleculeEvent truncated
      (boundary.clusters.molecule cluster) z0) ∧
    (∀ pair,
      Definition57JoinedEdgePairInteractionEvent
        truncated M boundary z0 pair) ∧
      Definition57CertifiedOverlapOrderEvent truncated M boundary z0

/-- The concrete real-valued interaction indicator for one unordered pair. -/
noncomputable def definition57JoinedEdgePairInteractionIndicator
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57Equation510CarrierBoundary N ell M)
    (z0 : Definition51FullConfiguration d N)
    (pair : Definition57JoinedEdgePair M) : ℝ :=
  definition57PropositionIndicator
    (Definition57JoinedEdgePairInteractionEvent
      truncated M boundary z0 pair)

/-- The real factor is one exactly for Definition 5.3's concrete edge
interaction event. -/
@[simp]
theorem definition57JoinedEdgePairInteractionIndicator_eq_one_iff
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57Equation510CarrierBoundary N ell M)
    (z0 : Definition51FullConfiguration d N)
    (pair : Definition57JoinedEdgePair M) :
    definition57JoinedEdgePairInteractionIndicator
        truncated M boundary z0 pair = 1 ↔
      Definition57JoinedEdgePairInteractionEvent
        truncated M boundary z0 pair :=
  definition57PropositionIndicator_eq_one_iff _

/-- The finite product in equation (5.10), with no arbitrary event inputs. -/
noncomputable def definition57IndicatorProduct
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57Equation510CarrierBoundary N ell M)
    (z0 : Definition51FullConfiguration d N) : ℝ :=
  (∏ cluster : M.molecule.data.LayerCluster M.molecule.wellFormed
      M.molecule.data.layers.bounds.top,
    definition53TruncatedMoleculeIndicator truncated
      (boundary.clusters.molecule cluster) z0) *
    (∏ pair : Definition57JoinedEdgePair M,
      definition57JoinedEdgePairInteractionIndicator
        truncated M boundary z0 pair) *
    definition57PropositionIndicator
      (Definition57CertifiedOverlapOrderEvent truncated M boundary z0)

/-- Definition 5.7(1)'s indicator on the exact single-positive-layer domain. -/
noncomputable def definition57TruncatedMoleculeIndicatorAtSemanticBoundary
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57Equation510SemanticBoundary N ell M)
    (z0 : Definition51FullConfiguration d N) : ℝ :=
  definition57IndicatorProduct truncated M boundary z0

/-- Equation (5.10), with the second product indexed by unordered edge pairs
rather than by joining O-atom identities. -/
theorem definition57Equation510AtSemanticBoundary
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57Equation510SemanticBoundary N ell M)
    (z0 : Definition51FullConfiguration d N) :
    definition57TruncatedMoleculeIndicatorAtSemanticBoundary
        truncated M boundary z0 =
      (∏ cluster : M.molecule.data.LayerCluster M.molecule.wellFormed
          M.molecule.data.layers.bounds.top,
        definition53TruncatedMoleculeIndicator truncated
          (boundary.clusters.molecule cluster) z0) *
      (∏ pair : Definition57JoinedEdgePair M,
        definition57JoinedEdgePairInteractionIndicator
          truncated M boundary z0 pair) *
      definition57PropositionIndicator
        (Definition57CertifiedOverlapOrderEvent truncated M boundary z0) :=
  rfl

/-- The product in (5.10) equals one exactly when every concrete
Definition-5.3 cluster and joined-edge event holds and the certified overlap
schedule has the printed order. -/
@[simp]
theorem definition57TruncatedMoleculeIndicatorAtSemanticBoundary_eq_one_iff
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57Equation510SemanticBoundary N ell M)
    (z0 : Definition51FullConfiguration d N) :
    definition57TruncatedMoleculeIndicatorAtSemanticBoundary
        truncated M boundary z0 = 1 ↔
      Definition57TruncatedMoleculeEvent truncated M boundary z0 := by
  classical
  constructor
  · intro hone
    have hclusters : ∀ cluster,
        Definition53TruncatedMoleculeEvent truncated
          (boundary.clusters.molecule cluster) z0 := by
      intro cluster
      by_contra hcluster
      have hzero :
          (∏ current : M.molecule.data.LayerCluster M.molecule.wellFormed
              M.molecule.data.layers.bounds.top,
            definition53TruncatedMoleculeIndicator truncated
              (boundary.clusters.molecule current) z0) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ cluster)
        exact (definition53TruncatedMoleculeIndicator_eq_zero_iff
          truncated (boundary.clusters.molecule cluster) z0).2 hcluster
      rw [definition57TruncatedMoleculeIndicatorAtSemanticBoundary,
        definition57IndicatorProduct, hzero] at hone
      norm_num at hone
    have hpairs : ∀ pair,
        Definition57JoinedEdgePairInteractionEvent
          truncated M boundary z0 pair := by
      intro pair
      by_contra hpair
      have hzero :
          (∏ current : Definition57JoinedEdgePair M,
            definition57JoinedEdgePairInteractionIndicator
              truncated M boundary z0 current) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ pair)
        simp [definition57JoinedEdgePairInteractionIndicator,
          definition57PropositionIndicator, hpair]
      rw [definition57TruncatedMoleculeIndicatorAtSemanticBoundary,
        definition57IndicatorProduct, hzero] at hone
      norm_num at hone
    have horder : Definition57CertifiedOverlapOrderEvent
        truncated M boundary z0 := by
      by_contra hnot
      simp [definition57TruncatedMoleculeIndicatorAtSemanticBoundary,
        definition57IndicatorProduct,
        definition57PropositionIndicator, hnot] at hone
    exact ⟨hclusters, hpairs, horder⟩
  · rintro ⟨hclusters, hpairs, horder⟩
    have hclusterProduct :
        (∏ cluster : M.molecule.data.LayerCluster M.molecule.wellFormed
            M.molecule.data.layers.bounds.top,
          definition53TruncatedMoleculeIndicator truncated
            (boundary.clusters.molecule cluster) z0) = 1 := by
      apply Finset.prod_eq_one
      intro cluster _
      exact (definition53TruncatedMoleculeIndicator_eq_one_iff
        truncated (boundary.clusters.molecule cluster) z0).2
          (hclusters cluster)
    have hpairProduct :
        (∏ pair : Definition57JoinedEdgePair M,
          definition57JoinedEdgePairInteractionIndicator
            truncated M boundary z0 pair) = 1 := by
      apply Finset.prod_eq_one
      intro pair _
      simp [definition57JoinedEdgePairInteractionIndicator,
        definition57PropositionIndicator, hpairs pair]
    rw [definition57TruncatedMoleculeIndicatorAtSemanticBoundary,
      definition57IndicatorProduct, hclusterProduct, hpairProduct]
    simp [definition57PropositionIndicator, horder]

/-! ## Equations (5.11)--(5.13) -/

/-- Real-valued functions on a phase-space carrier. -/
abbrev Definition57Function (X : Type*) := X → ℝ

/-- The source's real linear operators acting on functions of phase space. -/
abbrev Definition57LinearOperator (X : Type*) :=
  Module.End ℝ (Definition57Function X)

/-- Multiplication by a function, used for every indicator operator. -/
def definition57MultiplicationOperator {X : Type*}
    (multiplier : Definition57Function X) : Definition57LinearOperator X where
  toFun f := fun z ↦ multiplier z * f z
  map_add' first second := by
    funext z
    simp [mul_add]
  map_smul' scalar f := by
    funext z
    change multiplier z * (scalar * f z) =
      scalar * (multiplier z * f z)
    ring

@[simp]
theorem definition57MultiplicationOperator_apply
    {X : Type*} (multiplier f : Definition57Function X) (z : X) :
    definition57MultiplicationOperator multiplier f z =
      multiplier z * f z :=
  rfl

/-- Equation (5.11)'s unsigned operator
`|(S o 1)_M| = S_M(tau) o 1_M`. -/
def definition57UnsignedAssociatedOperator {X : Type*}
    (transport : Definition57LinearOperator X)
    (moleculeIndicator : Definition57Function X) :
    Definition57LinearOperator X :=
  transport.comp (definition57MultiplicationOperator moleculeIndicator)

/-- Equation (5.11)'s signed operator
`(S o 1)_M = (-1)^|M|_O S_M(tau) o 1_M`. -/
def definition57SignedAssociatedOperator {X : Type*}
    (M : LabeledMolecule) (transport : Definition57LinearOperator X)
    (moleculeIndicator : Definition57Function X) :
    Definition57LinearOperator X :=
  overlapAtomSign M.data •
    definition57UnsignedAssociatedOperator transport moleculeIndicator

@[simp]
theorem definition57UnsignedAssociatedOperator_apply
    {X : Type*} (transport : Definition57LinearOperator X)
    (moleculeIndicator f : Definition57Function X) (z : X) :
    definition57UnsignedAssociatedOperator transport moleculeIndicator f z =
      transport (fun z0 ↦ moleculeIndicator z0 * f z0) z :=
  rfl

/-- Equation (5.11) pointwise, including the literal O-atom sign. -/
@[simp]
theorem definition57Equation511
    {ell : ℕ} {X : Type*} (M : Definition57OneLayerMolecule ell)
    (transport : Definition57LinearOperator X)
    (moleculeIndicator f : Definition57Function X) (z : X) :
    definition57SignedAssociatedOperator M.molecule transport
        moleculeIndicator f z =
      overlapAtomSign M.molecule.data *
        transport (fun z0 ↦ moleculeIndicator z0 * f z0) z :=
  rfl

/-- Equation (5.12), including the pointwise absolute value on the left and
the unsigned associated operator applied to `|f|` on the right. -/
def Definition57Equation512 {X : Type*}
    (penrose unsigned : Definition57LinearOperator X) : Prop :=
  ∀ (f : Definition57Function X) (z : X),
    |penrose f z| ≤ unsigned (fun z0 ↦ |f z0|) z

/-- Legacy ordered pairs of distinct edge identities.

This carrier is retained to audit the earlier overcounted interface: it
contains same-particle-line pairs and both orientations of every valid
possible overlap.  It is not the summation domain of source equation (5.13). -/
abbrev Definition57DistinctEdgePair (M : LabeledMolecule) :=
  {pair : M.data.incidence.Edge × M.data.incidence.Edge //
    pair.1 ≠ pair.2}

noncomputable instance definition57DistinctEdgePairFintype
    (M : LabeledMolecule) : Fintype (Definition57DistinctEdgePair M) :=
  Fintype.ofFinite _

/-- The exact multiplicity-free edge-pair domain in equation (5.13).

The first edge lies on the particle line with smaller physical label.  Thus
the two edges lie on different particle lines and each unordered possible
overlap occurs exactly once. -/
abbrev Definition57CanonicalJoinableEdgePair (M : LabeledMolecule) :=
  {pair : M.data.incidence.Edge × M.data.incidence.Edge //
    M.labels (M.data.incidence.lineOfEdge pair.1) <
      M.labels (M.data.incidence.lineOfEdge pair.2)}

noncomputable instance definition57CanonicalJoinableEdgePairFintype
    (M : LabeledMolecule) :
    Fintype (Definition57CanonicalJoinableEdgePair M) :=
  Fintype.ofFinite _

namespace Definition57CanonicalJoinableEdgePair

variable {M : LabeledMolecule}

/-- A canonical source pair consists of different edge identities. -/
theorem edges_ne (pair : Definition57CanonicalJoinableEdgePair M) :
    pair.1.1 ≠ pair.1.2 := by
  intro hedge
  exact (Nat.ne_of_lt pair.2)
    (congrArg (fun edge =>
      M.labels (M.data.incidence.lineOfEdge edge)) hedge)

/-- The two selected edges belong to different particle lines, as required by
Definition 3.10 O-creation. -/
theorem lines_ne (pair : Definition57CanonicalJoinableEdgePair M) :
    M.data.incidence.lineOfEdge pair.1.1 ≠
      M.data.incidence.lineOfEdge pair.1.2 := by
  intro hline
  exact (Nat.ne_of_lt pair.2) (congrArg M.labels hline)

end Definition57CanonicalJoinableEdgePair

/-- The canonical configuration relabeling induced by a certified
label-preserving O-creation.  Creation preserves particle lines, so a target
configuration is transported to the source molecule's normalized
coordinates by the creation's exact line equivalence. -/
def definition57CreationConfigurationEquiv
    {d : ℕ} {source target : LabeledMolecule}
    (creation : LabeledOCreation source target) :
    Boltzmann.Configuration d target.data.incidence.lineCount ≃
      Boltzmann.Configuration d source.data.incidence.lineCount :=
  (finiteLabelConfigurationEquiv
      (Identity.equivFin : target.data.incidence.Line ≃
        Fin target.data.incidence.lineCount)).symm.trans
    (finiteLabelConfigurationEquiv
      (creation.creation.lineEquiv.trans
        (Identity.equivFin : source.data.incidence.Line ≃
          Fin source.data.incidence.lineCount)))

/-- Carrier-exact realization of the unsigned operator
`|(S o 1)_{M_{e,e'}}|` in (5.13).

The target is related to the base molecule by one certified O-creation at the
two selected source edges.  Its unsigned associated operator is transported
back along the creation-induced configuration equivalence, so the summand
acts on the same function space as the left-hand side of (5.13). -/
structure Definition57CreatedOverlapOperatorRealization
    (d ell : ℕ) (M : Definition57OneLayerMolecule ell)
    (pair : Definition57CanonicalJoinableEdgePair M.molecule) where
  target : LabeledMolecule
  creation : LabeledOCreation M.molecule target
  selectedPair_eq :
    Sym2.mk creation.creation.firstReplacement
        creation.creation.secondReplacement =
      Sym2.mk pair.1.1 pair.1.2
  targetSingleLayer : Definition57IsSingleLayerAt ell target
  targetTransportAtTau : Definition57LinearOperator
    (Boltzmann.Configuration d target.data.incidence.lineCount)
  targetAssociatedMoleculeIndicator : Definition57Function
    (Boltzmann.Configuration d target.data.incidence.lineCount)
  unsignedOnSourceCoordinates : Definition57LinearOperator
    (Boltzmann.Configuration d M.molecule.data.incidence.lineCount)
  coordinate_bridge :
    ∀ (f : Definition57Function
        (Boltzmann.Configuration d M.molecule.data.incidence.lineCount))
      (z : Boltzmann.Configuration d M.molecule.data.incidence.lineCount),
      unsignedOnSourceCoordinates f z =
        definition57UnsignedAssociatedOperator targetTransportAtTau
          targetAssociatedMoleculeIndicator
          (fun targetZ ↦ f (definition57CreationConfigurationEquiv
            creation targetZ))
          ((definition57CreationConfigurationEquiv creation).symm z)

/-- Equation (5.13), summing the certified unsigned operator belonging to
each created molecule `M_{e,e'}` exactly once.  The canonical label orientation
represents the paper's unordered possible overlap without a factor of two and
excludes invalid same-particle-line pairs. -/
def Definition57Equation513
    (d ell : ℕ) (M : Definition57OneLayerMolecule ell)
    (penrose signed : Definition57LinearOperator
      (Boltzmann.Configuration d M.molecule.data.incidence.lineCount))
    (created : (pair : Definition57CanonicalJoinableEdgePair M.molecule) →
      Definition57CreatedOverlapOperatorRealization d ell M pair) : Prop :=
  ∀ (f : Definition57Function
      (Boltzmann.Configuration d M.molecule.data.incidence.lineCount))
    (z : Boltzmann.Configuration d M.molecule.data.incidence.lineCount),
    |penrose f z - signed f z| ≤
      ∑ pair : Definition57CanonicalJoinableEdgePair M.molecule,
        (created pair).unsignedOnSourceCoordinates
          (fun z0 ↦ |f z0|) z

/-- The literal source specification of Definition 5.7(2a) for one molecule.

The phase carrier is exactly the molecule's `|M|_p` coordinates, which is the
formal content of “depending only on `z_{p(M)}`”.  No inhabitant is asserted:
constructing `penrose` by the later artificial formula (5.29), together with
all O-creations used by (5.13), is a separate obligation.

`associatedMoleculeIndicator` is the ordinary molecule-prescribed indicator
`1_M` from equation (3.8), not the distinct truncated-dynamics indicator
`1_M^{Lambda,Gamma}` defined by (5.10). -/
structure Definition57PenroseBoundsSpecification
    (d ell : ℕ) (M : Definition57OneLayerMolecule ell) where
  transportAtTau : Definition57LinearOperator
    (Boltzmann.Configuration d M.molecule.data.incidence.lineCount)
  associatedMoleculeIndicator : Definition57Function
    (Boltzmann.Configuration d M.molecule.data.incidence.lineCount)
  penrose : Definition57LinearOperator
    (Boltzmann.Configuration d M.molecule.data.incidence.lineCount)
  created : (pair : Definition57CanonicalJoinableEdgePair M.molecule) →
    Definition57CreatedOverlapOperatorRealization d ell M pair
  equation512 : Definition57Equation512 penrose
    (definition57UnsignedAssociatedOperator transportAtTau
      associatedMoleculeIndicator)
  equation513 : Definition57Equation513 d ell M penrose
    (definition57SignedAssociatedOperator M.molecule transportAtTau
      associatedMoleculeIndicator)
    created

/-! ## Equations (5.14)--(5.15) -/

/-- Ordered composition of a list of operators.  Thus
`[S_1,S_2,...,S_k]` evaluates as `S_1 o S_2 o ... o S_k`, exactly the order
printed in (5.14). -/
def definition57ComposeOperators {X : Type*} :
    List (Definition57LinearOperator X) → Definition57LinearOperator X
  | [] => LinearMap.id
  | operator :: rest => operator.comp (definition57ComposeOperators rest)

@[simp]
theorem definition57ComposeOperators_nil {X : Type*} :
    definition57ComposeOperators
      ([] : List (Definition57LinearOperator X)) = LinearMap.id :=
  rfl

@[simp]
theorem definition57ComposeOperators_cons {X : Type*}
    (operator : Definition57LinearOperator X)
    (rest : List (Definition57LinearOperator X)) :
    definition57ComposeOperators (operator :: rest) =
      operator.comp (definition57ComposeOperators rest) :=
  rfl

/-- Ordered composition respects list concatenation without any commutativity
assumption.  This is the algebraic grouping law needed when equation (5.28)
separates the retained molecule from the ordered discarded components. -/
theorem definition57ComposeOperators_append {X : Type*}
    (first second : List (Definition57LinearOperator X)) :
    definition57ComposeOperators (first ++ second) =
      (definition57ComposeOperators first).comp
        (definition57ComposeOperators second) := by
  induction first with
  | nil =>
      ext f
      rfl
  | cons operator rest ih =>
      simp only [List.cons_append, definition57ComposeOperators_cons, ih]
      ext f
      rfl

/-- Pointwise form of ordered concatenation.  The right block acts on the
input first, followed by the left block, exactly as printed composition
requires. -/
theorem definition57ComposeOperators_append_apply {X : Type*}
    (first second : List (Definition57LinearOperator X))
    (f : Definition57Function X) :
    definition57ComposeOperators (first ++ second) f =
      definition57ComposeOperators first
        (definition57ComposeOperators second f) := by
  rw [definition57ComposeOperators_append]
  rfl

/-- The exact line-component relation used in Footnote 8.  Atom-bearing
lines are in the same component when connected through the full atom set;
an atom-free line is retained as its own singleton component by the equality
alternative. -/
def Definition57LinesInSameComponent (data : MoleculeData)
    (first second : data.incidence.Line) : Prop :=
  first = second ∨
    data.incidence.LinesConnectedVia data.incidence.atomFinset first second

/-- Footnote 8's order-preserving relabeling of non-root particles.

The complete molecule structure is transported by `dataIso`, root labels are
fixed, and a strict label comparison inside one component remains a strict
comparison after relabeling.  This is the one-way implication printed in the
footnote; no stronger global monotonicity is inserted. -/
structure Definition57OrderPreservingNonrootRelabeling
    (source target : LabeledMolecule) where
  dataIso : MoleculeDataIso source.data target.data
  rootLabel_map : ∀ line, source.data.layers.IsRootLine line →
    target.labels (dataIso.incidenceIso.lineEquiv line) = source.labels line
  order_within_component : ∀ first second,
    Definition57LinesInSameComponent source.data first second →
      source.labels second < source.labels first →
        target.labels (dataIso.incidenceIso.lineEquiv second) <
          target.labels (dataIso.incidenceIso.lineEquiv first)

namespace Definition57OrderPreservingNonrootRelabeling

/-- Forgetting the within-component order certificate gives exactly a
Definition-3.3 labeled-molecule isomorphism. -/
def toLabeledMoleculeIso {source target : LabeledMolecule}
    (relabeling : Definition57OrderPreservingNonrootRelabeling source target) :
    LabeledMoleculeIso source target where
  dataIso := relabeling.dataIso
  rootLabel_map := relabeling.rootLabel_map

end Definition57OrderPreservingNonrootRelabeling

/-- Named unresolved realization boundary for the disconnected union
`M = M^1 disjoint-union ... disjoint-union M^k` in (5.14).  A future
incidence-level disjoint-union construction must instantiate this predicate;
an arbitrary predicate is not claimed to have the printed semantics. -/
abbrev Definition57DisconnectedUnionRealizationBoundary (ell : ℕ) :=
  Definition57OneLayerMolecule ell →
    List (Definition57OneLayerMolecule ell) → Prop

/-- Equation (5.14), conditional on the explicitly named carrier-level
disconnected-union realization boundary.  All molecules remain in the same
fixed positive layer `ell`. -/
def Definition57Equation514AtRealizationBoundary
    {ell : ℕ} {X : Type*}
    (penrose : Definition57OneLayerMolecule ell →
      Definition57LinearOperator X)
    (IsDisconnectedUnion :
      Definition57DisconnectedUnionRealizationBoundary ell) : Prop :=
  ∀ (M : Definition57OneLayerMolecule ell)
    (parts : List (Definition57OneLayerMolecule ell)),
    IsDisconnectedUnion M parts →
      penrose M = definition57ComposeOperators (parts.map penrose)

/-- Named unresolved boundary for renaming phase variables according to the
order-preserving non-root relabeling in Footnote 8. -/
abbrev Definition57VariableRenameRealizationBoundary
    (ell : ℕ) (X : Type*) :=
  ∀ {source target : Definition57OneLayerMolecule ell},
    Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule →
        Definition57Function X → Definition57Function X

/-- Equation (5.15), conditional on the explicit phase-coordinate renaming
boundary.  The structural relabeling itself is carrier-exact above. -/
def Definition57Equation515AtRealizationBoundary
    {ell : ℕ} {X : Type*}
    (penrose : Definition57OneLayerMolecule ell →
      Definition57LinearOperator X)
    (renameFunction : Definition57VariableRenameRealizationBoundary ell X) :
    Prop :=
  ∀ (source target : Definition57OneLayerMolecule ell)
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (f : Definition57Function X),
      penrose target (renameFunction relabeling f) = penrose source f

/-- The two global properties (5.14)--(5.15) at their explicitly named
realization boundaries.  This structure is not a semantics-complete
disjoint-union implementation and is not the stronger executable
construction later given by (5.29). -/
structure Definition57PenroseCoherenceBoundary
    (ell : ℕ) (X : Type*) where
  penrose : Definition57OneLayerMolecule ell → Definition57LinearOperator X
  IsDisconnectedUnion : Definition57DisconnectedUnionRealizationBoundary ell
  renameFunction : Definition57VariableRenameRealizationBoundary ell X
  equation514 : Definition57Equation514AtRealizationBoundary
    penrose IsDisconnectedUnion
  equation515 : Definition57Equation515AtRealizationBoundary
    penrose renameFunction

/-! ## The labeled sets `F_Lambda`, `T_Lambda`, and `F_Lambda^err` -/

/-- The two fixed integer caps in Definition 5.7.  Their global largeness
and positivity come from Definition 1.6; Definition 5.7 itself only says to
fix them, so no extra numerical assumption is inserted into this structure. -/
structure Definition57Parameters where
  Lambda : ℕ
  Gamma : ℕ

/-- The atom-free particle lines, each of which is a genuine singleton
component omitted by an atom-component quotient. -/
abbrev Definition57EmptyLineComponent (M : LabeledMolecule) :=
  {line : M.data.incidence.Line //
    M.data.IsInducedEmptyLineAt M.data.layers.bounds.top line}

noncomputable instance definition57EmptyLineComponentFintype
    (M : LabeledMolecule) : Fintype (Definition57EmptyLineComponent M) :=
  Fintype.ofFinite _

/-- Exact connected components of a single-layer molecule: atom-bond
components together with singleton atom-free particle lines. -/
abbrev Definition57Component (M : LabeledMolecule) :=
  Sum
    (M.data.LayerComponent M.data.layers.bounds.top)
    (Definition57EmptyLineComponent M)

/-- A particle line belongs to a selected exact component. -/
def Definition57LineBelongsToComponent (M : LabeledMolecule)
    (line : M.data.incidence.Line) : Definition57Component M → Prop
  | .inl component =>
      M.data.LineMeetsLayerComponent M.data.layers.bounds.top component line
  | .inr emptyLine => line = emptyLine.1

/-- Every component in Definition 5.7(3a) contains a root particle line. -/
def Definition57ComponentContainsRoot (M : LabeledMolecule)
    (component : Definition57Component M) : Prop :=
  ∃ line : M.data.incidence.Line,
    M.data.layers.IsRootLine line ∧
      Definition57LineBelongsToComponent M line component

/-- Source notation `M(r)`: an exact assignment of each root particle line
to its unique connected component.  The current incidence core does not yet
derive this assignment and uniqueness for atom-free and atom-bearing lines
uniformly, so the notation is exposed as certified data rather than chosen
from an unproved existence statement.  Different roots are not required to
map to different components, matching Definition 5.7(3a). -/
structure Definition57RootComponentAssignment (M : LabeledMolecule) where
  componentContaining : RootLine M.data.layers → Definition57Component M
  contains : ∀ root,
    Definition57LineBelongsToComponent M root.1 (componentContaining root)
  unique : ∀ root component,
    Definition57LineBelongsToComponent M root.1 component →
      component = componentContaining root

/-- Number of C-clusters in one exact component.  An atom-free particle line
is itself one empty-end cluster, as required by the paper's cluster
convention. -/
def definition57ComponentClusterNumber (M : LabeledMolecule) :
    Definition57Component M → ℕ
  | .inl component =>
      M.data.layerComponentClusterNumber M.wellFormed
        M.data.layers.bounds.top component
  | .inr _ => 1

@[simp]
theorem definition57ComponentClusterNumber_emptyLine
    (M : LabeledMolecule) (emptyLine : Definition57EmptyLineComponent M) :
    definition57ComponentClusterNumber M (.inr emptyLine) = 1 :=
  rfl

/-- Definition 5.7(3a)'s exact one-based root-label identity `r(M) = [s]`. -/
def Definition57RootLabelsAreInitialSegment (s : ℕ)
    (M : LabeledMolecule) : Prop :=
  M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s

/-- The bounds shared by `F_Lambda` and `F_Lambda^err`: every cluster has at
most `Lambda` particle lines and recollision number at most `Gamma`. -/
def Definition57EveryClusterWithinBounds
    (parameters : Definition57Parameters) (M : LabeledMolecule) : Prop :=
  ∀ cluster :
      M.data.LayerCluster M.wellFormed M.data.layers.bounds.top,
    M.data.layerClusterParticleNumber M.wellFormed
        M.data.layers.bounds.top cluster ≤ parameters.Lambda ∧
      M.data.layerClusterRecollisionNumber M.wellFormed
        M.data.layers.bounds.top cluster ≤ (parameters.Gamma : ℤ)

/-- Clauses (3a), the common part of (3b), and (3c). -/
def Definition57CommonRepresentativeConditions
    (parameters : Definition57Parameters) (ell s : ℕ)
    (M : LabeledMolecule) : Prop :=
  1 ≤ ell ∧
    Definition57IsSingleLayerAt ell M ∧
    Definition57RootLabelsAreInitialSegment s M ∧
    (∀ component : Definition57Component M,
      Definition57ComponentContainsRoot M component) ∧
    Definition57EveryClusterWithinBounds parameters M ∧
    M.data.LayerClusterGraphIsForest M.wellFormed
      M.data.layers.bounds.top

/-- Definition 5.7(3)'s labeled representative predicate for `F_Lambda`:
every component contains strictly fewer than `Lambda` clusters. -/
def Definition57IsFRepresentative
    (parameters : Definition57Parameters) (ell s : ℕ)
    (M : LabeledMolecule) : Prop :=
  Definition57CommonRepresentativeConditions parameters ell s M ∧
    ∀ component : Definition57Component M,
      definition57ComponentClusterNumber M component < parameters.Lambda

/-- Definition 5.7(3)'s labeled representative predicate for
`F_Lambda^err`: every component contains at most `Lambda` clusters and there
is a unique component containing exactly `Lambda` clusters. -/
def Definition57IsFErrorRepresentative
    (parameters : Definition57Parameters) (ell s : ℕ)
    (M : LabeledMolecule) : Prop :=
  Definition57CommonRepresentativeConditions parameters ell s M ∧
    (∀ component : Definition57Component M,
      definition57ComponentClusterNumber M component ≤ parameters.Lambda) ∧
    ∃! component : Definition57Component M,
      definition57ComponentClusterNumber M component = parameters.Lambda

/-- The literal set of labeled molecules `F_Lambda` from Definition 5.7(3),
not a quotient by Definition-3.3 equivalence. -/
abbrev Definition57F (parameters : Definition57Parameters) (ell s : ℕ) :=
  {M : LabeledMolecule // Definition57IsFRepresentative parameters ell s M}

/-- The source-side `s = 1` specialization of `F_Lambda`.  Identification
with the independently formalized `Definition320T` is the explicit bridge
obligation below, not a definitional equality. -/
abbrev Definition57T (parameters : Definition57Parameters) (ell : ℕ) :=
  Definition57F parameters ell 1

/-- The paper's assertion that the `s = 1` case is the set
`T_{Lambda_ell}` from Definition 3.20(3), stated as an exact equivalence
obligation between representative predicates.

This is deliberately not proved here.  `IsTRepresentative` currently stores
the earlier formalization's `linkCount = 0` and additional induced-layer
interfaces, whereas Definition 5.7 does not reprint those clauses.  A proof
requires the missing one-layer/initial-link and component-reconstruction
semantics; silently adding `linkCount = 0` to Definition 5.7 would change its
literal statement. -/
def Definition57TDefinition320BridgeObligation
    (parameters : Definition57Parameters)
    (earlier : MoleculeData.Definition320TParameters) (ell : ℕ) : Prop :=
  earlier.ell = ell ∧
    earlier.clusterCap = parameters.Lambda ∧
    earlier.recollisionCap = parameters.Gamma ∧
    ∀ M : LabeledMolecule,
      Definition57IsFRepresentative parameters ell 1 M ↔
        MoleculeData.IsTRepresentative earlier M

/-- The literal set of labeled molecules `F_Lambda^err`, not equivalence
classes. -/
abbrev Definition57FError
    (parameters : Definition57Parameters) (ell s : ℕ) :=
  {M : LabeledMolecule //
    Definition57IsFErrorRepresentative parameters ell s M}

/-- The existing Definition-3.3 relation restricted to `F_Lambda`
representatives.  This helper is for later summations over equivalence
classes; it does not change Definition 5.7's labeled set into a quotient. -/
abbrev definition57FRepresentativeSetoid
    (parameters : Definition57Parameters) (ell s : ℕ) :=
  representativeSetoid (Definition57IsFRepresentative parameters ell s)

/-- The corresponding restricted relation for `F_Lambda^err`. -/
abbrev definition57FErrorRepresentativeSetoid
    (parameters : Definition57Parameters) (ell s : ℕ) :=
  representativeSetoid (Definition57IsFErrorRepresentative parameters ell s)

/-- Fully exposed membership in `F_Lambda`. -/
theorem definition57_mem_F_iff
    (parameters : Definition57Parameters) (ell s : ℕ)
    (M : LabeledMolecule) :
    Definition57IsFRepresentative parameters ell s M ↔
      Definition57CommonRepresentativeConditions parameters ell s M ∧
        ∀ component : Definition57Component M,
          definition57ComponentClusterNumber M component < parameters.Lambda :=
  Iff.rfl

/-- Fully exposed membership in `F_Lambda^err`. -/
theorem definition57_mem_FError_iff
    (parameters : Definition57Parameters) (ell s : ℕ)
    (M : LabeledMolecule) :
    Definition57IsFErrorRepresentative parameters ell s M ↔
      Definition57CommonRepresentativeConditions parameters ell s M ∧
        (∀ component : Definition57Component M,
          definition57ComponentClusterNumber M component ≤
            parameters.Lambda) ∧
        ∃! component : Definition57Component M,
          definition57ComponentClusterNumber M component =
            parameters.Lambda :=
  Iff.rfl

end

end Boltzmann.HardSphere
