module

public import Boltzmann.HardSphere.Section5InitialGainAttachmentEdges
public import Boltzmann.HardSphere.Section5CanonicalPaperMarginal

/-!
# The original ordered PAPER factor after initial-link attachment

The actual reconstructed clusters retain their original physical charts.
Their constructed BODY witnesses keep the same maximal pieces, and hence
the same closed-window contacts and original truncation test. The original
O clocks and ordering are transported without changing the native flow.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainAttachmentPaper
open Classical Boltzmann.Molecule MeasureTheory
open Section5FirstPieceInitialForestAttachment Section5FirstPieceInitialForestDynamics
open Section5InitialGainAttachmentBody
open scoped NNReal
noncomputable section

variable (M : Definition57OneLayerMolecule 1) {H0 : Finset ℕ}
  (forest : Equation571InitialForestSummand H0)
  (included : H0 ⊆ M.molecule.labels.labelSet)
  (noLinks : M.molecule.data.incidence.linkCount = 0)
  (deleted : AllODeletedCMolecule M.molecule.data)
  {N : ℕ} (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)

private abbrev boundary := definition57ExactCanonicalCarrierBoundary_of_labels
  M deleted bounds M.molecule.labels.injective

private def alignedPair (pair : Definition57ExactJoinedClusterEdgePair M) :
    Definition53DisjointMoleculePair N 1 where
  first := alignedCluster M forest included noLinks deleted bounds
    ((boundary M deleted bounds).joinedPair pair).first.1
  second := alignedCluster M forest included noLinks deleted bounds
    ((boundary M deleted bounds).joinedPair pair).second.1
  particleSets_disjoint := (joinedPairMolecules M (boundary M deleted bounds) pair).particleSets_disjoint

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (Lambda Gamma : ℕ) (tau : ℝ≥0) (initial : Definition51FullConfiguration d N)

private def toContext (pair : Definition57ExactJoinedClusterEdgePair M)
    (context : EdgeContext hd positive Lambda Gamma tau
      (joinedPairMolecules M (boundary M deleted bounds) pair) initial) :
    EdgeContext hd positive Lambda Gamma tau
      (alignedPair M forest included noLinks deleted bounds pair) initial where
  firstReduction := toAlignedWitness M forest included noLinks deleted bounds
    ((boundary M deleted bounds).joinedPair pair).first.1 context.firstReduction
  secondReduction := toAlignedWitness M forest included noLinks deleted bounds
    ((boundary M deleted bounds).joinedPair pair).second.1 context.secondReduction

private def fromContext (pair : Definition57ExactJoinedClusterEdgePair M)
    (context : EdgeContext hd positive Lambda Gamma tau
      (alignedPair M forest included noLinks deleted bounds pair) initial) :
    EdgeContext hd positive Lambda Gamma tau
      (joinedPairMolecules M (boundary M deleted bounds) pair) initial where
  firstReduction := fromAlignedWitness M forest included noLinks deleted bounds
    ((boundary M deleted bounds).joinedPair pair).first.1 context.firstReduction
  secondReduction := fromAlignedWitness M forest included noLinks deleted bounds
    ((boundary M deleted bounds).joinedPair pair).second.1 context.secondReduction

private theorem toContext_contact (pair : Definition57ExactJoinedClusterEdgePair M)
    (context : EdgeContext hd positive Lambda Gamma tau
      (joinedPairMolecules M (boundary M deleted bounds) pair) initial) (time : ℝ≥0) :
    EdgePrecollisionAt (toContext M forest included noLinks deleted bounds hd positive Lambda Gamma tau initial pair context)
        ((boundary M deleted bounds).joinedPair pair).firstEdge
        ((boundary M deleted bounds).joinedPair pair).secondEdge time ↔
      EdgePrecollisionAt context ((boundary M deleted bounds).joinedPair pair).firstEdge
        ((boundary M deleted bounds).joinedPair pair).secondEdge time := Iff.rfl

private theorem fromContext_contact (pair : Definition57ExactJoinedClusterEdgePair M)
    (context : EdgeContext hd positive Lambda Gamma tau
      (alignedPair M forest included noLinks deleted bounds pair) initial) (time : ℝ≥0) :
    EdgePrecollisionAt (fromContext M forest included noLinks deleted bounds hd positive Lambda Gamma tau initial pair context)
        ((boundary M deleted bounds).joinedPair pair).firstEdge
        ((boundary M deleted bounds).joinedPair pair).secondEdge time ↔
      EdgePrecollisionAt context ((boundary M deleted bounds).joinedPair pair).firstEdge
        ((boundary M deleted bounds).joinedPair pair).secondEdge time := Iff.rfl

private theorem aligned_timedEvent (pair : Definition57ExactJoinedClusterEdgePair M) (time : ℝ≥0) :
    (∃ context : EdgeContext hd positive Lambda Gamma tau
      (joinedPairMolecules M (boundary M deleted bounds) pair) initial,
      EdgeInteraction context ((boundary M deleted bounds).joinedPair pair).firstEdge
          ((boundary M deleted bounds).joinedPair pair).secondEdge ∧
        EdgePrecollisionAt context ((boundary M deleted bounds).joinedPair pair).firstEdge
          ((boundary M deleted bounds).joinedPair pair).secondEdge time) ↔
    (∃ context : EdgeContext hd positive Lambda Gamma tau
      (alignedPair M forest included noLinks deleted bounds pair) initial,
      EdgeInteraction context ((boundary M deleted bounds).joinedPair pair).firstEdge
          ((boundary M deleted bounds).joinedPair pair).secondEdge ∧
        EdgePrecollisionAt context ((boundary M deleted bounds).joinedPair pair).firstEdge
          ((boundary M deleted bounds).joinedPair pair).secondEdge time) := by
  constructor
  · rintro ⟨context, interaction, contact⟩
    exact ⟨toContext M forest included noLinks deleted bounds hd positive Lambda Gamma tau initial pair context,
      interaction, (toContext_contact M forest included noLinks deleted bounds hd positive Lambda Gamma tau
        initial pair context time).mpr contact⟩
  · rintro ⟨context, interaction, contact⟩
    exact ⟨fromContext M forest included noLinks deleted bounds hd positive Lambda Gamma tau initial pair context,
      interaction, (fromContext_contact M forest included noLinks deleted bounds hd positive Lambda Gamma tau
        initial pair context time).mpr contact⟩

private theorem pair_eq {ell : ℕ} (first second : Definition53DisjointMoleculePair N ell)
    (left : first.first = second.first) (right : first.second = second.second) : first = second := by
  cases first
  cases second
  cases left
  cases right
  rfl

private abbrev attachedBoundary := definition57ExactCanonicalCarrierBoundary_of_labels
  (attached M forest included noLinks) (attachedDeleted M forest included noLinks deleted)
  bounds (attached M forest included noLinks).molecule.labels.injective

private theorem attachedPair_eq_aligned (pair : Definition57ExactJoinedClusterEdgePair M) :
    joinedPairMolecules (attached M forest included noLinks)
        (attachedBoundary M forest included noLinks deleted bounds)
          (attachedJoinedPair M forest included noLinks pair) =
      alignedPair M forest included noLinks deleted bounds pair := by
  apply pair_eq
  · exact attachedCluster_eq_aligned M forest included noLinks deleted bounds
      ((boundary M deleted bounds).joinedPair pair).first.1
  · exact attachedCluster_eq_aligned M forest included noLinks deleted bounds
      ((boundary M deleted bounds).joinedPair pair).second.1

private theorem timedEvent_of_pair_eq
    (first second : Definition53DisjointMoleculePair N 1) (same : first = second)
    (firstLeft : first.first.data.incidence.Edge) (firstRight : first.second.data.incidence.Edge)
    (secondLeft : second.first.data.incidence.Edge) (secondRight : second.second.data.incidence.Edge)
    (left : HEq firstLeft secondLeft) (right : HEq firstRight secondRight) (time : ℝ≥0) :
    (∃ context : EdgeContext hd positive Lambda Gamma tau first initial,
      EdgeInteraction context firstLeft firstRight ∧ EdgePrecollisionAt context firstLeft firstRight time) ↔
    (∃ context : EdgeContext hd positive Lambda Gamma tau second initial,
      EdgeInteraction context secondLeft secondRight ∧ EdgePrecollisionAt context secondLeft secondRight time) := by
  cases same
  cases eq_of_heq left
  cases eq_of_heq right
  rfl

private theorem canonical_timedEvent (pair : Definition57ExactJoinedClusterEdgePair M) (time : ℝ≥0) :
    (∃ context : EdgeContext hd positive Lambda Gamma tau
      (joinedPairMolecules M (boundary M deleted bounds) pair) initial,
      EdgeInteraction context ((boundary M deleted bounds).joinedPair pair).firstEdge
          ((boundary M deleted bounds).joinedPair pair).secondEdge ∧
        EdgePrecollisionAt context ((boundary M deleted bounds).joinedPair pair).firstEdge
          ((boundary M deleted bounds).joinedPair pair).secondEdge time) ↔
    (∃ context : EdgeContext hd positive Lambda Gamma tau
      (joinedPairMolecules (attached M forest included noLinks)
        (attachedBoundary M forest included noLinks deleted bounds)
          (attachedJoinedPair M forest included noLinks pair)) initial,
      EdgeInteraction context ((attachedBoundary M forest included noLinks deleted bounds).joinedPair
            (attachedJoinedPair M forest included noLinks pair)).firstEdge
          ((attachedBoundary M forest included noLinks deleted bounds).joinedPair
            (attachedJoinedPair M forest included noLinks pair)).secondEdge ∧
        EdgePrecollisionAt context ((attachedBoundary M forest included noLinks deleted bounds).joinedPair
            (attachedJoinedPair M forest included noLinks pair)).firstEdge
          ((attachedBoundary M forest included noLinks deleted bounds).joinedPair
            (attachedJoinedPair M forest included noLinks pair)).secondEdge time) := by
  apply (aligned_timedEvent M forest included noLinks deleted bounds hd positive Lambda Gamma tau initial pair time).trans
  symm
  exact timedEvent_of_pair_eq hd positive Lambda Gamma tau initial _ _
    (attachedPair_eq_aligned M forest included noLinks deleted bounds pair) _ _ _ _
    (canonicalJoinedPair_firstEdge_heq M forest included noLinks deleted bounds pair)
    (canonicalJoinedPair_secondEdge_heq M forest included noLinks deleted bounds pair) time

private theorem orderedContact_iff
    (firstIndex : Definition57ExactPaperOAtomIndexing M)
    (secondIndex : Definition57ExactPaperOAtomIndexing (attached M forest included noLinks)) :
    paperOrderedContactEvent M (boundary M deleted bounds) hd positive Lambda Gamma tau firstIndex initial ↔
      paperOrderedContactEvent (attached M forest included noLinks)
        (attachedBoundary M forest included noLinks deleted bounds)
        hd positive Lambda Gamma tau secondIndex initial := by
  constructor
  · rintro ⟨times, ordered⟩
    have contacts (atom : Definition57LayerOAtom (attached M forest included noLinks)) :
        ∃ context : EdgeContext hd positive Lambda Gamma tau
          (joinedPairMolecules (attached M forest included noLinks)
            (attachedBoundary M forest included noLinks deleted bounds) (secondIndex.joinedPair atom)) initial,
          EdgeInteraction context
              ((attachedBoundary M forest included noLinks deleted bounds).joinedPair (secondIndex.joinedPair atom)).firstEdge
              ((attachedBoundary M forest included noLinks deleted bounds).joinedPair (secondIndex.joinedPair atom)).secondEdge ∧
            EdgePrecollisionAt context
              ((attachedBoundary M forest included noLinks deleted bounds).joinedPair (secondIndex.joinedPair atom)).firstEdge
              ((attachedBoundary M forest included noLinks deleted bounds).joinedPair (secondIndex.joinedPair atom)).secondEdge
              (times.overlapTime atom) := by
      have read := canonical_timedEvent M forest included noLinks deleted bounds hd positive Lambda Gamma tau initial
        (firstIndex.joinedPair atom) (times.overlapTime atom)
      rw [attachedJoinedPair_index M forest included noLinks firstIndex secondIndex atom] at read
      exact read.mp
        ⟨(times.interaction atom).context, (times.interaction atom).interaction, times.actualPrecollision atom⟩
    let moved : PaperOverlapTimeRealization (attached M forest included noLinks)
        (attachedBoundary M forest included noLinks deleted bounds) hd positive Lambda Gamma tau initial secondIndex := {
      interaction := fun atom => ⟨Classical.choose (contacts atom), (Classical.choose_spec (contacts atom)).1⟩
      overlapTime := times.overlapTime
      actualPrecollision := fun atom => (Classical.choose_spec (contacts atom)).2 }
    exact ⟨moved, ordered⟩
  · rintro ⟨times, ordered⟩
    have contacts (atom : Definition57LayerOAtom M) :
        ∃ context : EdgeContext hd positive Lambda Gamma tau
          (joinedPairMolecules M (boundary M deleted bounds) (firstIndex.joinedPair atom)) initial,
          EdgeInteraction context ((boundary M deleted bounds).joinedPair (firstIndex.joinedPair atom)).firstEdge
              ((boundary M deleted bounds).joinedPair (firstIndex.joinedPair atom)).secondEdge ∧
            EdgePrecollisionAt context ((boundary M deleted bounds).joinedPair (firstIndex.joinedPair atom)).firstEdge
              ((boundary M deleted bounds).joinedPair (firstIndex.joinedPair atom)).secondEdge (times.overlapTime atom) := by
      have read := canonical_timedEvent M forest included noLinks deleted bounds hd positive Lambda Gamma tau initial
        (firstIndex.joinedPair atom) (times.overlapTime atom)
      rw [attachedJoinedPair_index M forest included noLinks firstIndex secondIndex atom] at read
      exact read.mpr
        ⟨(times.interaction atom).context, (times.interaction atom).interaction, times.actualPrecollision atom⟩
    let moved : PaperOverlapTimeRealization M (boundary M deleted bounds)
        hd positive Lambda Gamma tau initial firstIndex := {
      interaction := fun atom => ⟨Classical.choose (contacts atom), (Classical.choose_spec (contacts atom)).1⟩
      overlapTime := times.overlapTime
      actualPrecollision := fun atom => (Classical.choose_spec (contacts atom)).2 }
    exact ⟨moved, ordered⟩

/-- The complete original native PAPER multiplier is unchanged by adding
the actual initial forest. This includes BODY, every genuine contact,
the original truncation rule and the complete O-time order. -/
theorem canonicalNativePaperWeight_attached
    (width : PositiveLayerWidth)
    (firstIndex : Definition57ExactPaperOAtomIndexing M)
    (secondIndex : Definition57ExactPaperOAtomIndexing (attached M forest included noLinks))
    (native : Configuration d M.molecule.data.incidence.lineCount) :
    canonicalNativePaperWeight M deleted bounds hd positive Lambda Gamma width firstIndex native =
      canonicalNativePaperWeight (attached M forest included noLinks)
        (attachedDeleted M forest included noLinks deleted) bounds hd positive Lambda Gamma width secondIndex native := by
  let point := (canonicalProductCoordinates M bounds d).symm (native, 0)
  change clusterSupportIndicator M (boundary M deleted bounds) hd positive Lambda Gamma width.1 point *
      definition57PropositionIndicator
        (paperOrderedContactEvent M (boundary M deleted bounds) hd positive Lambda Gamma width.1 firstIndex point) =
    clusterSupportIndicator (attached M forest included noLinks)
        (attachedBoundary M forest included noLinks deleted bounds) hd positive Lambda Gamma width.1 point *
      definition57PropositionIndicator
        (paperOrderedContactEvent (attached M forest included noLinks)
          (attachedBoundary M forest included noLinks deleted bounds) hd positive Lambda Gamma width.1 secondIndex point)
  rw [clusterSupportIndicator_attached M forest included noLinks deleted bounds hd positive Lambda Gamma width.1 point,
    propext (orderedContact_iff M forest included noLinks deleted bounds hd positive Lambda Gamma
      width.1 point firstIndex secondIndex)]

/-- The original raw PAPER operator, with its input still unaltered, is
identical on the actual attached first piece. No output L1 or orbit identity
is assumed; the same raw fiber follows from the proved governing equality. -/
theorem nativePaperOperator_attached
    (width : PositiveLayerWidth)
    (firstIndex : Definition57ExactPaperOAtomIndexing M)
    (secondIndex : Definition57ExactPaperOAtomIndexing (attached M forest included noLinks))
    (density : Configuration d M.molecule.data.incidence.lineCount → ℝ)
    (output : Configuration d M.molecule.data.incidence.lineCount) :
    phaseFiberSumReal
        (fun native => Definition317ActualGeometricDynamics.geometricTrajectory
          deleted Identity.equivFin hd positive width native width.1)
        (fun native => canonicalNativePaperWeight M deleted bounds hd positive Lambda Gamma width firstIndex native *
          density native) output =
      phaseFiberSumReal
        (fun native => Definition317ActualGeometricDynamics.geometricTrajectory
          (attachedDeleted M forest included noLinks deleted) Identity.equivFin hd positive width native width.1)
        (fun native => canonicalNativePaperWeight (attached M forest included noLinks)
          (attachedDeleted M forest included noLinks deleted) bounds hd positive Lambda Gamma width secondIndex native *
          density native) output := by
  let firstFlow : Configuration d M.molecule.data.incidence.lineCount →
      Configuration d M.molecule.data.incidence.lineCount := fun native =>
    Definition317ActualGeometricDynamics.geometricTrajectory deleted Identity.equivFin hd positive width native width.1
  let secondFlow : Configuration d M.molecule.data.incidence.lineCount →
      Configuration d M.molecule.data.incidence.lineCount := fun native =>
    Definition317ActualGeometricDynamics.geometricTrajectory (attachedDeleted M forest included noLinks deleted)
      Identity.equivFin hd positive width native width.1
  let firstWeight : Configuration d M.molecule.data.incidence.lineCount → ℝ := fun native =>
    canonicalNativePaperWeight M deleted bounds hd positive Lambda Gamma width firstIndex native * density native
  let secondWeight : Configuration d M.molecule.data.incidence.lineCount → ℝ := fun native =>
    canonicalNativePaperWeight (attached M forest included noLinks) (attachedDeleted M forest included noLinks deleted)
      bounds hd positive Lambda Gamma width secondIndex native * density native
  have flows : firstFlow = secondFlow := by
    funext native
    exact (congrFun (congrFun (attached_geometricTrajectory M forest included noLinks deleted
      Identity.equivFin hd positive width) native) width.1).symm
  have weights : firstWeight = secondWeight := by
    funext native
    exact congrArg (fun value : ℝ => value * density native)
      (canonicalNativePaperWeight_attached M forest included noLinks deleted bounds
        hd positive Lambda Gamma width firstIndex secondIndex native)
  exact congrArg₂ (fun flow weight => phaseFiberSumReal flow weight output) flows weights

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainAttachmentPaper
