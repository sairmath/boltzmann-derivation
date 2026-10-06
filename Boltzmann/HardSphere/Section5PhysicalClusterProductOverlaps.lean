module

public import Boltzmann.HardSphere.Definition53EdgePrecollisionOverlapAE
public import Boltzmann.HardSphere.Section5PhysicalClusterProductTrajectory
public import Boltzmann.HardSphere.Section5PhysicalClusterProductPieces
public import Boltzmann.HardSphere.ReductionWitnessComparison
public import Boltzmann.HardSphere.Definition53EdgePrecollisionInteriorAE
public import Boltzmann.Molecule.AssociatedReductionPieceNeighborhood

/-!
# Original paper O-atoms are actual overlaps of the global cluster product

One original physical-input AE set handles all joined pairs before the
paper indexing, interaction witnesses and O-time realization are chosen.
Their actual pair-composed overlaps embed into the SAME global cluster
product by the proved complete particle-path readers. Exact reconstructed
edge/line incidence identifies the displayed pair with each original O-atom's
literal unordered particle pair. No replacement O-times or labels occur.

This proves actual overlap occurrences, embeds the original O-atom carrier
and preserves its side-resolved incidences. The C-incidence and parent-order
clauses of the complete mixed reduction are separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {N ell : ℕ} (M : Definition57OneLayerMolecule ell)
  (boundary : Definition57ExactEquation510CarrierBoundary N ell M)

private def originalParticle (cluster : Definition57ExactCluster M.molecule)
    (edge : (boundary.clusters.molecule cluster).data.incidence.Edge) :
    Fin M.molecule.data.incidence.lineCount :=
  Identity.equivFin ((boundary.clusters.realizes cluster).lineEquiv
    ((boundary.clusters.molecule cluster).data.incidence.lineOfEdge edge)).1

private def segmentLine {incidence : RawIncidence} (segment : incidence.MaximalOvSegment) :
    incidence.Line := incidence.lineOfEdge (Classical.choose segment.nonempty)

private theorem segmentLine_of_mem {incidence : RawIncidence}
    (segment : incidence.MaximalOvSegment) (edge : incidence.Edge) (member : edge ∈ segment.1) :
    segmentLine segment = incidence.lineOfEdge edge := by
  obtain ⟨generator, segmentEq⟩ := (incidence.mem_maximalOvSegments segment.1).mp segment.2
  have selectedMember : Classical.choose segment.nonempty ∈ incidence.maximalOvSegmentEdges generator :=
    segmentEq.symm ▸ Classical.choose_spec segment.nonempty
  have edgeMember : edge ∈ incidence.maximalOvSegmentEdges generator := segmentEq.symm ▸ member
  exact (incidence.lineOfEdge_eq_of_sameMaximalOvSegment
    ((incidence.mem_maximalOvSegmentEdges generator _).mp selectedMember)).symm.trans
      (incidence.lineOfEdge_eq_of_sameMaximalOvSegment
        ((incidence.mem_maximalOvSegmentEdges generator edge).mp edgeMember))

private theorem original_pair
    (indexing : Definition57ExactPaperOAtomIndexing M) (atom : Definition57LayerOAtom M) :
    let carrier := boundary.joinedPair (indexing.joinedPair atom)
    definition57ExactOAtomParticlePair M atom =
      Sym2.mk (originalParticle M boundary carrier.first.1 carrier.firstEdge)
        (originalParticle M boundary carrier.second.1 carrier.secondEdge) := by
  let carrier := boundary.joinedPair (indexing.joinedPair atom)
  let owner := fun endpoint : Definition57ExactClusterEdge M => segmentLine endpoint.2.1
  have mappedOriginal : Sym2.map owner (definition57ExactOAtomClusterEdgePair M atom) =
      definition57ExactOAtomLinePair M atom := by
    dsimp only [definition57ExactOAtomClusterEdgePair, definition57ExactOAtomClusterEdgePair_eq_pair,
      definition57ExactOAtomLinePair, definition57ExactClusterEdgeOfBottomPort,
      definition57ExactClusterEdgeOfRawEdge, Sym2.map_mk, owner]
    congr 1
    · exact segmentLine_of_mem _ _ (M.molecule.data.incidence.mem_maximalOvSegmentOf _)
    · exact segmentLine_of_mem _ _ (M.molecule.data.incidence.mem_maximalOvSegmentOf _)
  have firstLine : owner carrier.first =
      ((boundary.clusters.realizes carrier.first.1).lineEquiv
        ((boundary.clusters.molecule carrier.first.1).data.incidence.lineOfEdge carrier.firstEdge)).1 := by
    have onLocal : Definition57DeletedEdgeOnLine (boundary.clusters.molecule carrier.first.1).data
        ((boundary.clusters.molecule carrier.first.1).data.incidence.maximalOvSegmentOf carrier.firstEdge)
        ((boundary.clusters.molecule carrier.first.1).data.incidence.lineOfEdge carrier.firstEdge) :=
      ⟨carrier.firstEdge, (boundary.clusters.molecule carrier.first.1).data.incidence.mem_maximalOvSegmentOf _, rfl⟩
    have onOriginal := ((boundary.clusters.realizes carrier.first.1).deletedEdgeOnLine_iff _ _).mp onLocal
    rw [carrier.firstEdge_eq] at onOriginal
    obtain ⟨edge, member, lineEq⟩ := onOriginal
    exact (segmentLine_of_mem carrier.first.2.1 edge member).trans lineEq
  have secondLine : owner carrier.second =
      ((boundary.clusters.realizes carrier.second.1).lineEquiv
        ((boundary.clusters.molecule carrier.second.1).data.incidence.lineOfEdge carrier.secondEdge)).1 := by
    have onLocal : Definition57DeletedEdgeOnLine (boundary.clusters.molecule carrier.second.1).data
        ((boundary.clusters.molecule carrier.second.1).data.incidence.maximalOvSegmentOf carrier.secondEdge)
        ((boundary.clusters.molecule carrier.second.1).data.incidence.lineOfEdge carrier.secondEdge) :=
      ⟨carrier.secondEdge, (boundary.clusters.molecule carrier.second.1).data.incidence.mem_maximalOvSegmentOf _, rfl⟩
    have onOriginal := ((boundary.clusters.realizes carrier.second.1).deletedEdgeOnLine_iff _ _).mp onLocal
    rw [carrier.secondEdge_eq] at onOriginal
    obtain ⟨edge, member, lineEq⟩ := onOriginal
    exact (segmentLine_of_mem carrier.second.2.1 edge member).trans lineEq
  have pairEq : definition57ExactOAtomClusterEdgePair M atom = Sym2.mk carrier.first carrier.second :=
    carrier.pair_eq
  have lines := mappedOriginal.symm.trans (congrArg (Sym2.map owner) pairEq)
  simp only [Sym2.map_mk, firstLine, secondLine] at lines
  exact congrArg (Sym2.map Identity.equivFin) lines

private theorem lift_overlap
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization d N epsilon tau Lambda Gamma rule}
    {initial : Definition51FullConfiguration d N}
    (first second : Definition57ExactCluster M.molecule) (different : first ≠ second)
    (context : Definition57FixedInteractionContext truncated
      (boundary.clusters.molecule first) (boundary.clusters.molecule second) initial)
    (firstEdge : (boundary.clusters.molecule first).data.incidence.Edge)
    (secondEdge : (boundary.clusters.molecule second).data.incidence.Edge)
    (time : ℝ≥0) (normal : Velocity d)
    (overlap : OverlapAtPair epsilon
      (definition53ComposedUnionTrajectory truncated context.toDefinition53InteractionContext.molecules initial)
      time (context.toDefinition53InteractionContext.molecules.firstEdgeParticle firstEdge)
      (context.toDefinition53InteractionContext.molecules.secondEdgeParticle secondEdge) normal) :
    OverlapAtPair epsilon (definition57PhysicalClusterProductTrajectory M boundary truncated initial)
      time (originalParticle M boundary first firstEdge) (originalParticle M boundary second secondEdge) normal := by
  have firstRead (current : ℝ≥0) :
      definition57PhysicalClusterProductTrajectory M boundary truncated initial current
        (originalParticle M boundary first firstEdge) =
      definition53ComposedUnionTrajectory truncated context.toDefinition53InteractionContext.molecules initial
        current (context.toDefinition53InteractionContext.molecules.firstEdgeParticle firstEdge) :=
    (definition57PhysicalClusterProductTrajectory_cluster M boundary truncated initial current first
      ((boundary.clusters.molecule first).data.incidence.lineOfEdge firstEdge)).trans
      (definition53ComposedUnionTrajectory_firstEdgeParticle truncated
        context.toDefinition53InteractionContext.molecules initial current firstEdge).symm
  have secondRead (current : ℝ≥0) :
      definition57PhysicalClusterProductTrajectory M boundary truncated initial current
        (originalParticle M boundary second secondEdge) =
      definition53ComposedUnionTrajectory truncated context.toDefinition53InteractionContext.molecules initial
        current (context.toDefinition53InteractionContext.molecules.secondEdgeParticle secondEdge) :=
    (definition57PhysicalClusterProductTrajectory_cluster M boundary truncated initial current second
      ((boundary.clusters.molecule second).data.incidence.lineOfEdge secondEdge)).trans
      (definition53ComposedUnionTrajectory_secondEdgeParticle truncated
        context.toDefinition53InteractionContext.molecules initial current secondEdge).symm
  have distinct : originalParticle M boundary first firstEdge ≠ originalParticle M boundary second secondEdge := by
    intro same
    have sameLine := Identity.equivFin.injective same
    exact different
      (((boundary.clusters.realizes first).lineEquiv
        ((boundary.clusters.molecule first).data.incidence.lineOfEdge firstEdge)).2.symm.trans
        ((congrArg (definition57ExactClusterOfLine M.molecule) sameLine).trans
          ((boundary.clusters.realizes second).lineEquiv
            ((boundary.clusters.molecule second).data.incidence.lineOfEdge secondEdge)).2))
  refine ⟨⟨distinct, ?_⟩, ?_, ?_⟩
  · rw [firstRead, secondRead]
    exact overlap.precollisional.2
  · change ContinuousAt _ time
    rw [show trajectoryVelocity
        (definition57PhysicalClusterProductTrajectory M boundary truncated initial)
        (originalParticle M boundary first firstEdge) = _ from
      funext fun current => congrArg Boltzmann.velocity (firstRead current)]
    exact overlap.firstContinuous
  · change ContinuousAt _ time
    rw [show trajectoryVelocity
        (definition57PhysicalClusterProductTrajectory M boundary truncated initial)
        (originalParticle M boundary second secondEdge) = _ from
      funext fun current => congrArg Boltzmann.velocity (secondRead current)]
    exact overlap.secondContinuous

/-- Every original paper O-time is a genuine overlap of the actual global
cluster product at its ORIGINAL unordered particle pair. ONE physical-input
AE set precedes all indexings, realizations and original O-atoms. -/
theorem ae_definition57PhysicalClusterProduct_original_paper_overlaps
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization d N epsilon tau Lambda Gamma rule)
    (hd : 0 < d) (hepsilon : 0 < epsilon) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (indexing : Definition57ExactPaperOAtomIndexing M)
        (times : Definition57ExactPaperOverlapTimeRealization truncated M boundary initial indexing)
        (atom : Definition57LayerOAtom M),
        OverlapAtUnorderedPair epsilon
          (definition57PhysicalClusterProductTrajectory M boundary truncated initial)
          (times.overlapTime atom) (definition57ExactOAtomParticlePair M atom) := by
  have pairs (pair : Definition57ExactJoinedClusterEdgePair M) :
      let carrier := boundary.joinedPair pair
      ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
        ∀ (context : Definition57FixedInteractionContext truncated
            (boundary.clusters.molecule carrier.first.1) (boundary.clusters.molecule carrier.second.1) initial)
          (firstEdge : (boundary.clusters.molecule carrier.first.1).data.incidence.Edge)
          (secondEdge : (boundary.clusters.molecule carrier.second.1).data.incidence.Edge) (time : ℝ≥0),
          Definition53EdgePrecollisionAt context.toDefinition53InteractionContext firstEdge secondEdge time →
          ∃ normal : Velocity d,
            OverlapAtPair epsilon
              (definition53ComposedUnionTrajectory truncated context.toDefinition53InteractionContext.molecules initial)
              time (context.toDefinition53InteractionContext.molecules.firstEdgeParticle firstEdge)
              (context.toDefinition53InteractionContext.molecules.secondEdgeParticle secondEdge) normal := by
    let carrier := boundary.joinedPair pair
    have disjoint : Disjoint (boundary.clusters.molecule carrier.first.1).particleSet
        (boundary.clusters.molecule carrier.second.1).particleSet := by
      have disjoint := (definition57PhysicalClusterSubsets M boundary).pairwise_disjoint
        (Fintype.equivFin _ carrier.first.1) (Fintype.equivFin _ carrier.second.1)
        (fun same => carrier.clusters_ne ((Fintype.equivFin _).injective same))
      simpa only [definition57PhysicalClusterSubsets, Equiv.symm_apply_apply] using disjoint
    let molecules : Definition53DisjointMoleculePair N ell :=
      ⟨boundary.clusters.molecule carrier.first.1, boundary.clusters.molecule carrier.second.1, disjoint⟩
    exact ae_definition53EdgePrecollisionAt_is_overlap truncated molecules hd hepsilon
  have simultaneous := ae_all_iff.mpr pairs
  filter_upwards [simultaneous] with initial good
  intro indexing times atom
  let carrier := boundary.joinedPair (indexing.joinedPair atom)
  obtain ⟨normal, overlap⟩ := good (indexing.joinedPair atom) (times.interaction atom).context
    carrier.firstEdge carrier.secondEdge (times.overlapTime atom) (times.actualPrecollision atom)
  exact ⟨originalParticle M boundary carrier.first.1 carrier.firstEdge,
    originalParticle M boundary carrier.second.1 carrier.secondEdge, normal,
    original_pair M boundary indexing atom,
    lift_overlap M boundary carrier.first.1 carrier.second.1 carrier.clusters_ne
      (times.interaction atom).context carrier.firstEdge carrier.secondEdge (times.overlapTime atom) normal overlap⟩

private theorem endpoint_forget_injective :
    Function.Injective (fun endpoint : Definition57ExactClusterEdge M => endpoint.2.1) := by
  rintro ⟨first, firstEdge⟩ ⟨second, secondEdge⟩ same
  change firstEdge.1 = secondEdge.1 at same
  have owners := definition57ExactDeletedEdgeBelongsToCluster_unique M firstEdge.1
    firstEdge.2 (same.symm ▸ secondEdge.2)
  subst second
  exact congrArg (Sigma.mk first) (Subtype.ext same)

private theorem paper_piece_data
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization d N epsilon tau Lambda Gamma rule}
    {initial : Definition51FullConfiguration d N}
    (witnesses : (cluster : Definition57ExactCluster M.molecule) →
      Definition53MoleculeReductionWitness truncated (boundary.clusters.molecule cluster) initial)
    {indexing : Definition57ExactPaperOAtomIndexing M}
    (times : Definition57ExactPaperOverlapTimeRealization truncated M boundary initial indexing)
    (atom : Definition57LayerOAtom M) :
    let carrier := boundary.joinedPair (indexing.joinedPair atom)
    let pieces := definition57PhysicalClusterProductSegmentPieceEquiv M boundary truncated initial witnesses
    times.overlapTime atom ∈ (pieces carrier.first.2.1).1.times ∧
      times.overlapTime atom ∈ (pieces carrier.second.2.1).1.times ∧
      definition57ExactOAtomParticlePair M atom =
        Sym2.mk (pieces carrier.first.2.1).1.particle (pieces carrier.second.2.1).1.particle := by
  let carrier := boundary.joinedPair (indexing.joinedPair atom)
  let pieces := definition57PhysicalClusterProductSegmentPieceEquiv M boundary truncated initial witnesses
  have firstSpec := definition57PhysicalClusterProductSegmentPieceEquiv_cluster M boundary
    truncated initial witnesses carrier.first.1
      ((boundary.clusters.molecule carrier.first.1).data.incidence.maximalOvSegmentOf carrier.firstEdge)
  have secondSpec := definition57PhysicalClusterProductSegmentPieceEquiv_cluster M boundary
    truncated initial witnesses carrier.second.1
      ((boundary.clusters.molecule carrier.second.1).data.incidence.maximalOvSegmentOf carrier.secondEdge)
  dsimp only at firstSpec secondSpec
  rw [carrier.firstEdge_eq] at firstSpec
  rw [carrier.secondEdge_eq] at secondSpec
  have firstSame := definition53Reduction_edgePiece_eq
    (boundary.clusters.molecule carrier.first.1).wellFormed
    (witnesses carrier.first.1).particleLines (times.interaction atom).context.firstReduction.particleLines
    carrier.firstEdge
  have secondSame := definition53Reduction_edgePiece_eq
    (boundary.clusters.molecule carrier.second.1).wellFormed
    (witnesses carrier.second.1).particleLines (times.interaction atom).context.secondReduction.particleLines
    carrier.secondEdge
  refine ⟨?_, ?_, ?_⟩
  · change times.overlapTime atom ∈ (pieces carrier.first.2.1).1.times
    rw [firstSpec.1, firstSame]
    exact (times.actualPrecollision atom).2.1
  · change times.overlapTime atom ∈ (pieces carrier.second.2.1).1.times
    rw [secondSpec.1, secondSame]
    exact (times.actualPrecollision atom).2.2.1
  · rw [firstSpec.2, secondSpec.2,
      (witnesses carrier.first.1).particleLines carrier.firstEdge,
      (witnesses carrier.second.1).particleLines carrier.secondEdge]
    simpa only [Definition53OneLayerCMolecule.edgeParticle, Equiv.symm_apply_apply,
      originalParticle] using
      original_pair M boundary indexing atom

private theorem paper_event_injective
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization d N epsilon tau Lambda Gamma rule}
    {initial : Definition51FullConfiguration d N}
    (witnesses : (cluster : Definition57ExactCluster M.molecule) →
      Definition53MoleculeReductionWitness truncated (boundary.clusters.molecule cluster) initial)
    {indexing : Definition57ExactPaperOAtomIndexing M}
    (times : Definition57ExactPaperOverlapTimeRealization truncated M boundary initial indexing) :
    Function.Injective (fun atom : Definition57LayerOAtom M =>
      (times.overlapTime atom, definition57ExactOAtomParticlePair M atom)) := by
  intro first second same
  have sameTime := congrArg Prod.fst same
  have samePair := congrArg Prod.snd same
  change times.overlapTime first = times.overlapTime second at sameTime
  change definition57ExactOAtomParticlePair M first =
    definition57ExactOAtomParticlePair M second at samePair
  let firstCarrier := boundary.joinedPair (indexing.joinedPair first)
  let secondCarrier := boundary.joinedPair (indexing.joinedPair second)
  let pieces := definition57PhysicalClusterProductSegmentPieceEquiv M boundary truncated initial witnesses
  have firstData := paper_piece_data M boundary witnesses times first
  have secondData := paper_piece_data M boundary witnesses times second
  rw [firstData.2.2, secondData.2.2] at samePair
  have secondFirst : times.overlapTime first ∈ (pieces secondCarrier.first.2.1).1.times :=
    sameTime.symm ▸ secondData.1
  have secondSecond : times.overlapTime first ∈ (pieces secondCarrier.second.2.1).1.times :=
    sameTime.symm ▸ secondData.2.1
  apply indexing.joinedPair_injective
  apply Subtype.ext
  change (indexing.joinedPair first).1 = (indexing.joinedPair second).1
  rw [firstCarrier.pair_eq, secondCarrier.pair_eq]
  rcases Sym2.eq_iff.mp samePair with direct | swapped
  · have firstEq := pieces.injective (maximalTrajectoryLinearPiece_eq_of_mem
      (pieces firstCarrier.first.2.1) (pieces secondCarrier.first.2.1)
      direct.1 firstData.1 secondFirst)
    have secondEq := pieces.injective (maximalTrajectoryLinearPiece_eq_of_mem
      (pieces firstCarrier.second.2.1) (pieces secondCarrier.second.2.1)
      direct.2 firstData.2.1 secondSecond)
    exact Sym2.eq_iff.mpr (Or.inl ⟨endpoint_forget_injective M firstEq,
      endpoint_forget_injective M secondEq⟩)
  · have firstEq := pieces.injective (maximalTrajectoryLinearPiece_eq_of_mem
      (pieces firstCarrier.first.2.1) (pieces secondCarrier.second.2.1)
      swapped.1 firstData.1 secondSecond)
    have secondEq := pieces.injective (maximalTrajectoryLinearPiece_eq_of_mem
      (pieces firstCarrier.second.2.1) (pieces secondCarrier.first.2.1)
      swapped.2 firstData.2.1 secondFirst)
    exact Sym2.eq_iff.mpr (Or.inr ⟨endpoint_forget_injective M firstEq,
      endpoint_forget_injective M secondEq⟩)

/-- The ORIGINAL complete O-atom carrier embeds into actual overlap
occurrences of the SAME product, preserving each literal paper time and
original particle pair. The same-time injectivity proof uses actual
maximal-piece uniqueness and the genuine paper indexing. -/
theorem ae_definition57PhysicalClusterProduct_overlapEmbedding
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization d N epsilon tau Lambda Gamma rule)
    (hd : 0 < d) (hepsilon : 0 < epsilon) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ _witnesses : (cluster : Definition57ExactCluster M.molecule) →
          Definition53MoleculeReductionWitness truncated (boundary.clusters.molecule cluster) initial,
        ∀ (indexing : Definition57ExactPaperOAtomIndexing M)
          (times : Definition57ExactPaperOverlapTimeRealization truncated M boundary initial indexing),
          ∃ embedding : M.molecule.data.incidence.OverlapAtom ↪
              OverlapOccurrenceOn epsilon
                (definition57PhysicalClusterProductTrajectory M boundary truncated initial)
                (associatedTransportTime M.molecule.data tau),
            ∀ atom : M.molecule.data.incidence.OverlapAtom,
              (embedding atom).1 = (times.overlapTime (M.oAtomEquiv atom),
                definition57ExactOAtomParticlePair M (M.oAtomEquiv atom)) := by
  filter_upwards [ae_definition57PhysicalClusterProduct_original_paper_overlaps
    M boundary truncated hd hepsilon] with initial good
  intro witnesses indexing times
  let eventMap : M.molecule.data.incidence.OverlapAtom →
      OverlapOccurrenceOn epsilon
        (definition57PhysicalClusterProductTrajectory M boundary truncated initial)
        (associatedTransportTime M.molecule.data tau) := fun atom =>
    ⟨(times.overlapTime (M.oAtomEquiv atom), definition57ExactOAtomParticlePair M (M.oAtomEquiv atom)),
      by simpa only [definition57ExactAssociatedTransportTime_eq] using
        (times.actualPrecollision (M.oAtomEquiv atom)).1,
      good indexing times (M.oAtomEquiv atom)⟩
  have injective : Function.Injective eventMap := by
    intro first second same
    apply M.oAtomEquiv.injective
    apply paper_event_injective M boundary witnesses times
    exact congrArg Subtype.val same
  exact ⟨⟨eventMap, injective⟩, fun _ => rfl⟩

private theorem incident_segment_eq_carrier
    (indexing : Definition57ExactPaperOAtomIndexing M) (atom : Definition57LayerOAtom M)
    (segment : M.molecule.data.incidence.MaximalOvSegment) (side : Side)
    (incidence : segment.IncidentAtOnSide atom.1.1 side) :
    let carrier := boundary.joinedPair (indexing.joinedPair atom)
    segment = carrier.first.2.1 ∨ segment = carrier.second.2.1 := by
  obtain ⟨edge, member, edgeIncidence⟩ := incidence
  have bottom : ∃ port : M.molecule.data.incidence.Port,
      port ∈ M.molecule.data.incidence.bottomPortsAt atom.1.1 ∧
      M.molecule.data.incidence.maximalOvSegmentOf
        (M.molecule.data.incidence.portEdge port) = segment := by
    cases side with
    | bottom =>
        obtain ⟨port, portMember, portEdge⟩ := edgeIncidence
        exact ⟨port, portMember, portEdge ▸
          (M.molecule.data.incidence.eq_maximalOvSegmentOf_of_mem segment member).symm⟩
    | top =>
        obtain ⟨lower, serial⟩ :=
          M.molecule.wellFormed.linePathWellFormed.exists_serialAt_of_top_incidence edgeIncidence
        obtain ⟨port, portMember, portEdge⟩ := serial.1
        have same := M.molecule.data.incidence.sameMaximalOvSegment_of_oSerialNext
          ⟨atom.1.1, atom.1.2, serial⟩
        have segments : M.molecule.data.incidence.maximalOvSegmentOf lower =
            M.molecule.data.incidence.maximalOvSegmentOf edge := by
          apply Subtype.ext
          exact (M.molecule.data.incidence.maximalOvSegmentEdges_eq_iff lower edge).mpr same
        refine ⟨port, portMember, ?_⟩
        rw [portEdge, segments]
        exact (M.molecule.data.incidence.eq_maximalOvSegmentOf_of_mem segment member).symm
  obtain ⟨port, portMember, segmentEq⟩ := bottom
  let ports := M.molecule.data.incidence.bottomPortPair
    M.molecule.wellFormed.atomsHaveTwoBottomPorts atom.1.1
  have memberPair : segment ∈ Sym2.map
      (fun endpoint : Definition57ExactClusterEdge M => endpoint.2.1)
      (definition57ExactOAtomClusterEdgePair M atom) := by
    rw [definition57ExactOAtomClusterEdgePair_eq_pair M atom ports, Sym2.map_mk, Sym2.mem_iff]
    rcases ports.eq_first_or_eq_second portMember with first | second
    · exact Or.inl (segmentEq.symm.trans (congrArg
        (fun selected => M.molecule.data.incidence.maximalOvSegmentOf
          (M.molecule.data.incidence.portEdge selected)) first))
    · exact Or.inr (segmentEq.symm.trans (congrArg
        (fun selected => M.molecule.data.incidence.maximalOvSegmentOf
          (M.molecule.data.incidence.portEdge selected)) second))
  let carrier := boundary.joinedPair (indexing.joinedPair atom)
  have pairEq : definition57ExactOAtomClusterEdgePair M atom = Sym2.mk carrier.first carrier.second :=
    carrier.pair_eq
  rw [pairEq, Sym2.map_mk, Sym2.mem_iff] at memberPair
  exact memberPair

/-- At one physical-input AE set, both actual pieces selected by EVERY
literal paper O-time contain neighborhoods of that SAME time. This follows
from endpoint and C-clock avoidance and actual reduction recovery. -/
theorem ae_definition57PhysicalClusterProduct_paper_piece_neighborhoods
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization d N epsilon tau Lambda Gamma rule)
    (hd : 0 < d) (hepsilon : 0 < epsilon) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ witnesses : (cluster : Definition57ExactCluster M.molecule) →
          Definition53MoleculeReductionWitness truncated (boundary.clusters.molecule cluster) initial,
        ∀ (indexing : Definition57ExactPaperOAtomIndexing M)
          (times : Definition57ExactPaperOverlapTimeRealization truncated M boundary initial indexing)
          (atom : Definition57LayerOAtom M),
          let carrier := boundary.joinedPair (indexing.joinedPair atom)
          let pieces := definition57PhysicalClusterProductSegmentPieceEquiv M boundary truncated initial witnesses
          (pieces carrier.first.2.1).1.times ∈ nhds (times.overlapTime atom) ∧
            (pieces carrier.second.2.1).1.times ∈ nhds (times.overlapTime atom) := by
  have pairs (pair : Definition57ExactJoinedClusterEdgePair M) :
      let carrier := boundary.joinedPair pair
      ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
        ∀ (context : Definition57FixedInteractionContext truncated
            (boundary.clusters.molecule carrier.first.1) (boundary.clusters.molecule carrier.second.1) initial)
          (firstEdge : (boundary.clusters.molecule carrier.first.1).data.incidence.Edge)
          (secondEdge : (boundary.clusters.molecule carrier.second.1).data.incidence.Edge) (time : ℝ≥0),
          Definition53EdgePrecollisionAt context.toDefinition53InteractionContext firstEdge secondEdge time →
          (context.toDefinition53InteractionContext.firstEdgePiece firstEdge).times ∈ nhds time ∧
            (context.toDefinition53InteractionContext.secondEdgePiece secondEdge).times ∈ nhds time := by
    let carrier := boundary.joinedPair pair
    have disjoint : Disjoint (boundary.clusters.molecule carrier.first.1).particleSet
        (boundary.clusters.molecule carrier.second.1).particleSet := by
      have disjoint := (definition57PhysicalClusterSubsets M boundary).pairwise_disjoint
        (Fintype.equivFin _ carrier.first.1) (Fintype.equivFin _ carrier.second.1)
        (fun same => carrier.clusters_ne ((Fintype.equivFin _).injective same))
      simpa only [definition57PhysicalClusterSubsets, Equiv.symm_apply_apply] using disjoint
    let molecules : Definition53DisjointMoleculePair N ell :=
      ⟨boundary.clusters.molecule carrier.first.1, boundary.clusters.molecule carrier.second.1, disjoint⟩
    filter_upwards [ae_definition53EdgePrecollisionAt_mem_Ioo truncated molecules hd hepsilon,
      ae_definition53EdgePrecollisionAt_ne_cluster_atom_times truncated molecules hd hepsilon]
      with initial inWindow avoids
    intro context firstEdge secondEdge time precollision
    have interior := inWindow context firstEdge secondEdge time precollision
    have noAtoms := avoids context firstEdge secondEdge time precollision
    constructor
    · apply context.firstReduction.reduction.segmentPiece_times_mem_nhds_of_isCMolecule
        molecules.first.isCMolecule firstEdge time _ noAtoms.1 precollision.2.1
      simpa only [Definition53OneLayerCMolecule.associatedTransportTime_eq] using interior
    · apply context.secondReduction.reduction.segmentPiece_times_mem_nhds_of_isCMolecule
        molecules.second.isCMolecule secondEdge time _ noAtoms.2 precollision.2.2.1
      simpa only [Definition53OneLayerCMolecule.associatedTransportTime_eq] using interior
  have simultaneous := ae_all_iff.mpr pairs
  filter_upwards [simultaneous] with initial good
  intro witnesses indexing times atom
  let carrier := boundary.joinedPair (indexing.joinedPair atom)
  have neighborhood := good (indexing.joinedPair atom) (times.interaction atom).context
    carrier.firstEdge carrier.secondEdge (times.overlapTime atom) (times.actualPrecollision atom)
  have firstSpec := definition57PhysicalClusterProductSegmentPieceEquiv_cluster M boundary
    truncated initial witnesses carrier.first.1
      ((boundary.clusters.molecule carrier.first.1).data.incidence.maximalOvSegmentOf carrier.firstEdge)
  have secondSpec := definition57PhysicalClusterProductSegmentPieceEquiv_cluster M boundary
    truncated initial witnesses carrier.second.1
      ((boundary.clusters.molecule carrier.second.1).data.incidence.maximalOvSegmentOf carrier.secondEdge)
  dsimp only at firstSpec secondSpec
  rw [carrier.firstEdge_eq] at firstSpec
  rw [carrier.secondEdge_eq] at secondSpec
  have firstSame := definition53Reduction_edgePiece_eq
    (boundary.clusters.molecule carrier.first.1).wellFormed
    (witnesses carrier.first.1).particleLines (times.interaction atom).context.firstReduction.particleLines
    carrier.firstEdge
  have secondSame := definition53Reduction_edgePiece_eq
    (boundary.clusters.molecule carrier.second.1).wellFormed
    (witnesses carrier.second.1).particleLines (times.interaction atom).context.secondReduction.particleLines
    carrier.secondEdge
  dsimp only
  rw [firstSpec.1, secondSpec.1, firstSame, secondSame]
  exact neighborhood

/-- The original O-event embedding also preserves EVERY original
side-resolved O incidence. The carrier, particle pair, original time and
both global piece germs are constructed on one physical-input AE set. -/
theorem ae_definition57PhysicalClusterProduct_overlapEmbedding_incidence
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization d N epsilon tau Lambda Gamma rule)
    (hd : 0 < d) (hepsilon : 0 < epsilon) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ witnesses : (cluster : Definition57ExactCluster M.molecule) →
          Definition53MoleculeReductionWitness truncated (boundary.clusters.molecule cluster) initial,
        ∀ (indexing : Definition57ExactPaperOAtomIndexing M)
          (times : Definition57ExactPaperOverlapTimeRealization truncated M boundary initial indexing),
          ∃ embedding : M.molecule.data.incidence.OverlapAtom ↪
              OverlapOccurrenceOn epsilon
                (definition57PhysicalClusterProductTrajectory M boundary truncated initial)
                (associatedTransportTime M.molecule.data tau),
            (∀ atom : M.molecule.data.incidence.OverlapAtom,
              (embedding atom).1 = (times.overlapTime (M.oAtomEquiv atom),
                definition57ExactOAtomParticlePair M (M.oAtomEquiv atom))) ∧
            ∀ (atom : M.molecule.data.incidence.OverlapAtom)
              (segment : M.molecule.data.incidence.MaximalOvSegment) (side : Side),
              segment.IncidentAtOnSide atom.1 side →
              ((definition57PhysicalClusterProductSegmentPieceEquiv M boundary truncated initial witnesses)
                segment).1.TouchesOverlapOnSide side (embedding atom) := by
  filter_upwards [ae_definition57PhysicalClusterProduct_overlapEmbedding M boundary truncated hd hepsilon,
    ae_definition57PhysicalClusterProduct_paper_piece_neighborhoods M boundary truncated hd hepsilon]
    with initial embeddings neighborhoods
  intro witnesses indexing times
  obtain ⟨embedding, read⟩ := embeddings witnesses indexing times
  refine ⟨embedding, read, ?_⟩
  intro atom segment side incidence
  let pieces := definition57PhysicalClusterProductSegmentPieceEquiv M boundary truncated initial witnesses
  let carrier := boundary.joinedPair (indexing.joinedPair (M.oAtomEquiv atom))
  have nearby := neighborhoods witnesses indexing times (M.oAtomEquiv atom)
  have data := paper_piece_data M boundary witnesses times (M.oAtomEquiv atom)
  have either := incident_segment_eq_carrier M boundary indexing (M.oAtomEquiv atom) segment side incidence
  have neighborhood : (pieces segment).1.times ∈ nhds (times.overlapTime (M.oAtomEquiv atom)) := by
    rcases either with first | second
    · simpa only [first] using nearby.1
    · simpa only [second] using nearby.2
  have particle : (pieces segment).1.particle ∈ definition57ExactOAtomParticlePair M (M.oAtomEquiv atom) := by
    rw [data.2.2, Sym2.mem_iff]
    rcases either with first | second
    · exact Or.inl (congrArg (fun current => (pieces current).1.particle) first)
    · exact Or.inr (congrArg (fun current => (pieces current).1.particle) second)
  have approaches := (pieces segment).1.approaches_of_times_mem_nhds
    (times.overlapTime (M.oAtomEquiv atom)) neighborhood
  have clockEq : (embedding atom).time = times.overlapTime (M.oAtomEquiv atom) :=
    congrArg Prod.fst (read atom)
  have pairEq : (embedding atom).pair = definition57ExactOAtomParticlePair M (M.oAtomEquiv atom) :=
    congrArg Prod.snd (read atom)
  refine ⟨?_, ?_⟩
  · rw [clockEq]
    cases side with
    | bottom => exact approaches.1
    | top => exact approaches.2
  · rw [pairEq]
    exact particle

end

end Boltzmann.HardSphere
