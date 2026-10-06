module

public import Boltzmann.HardSphere.Section5TopologicalPaperWeight
public import Boltzmann.HardSphere.Section5TopologicalInteractionTimeRigidity
public import Boltzmann.HardSphere.Section5TopologicalComponentHistory
public import Boltzmann.HardSphere.Section5MarkedActualNativeLocal
public import Boltzmann.Molecule.IndependentRegularStateAtomContactNullity
public import Boltzmann.Molecule.IndependentRegularStateFixedTimeContact
public import Boltzmann.Molecule.AssociatedReductionPieceNeighborhood
public import Boltzmann.Molecule.TrajectoryPieceCollisionSideBounds
public import Boltzmann.Molecule.Definition73ActualReductionFinalCoordinates

/-!
# The original mixed reduction on actual signed BODY support

This is the source producer for the masked regular-joint readback in I3 and
its equation-(5.85) residual.  The actual first factor supplies topological
cluster witnesses.  The actual ordered-contact factor supplies the original
O times, particle pairs and order.  Their finite assembly constructs a
reduction of the SAME actual cluster product to the ORIGINAL mixed molecule.
The sign and AL-prime remain in the actual weight; neither is replaced by a
support assumption or by one.  No raw-source-to-BODY converse, ungated
Footnote-7 condition or fixed-fiber almost-everywhere restriction is used.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

section PairContact
variable {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
  (hd : 2 ≤ d) (positive : 0 < epsilon)
  (molecules : Definition53DisjointMoleculePair N ell)

private theorem firstEdgeComposedPhase_read
    {initial : Definition51FullConfiguration d N}
    (context : EdgeContext hd positive Lambda Gamma tau molecules initial)
    (edge : molecules.first.data.incidence.Edge)
    {time : ℝ≥0} (member : time ∈ (context.firstEdgePiece edge).times) :
    composedUnionTrajectory hd positive Lambda Gamma molecules initial time
        (molecules.firstEdgeParticle edge) =
      Kinetic.freeTransport (time : ℝ) (context.firstEdgePiece edge).virtualPhase := by
  rw [composedUnionTrajectory_firstEdgeParticle]
  have read := (context.firstEdgePiece edge).eq_freeTransport_virtualPhase member
  have particle := context.firstReduction.particleLines edge
  change (context.firstEdgePiece edge).particle = _ at particle
  rw [particle] at read
  exact read

private theorem secondEdgeComposedPhase_read
    {initial : Definition51FullConfiguration d N}
    (context : EdgeContext hd positive Lambda Gamma tau molecules initial)
    (edge : molecules.second.data.incidence.Edge)
    {time : ℝ≥0} (member : time ∈ (context.secondEdgePiece edge).times) :
    composedUnionTrajectory hd positive Lambda Gamma molecules initial time
        (molecules.secondEdgeParticle edge) =
      Kinetic.freeTransport (time : ℝ) (context.secondEdgePiece edge).virtualPhase := by
  rw [composedUnionTrajectory_secondEdgeParticle]
  have read := (context.secondEdgePiece edge).eq_freeTransport_virtualPhase member
  have particle := context.secondReduction.particleLines edge
  change (context.secondEdgePiece edge).particle = _ at particle
  rw [particle] at read
  exact read

private theorem actualContact_virtualPhases
    {initial : Definition51FullConfiguration d N}
    (context : EdgeContext hd positive Lambda Gamma tau molecules initial)
    (firstEdge : molecules.first.data.incidence.Edge)
    (secondEdge : molecules.second.data.incidence.Edge)
    {time : ℝ≥0} (contact : EdgePrecollisionAt context firstEdge secondEdge time) :
    Precollisional epsilon
      (Kinetic.freeTransport (time : ℝ) (context.firstEdgePiece firstEdge).virtualPhase)
      (Kinetic.freeTransport (time : ℝ) (context.secondEdgePiece secondEdge).virtualPhase) := by
  obtain ⟨_, firstMember, secondMember, pairContact⟩ := contact
  rw [Definition53DisjointMoleculePair.edgeParticlePair,
    particlePairPrecollisionalAt_distinctParticlePair_iff] at pairContact
  obtain ⟨normal, _, precollision⟩ := pairContact
  refine ⟨normal, ?_⟩
  rw [← firstEdgeComposedPhase_read hd positive molecules context firstEdge firstMember,
    ← secondEdgeComposedPhase_read hd positive molecules context secondEdge secondMember]
  exact precollision

private theorem physical_no_contact_at_atom :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (firstWitness : ActualMoleculeWitness hd positive Lambda Gamma tau molecules.first initial)
        (secondWitness : ActualMoleculeWitness hd positive Lambda Gamma tau molecules.second initial)
        (atom : molecules.first.data.incidence.Atom)
        (firstEdge : molecules.first.data.incidence.Edge)
        (secondEdge : molecules.second.data.incidence.Edge),
        dist (Kinetic.freeTransport (firstWitness.reduction.events.eventTime atom : ℝ)
            (secondWitness.reduction.localClockEdgePhase secondEdge)).1
          (Kinetic.freeTransport (firstWitness.reduction.events.eventTime atom : ℝ)
            (firstWitness.reduction.localClockEdgePhase firstEdge)).1 ≠ epsilon := by
  let firstSchedule := molecules.first.wellFormed.parentAcyclic.definition73AtomLinearization
  let secondSchedule := molecules.second.wellFormed.parentAcyclic.definition73AtomLinearization
  let firstPresentations := molecules.first.wellFormed.definition73AtomBranchPresentationFamily
  let secondPresentations := molecules.second.wellFormed.definition73AtomBranchPresentationFamily
  let firstOrigin : ℝ := ((molecules.first.data.layers.bounds.ellLo : ℝ) - 1) * (tau : ℝ)
  let secondOrigin : ℝ := ((molecules.second.data.layers.bounds.ellLo : ℝ) - 1) * (tau : ℝ)
  have each (atom : molecules.first.data.incidence.Atom)
      (firstEdge : molecules.first.data.incidence.Edge)
      (secondEdge : molecules.second.data.incidence.Edge) :=
    ae_definition73IndependentRegularStates_no_edge_contact_at_atom
      firstSchedule secondSchedule molecules.first.wellFormed.linePathWellFormed
      molecules.second.wellFormed.linePathWellFormed firstPresentations secondPresentations
      (by omega : 0 < d) positive atom firstEdge secondEdge
  have simultaneous := ae_all_iff.mpr fun atom => ae_all_iff.mpr fun firstEdge =>
    ae_all_iff.mpr (each atom firstEdge)
  have physical := ae_definition53DisjointPhysicalInitialBottom_of_ae
    molecules firstOrigin secondOrigin simultaneous
  filter_upwards [physical] with initial good
  intro firstWitness secondWitness atom firstEdge secondEdge
  have firstBoundary := actualWitness_bottomPhases_eq hd positive firstWitness
  have secondBoundary := actualWitness_bottomPhases_eq hd positive secondWitness
  have avoided := good atom firstEdge secondEdge
    (firstWitness.reduction.absoluteClockEdgePhase, firstWitness.reduction.absoluteClockAtomTimes)
    (secondWitness.reduction.absoluteClockEdgePhase, secondWitness.reduction.absoluteClockAtomTimes)
    firstBoundary secondBoundary
    (firstWitness.reduction.absoluteClock_regularContact_of_isCMolecule
      firstPresentations molecules.first.isCMolecule)
    (secondWitness.reduction.absoluteClock_regularContact_of_isCMolecule
      secondPresentations molecules.second.isCMolecule)
  have sameOrigin : firstWitness.reduction.realClockOrigin = secondWitness.reduction.realClockOrigin := by
    simp only [AssociatedTopologicalReduction.realClockOrigin,
      molecules.first.lowestLayer_eq, molecules.second.lowestLayer_eq]
  change dist (Kinetic.freeTransport
      ((firstWitness.reduction.events.eventTime atom : ℝ) + firstWitness.reduction.realClockOrigin)
      (secondWitness.reduction.absoluteClockEdgePhase secondEdge)).1
    (Kinetic.freeTransport
      ((firstWitness.reduction.events.eventTime atom : ℝ) + firstWitness.reduction.realClockOrigin)
      (firstWitness.reduction.absoluteClockEdgePhase firstEdge)).1 ≠ epsilon at avoided
  rw [firstWitness.reduction.freeTransport_absoluteClockEdgePhase, sameOrigin,
    secondWitness.reduction.freeTransport_absoluteClockEdgePhase] at avoided
  exact avoided

/-- At one original physical-input AE set, EVERY actual interaction
context and edge pre-collision avoids all atom times of BOTH clusters. -/
private theorem ae_actualEdgeContact_ne_cluster_atom_times :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (context : EdgeContext hd positive Lambda Gamma tau molecules initial)
        (firstEdge : molecules.first.data.incidence.Edge)
        (secondEdge : molecules.second.data.incidence.Edge) (time : ℝ≥0),
        EdgePrecollisionAt context firstEdge secondEdge time →
        (∀ atom : molecules.first.data.incidence.Atom,
          time ≠ context.firstReduction.reduction.events.eventTime atom) ∧
        (∀ atom : molecules.second.data.incidence.Atom,
          time ≠ context.secondReduction.reduction.events.eventTime atom) := by
  let swapped : Definition53DisjointMoleculePair N ell :=
    ⟨molecules.second, molecules.first, molecules.particleSets_disjoint.symm⟩
  filter_upwards [physical_no_contact_at_atom hd positive molecules,
    physical_no_contact_at_atom hd positive swapped] with initial firstGood secondGood
  intro context firstEdge secondEdge time precollision
  obtain ⟨normal, contact⟩ := actualContact_virtualPhases hd positive molecules context firstEdge secondEdge precollision
  have distance := contactAtNormal_dist positive.le contact.1
  constructor
  · intro atom same
    apply firstGood context.firstReduction context.secondReduction atom firstEdge secondEdge
    rw [← same]
    exact (dist_comm _ _).trans distance
  · intro atom same
    apply secondGood context.secondReduction context.firstReduction atom secondEdge firstEdge
    rw [← same]
    exact distance

private theorem velocityContinuous_of_no_atom_time
    {initial : Definition51FullConfiguration d N} {molecule : Definition53OneLayerCMolecule N ell}
    (witness : ActualMoleculeWitness hd positive Lambda Gamma tau molecule initial)
    (time : ℝ≥0) (inWindow : time ∈ Set.Icc 0 tau)
    (noAtom : ∀ atom : molecule.data.incidence.Atom,
      time ≠ witness.reduction.events.eventTime atom)
    (particle : Fin molecule.data.incidence.lineCount) :
    VelocityContinuousAt (moleculePartialTrajectory hd positive Lambda Gamma molecule initial) particle time := by
  by_contra discontinuous
  have window : time ∈ Set.Icc 0 (associatedTransportTime molecule.data tau) := by
    simpa only [molecule.associatedTransportTime_eq] using inWindow
  let event : CollisionOccurrenceOn epsilon
      (moleculePartialTrajectory hd positive Lambda Gamma molecule initial)
      (associatedTransportTime molecule.data tau) :=
    ⟨time, window, witness.reduction.trajectoryAdmissible.collisionLaw window ⟨particle, discontinuous⟩⟩
  obtain ⟨atom, atomEq⟩ := witness.reduction.events.collisionEquiv.surjective event
  have clockEq := congrArg CollisionOccurrenceOn.time atomEq
  exact noAtom atom.1 ((witness.reduction.events.collision_time atom).trans clockEq).symm

/-- The actual displayed pair in every Definition-5.3 edge pre-collision
has a genuine overlap of the SAME composed trajectory, including both
velocity-continuity clauses, at one original physical-input AE set. -/
private theorem ae_actualEdgeContact_is_overlap :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (context : EdgeContext hd positive Lambda Gamma tau molecules initial)
        (firstEdge : molecules.first.data.incidence.Edge)
        (secondEdge : molecules.second.data.incidence.Edge) (time : ℝ≥0),
        EdgePrecollisionAt context firstEdge secondEdge time →
        ∃ normal : Velocity d,
          OverlapAtPair epsilon
            (composedUnionTrajectory hd positive Lambda Gamma
              molecules initial) time
            (molecules.firstEdgeParticle firstEdge)
            (molecules.secondEdgeParticle secondEdge) normal := by
  filter_upwards [ae_actualEdgeContact_ne_cluster_atom_times hd positive molecules] with initial separated
  intro context firstEdge secondEdge time precollision
  have noAtoms := separated context firstEdge secondEdge time precollision
  have firstContinuous := velocityContinuous_of_no_atom_time hd positive context.firstReduction time
    precollision.1 noAtoms.1 (molecules.first.edgeParticle firstEdge)
  have secondContinuous := velocityContinuous_of_no_atom_time hd positive context.secondReduction time
    precollision.1 noAtoms.2 (molecules.second.edgeParticle secondEdge)
  have firstPath : trajectoryVelocity
      (composedUnionTrajectory hd positive Lambda Gamma molecules initial)
      (molecules.firstEdgeParticle firstEdge) =
      trajectoryVelocity (moleculePartialTrajectory hd positive Lambda Gamma molecules.first initial)
        (molecules.first.edgeParticle firstEdge) := by
    funext current
    exact congrArg Boltzmann.velocity (composedUnionTrajectory_firstEdgeParticle (hd := hd) (positive := positive)
      (Lambda := Lambda) (Gamma := Gamma) (molecules := molecules) (initial := initial) current firstEdge)
  have secondPath : trajectoryVelocity
      (composedUnionTrajectory hd positive Lambda Gamma molecules initial)
      (molecules.secondEdgeParticle secondEdge) =
      trajectoryVelocity (moleculePartialTrajectory hd positive Lambda Gamma molecules.second initial)
        (molecules.second.edgeParticle secondEdge) := by
    funext current
    exact congrArg Boltzmann.velocity (composedUnionTrajectory_secondEdgeParticle (hd := hd) (positive := positive)
      (Lambda := Lambda) (Gamma := Gamma) (molecules := molecules) (initial := initial) current secondEdge)
  have contact := precollision.2.2.2
  rw [Definition53DisjointMoleculePair.edgeParticlePair,
    particlePairPrecollisionalAt_distinctParticlePair_iff] at contact
  obtain ⟨normal, normalContact⟩ := contact
  refine ⟨normal, normalContact, ?_, ?_⟩
  · change ContinuousAt _ time
    rw [firstPath]
    exact firstContinuous
  · change ContinuousAt _ time
    rw [secondPath]
    exact secondContinuous


private theorem physical_no_contact_at_fixed_time (time : ℝ≥0) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (firstWitness : ActualMoleculeWitness hd positive Lambda Gamma tau molecules.first initial)
        (secondWitness : ActualMoleculeWitness hd positive Lambda Gamma tau molecules.second initial)
        (firstEdge : molecules.first.data.incidence.Edge)
        (secondEdge : molecules.second.data.incidence.Edge),
        dist (Kinetic.freeTransport (time : ℝ)
            (secondWitness.reduction.localClockEdgePhase secondEdge)).1
          (Kinetic.freeTransport (time : ℝ)
            (firstWitness.reduction.localClockEdgePhase firstEdge)).1 ≠ epsilon := by
  let firstSchedule := molecules.first.wellFormed.parentAcyclic.definition73AtomLinearization
  let secondSchedule := molecules.second.wellFormed.parentAcyclic.definition73AtomLinearization
  let firstPresentations := molecules.first.wellFormed.definition73AtomBranchPresentationFamily
  let secondPresentations := molecules.second.wellFormed.definition73AtomBranchPresentationFamily
  let firstOrigin : ℝ := ((molecules.first.data.layers.bounds.ellLo : ℝ) - 1) * (tau : ℝ)
  let secondOrigin : ℝ := ((molecules.second.data.layers.bounds.ellLo : ℝ) - 1) * (tau : ℝ)
  have each (firstEdge : molecules.first.data.incidence.Edge)
      (secondEdge : molecules.second.data.incidence.Edge) :=
    ae_definition73IndependentRegularStates_no_edge_contact_at_fixed_time
      firstSchedule secondSchedule molecules.first.wellFormed.linePathWellFormed
      molecules.second.wellFormed.linePathWellFormed firstPresentations secondPresentations
      (by omega : 0 < d) positive ((time : ℝ) + firstOrigin) firstEdge secondEdge
  have simultaneous := ae_all_iff.mpr fun firstEdge => ae_all_iff.mpr (each firstEdge)
  have physical := ae_definition53DisjointPhysicalInitialBottom_of_ae
    molecules firstOrigin secondOrigin simultaneous
  filter_upwards [physical] with initial good
  intro firstWitness secondWitness firstEdge secondEdge
  have firstBoundary := actualWitness_bottomPhases_eq hd positive firstWitness
  have secondBoundary := actualWitness_bottomPhases_eq hd positive secondWitness
  have avoided := good firstEdge secondEdge
    (firstWitness.reduction.absoluteClockEdgePhase, firstWitness.reduction.absoluteClockAtomTimes)
    (secondWitness.reduction.absoluteClockEdgePhase, secondWitness.reduction.absoluteClockAtomTimes)
    firstBoundary secondBoundary
    (firstWitness.reduction.absoluteClock_regularContact_of_isCMolecule
      firstPresentations molecules.first.isCMolecule)
    (secondWitness.reduction.absoluteClock_regularContact_of_isCMolecule
      secondPresentations molecules.second.isCMolecule)
  have sameOrigin : firstWitness.reduction.realClockOrigin = secondWitness.reduction.realClockOrigin := by
    simp only [AssociatedTopologicalReduction.realClockOrigin,
      molecules.first.lowestLayer_eq, molecules.second.lowestLayer_eq]
  have originEq : firstOrigin = firstWitness.reduction.realClockOrigin :=
    rfl
  rw [originEq] at avoided
  change dist (Kinetic.freeTransport
      ((time : ℝ) + firstWitness.reduction.realClockOrigin)
      (secondWitness.reduction.absoluteClockEdgePhase secondEdge)).1
    (Kinetic.freeTransport
      ((time : ℝ) + firstWitness.reduction.realClockOrigin)
      (firstWitness.reduction.absoluteClockEdgePhase firstEdge)).1 ≠ epsilon at avoided
  rw [firstWitness.reduction.freeTransport_absoluteClockEdgePhase, sameOrigin,
    secondWitness.reduction.freeTransport_absoluteClockEdgePhase] at avoided
  exact avoided

/-- One original physical-input AE set puts EVERY actual edge
pre-collision strictly between the original endpoints, before any context
or edge/time witness is chosen. -/
private theorem ae_actualEdgeContact_mem_Ioo :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (context : EdgeContext hd positive Lambda Gamma tau molecules initial)
        (firstEdge : molecules.first.data.incidence.Edge)
        (secondEdge : molecules.second.data.incidence.Edge) (time : ℝ≥0),
        EdgePrecollisionAt context firstEdge secondEdge time →
        time ∈ Set.Ioo 0 tau := by
  filter_upwards [physical_no_contact_at_fixed_time hd positive molecules 0,
    physical_no_contact_at_fixed_time hd positive molecules tau] with initial atZero atEnd
  intro context firstEdge secondEdge time precollision
  obtain ⟨normal, contact⟩ := actualContact_virtualPhases hd positive molecules context firstEdge secondEdge precollision
  have distance := (dist_comm _ _).trans (contactAtNormal_dist positive.le contact.1)
  change dist (Kinetic.freeTransport (time : ℝ)
      (context.secondReduction.reduction.localClockEdgePhase secondEdge)).1
    (Kinetic.freeTransport (time : ℝ)
      (context.firstReduction.reduction.localClockEdgePhase firstEdge)).1 = epsilon at distance
  have nonzero : time ≠ 0 := by
    intro same
    apply atZero context.firstReduction context.secondReduction firstEdge secondEdge
    simpa only [same] using distance
  have nonterminal : time ≠ tau := by
    intro same
    apply atEnd context.firstReduction context.secondReduction firstEdge secondEdge
    simpa only [same] using distance
  exact ⟨lt_of_le_of_ne precollision.1.1 nonzero.symm,
    lt_of_le_of_ne precollision.1.2 nonterminal⟩


end PairContact

section OriginalOverlaps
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
    {d : ℕ} {epsilon : ℝ} {Lambda Gamma : ℕ}
    (hd : 2 ≤ d) (positive : 0 < epsilon)
    {initial : Definition51FullConfiguration d N}
    (pair : Definition57ExactJoinedClusterEdgePair M)
    (firstEdge : (joinedPairMolecules M boundary pair).first.data.incidence.Edge)
    (secondEdge : (joinedPairMolecules M boundary pair).second.data.incidence.Edge)
    (time : ℝ≥0) (normal : Velocity d)
    (overlap : OverlapAtPair epsilon
      (composedUnionTrajectory hd positive Lambda Gamma (joinedPairMolecules M boundary pair) initial)
      time ((joinedPairMolecules M boundary pair).firstEdgeParticle firstEdge)
      ((joinedPairMolecules M boundary pair).secondEdgeParticle secondEdge) normal) :
    OverlapAtPair epsilon (physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial)
      time (originalParticle M boundary (boundary.joinedPair pair).first.1 firstEdge)
      (originalParticle M boundary (boundary.joinedPair pair).second.1 secondEdge) normal := by
  let carrier := boundary.joinedPair pair
  let molecules := joinedPairMolecules M boundary pair
  have firstRead (current : ℝ≥0) :
      physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial current
        (originalParticle M boundary carrier.first.1 firstEdge) =
      composedUnionTrajectory hd positive Lambda Gamma molecules initial current
        (molecules.firstEdgeParticle firstEdge) :=
    (physicalClusterProductTrajectory_cluster M boundary hd positive Lambda Gamma initial current carrier.first.1
      (molecules.first.data.incidence.lineOfEdge firstEdge)).trans
      (composedUnionTrajectory_firstEdgeParticle (hd := hd) (positive := positive)
      (Lambda := Lambda) (Gamma := Gamma) (molecules := molecules) (initial := initial) current firstEdge).symm
  have secondRead (current : ℝ≥0) :
      physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial current
        (originalParticle M boundary carrier.second.1 secondEdge) =
      composedUnionTrajectory hd positive Lambda Gamma molecules initial current
        (molecules.secondEdgeParticle secondEdge) :=
    (physicalClusterProductTrajectory_cluster M boundary hd positive Lambda Gamma initial current carrier.second.1
      (molecules.second.data.incidence.lineOfEdge secondEdge)).trans
      (composedUnionTrajectory_secondEdgeParticle (hd := hd) (positive := positive)
      (Lambda := Lambda) (Gamma := Gamma) (molecules := molecules) (initial := initial) current secondEdge).symm
  have different : originalParticle M boundary carrier.first.1 firstEdge ≠
      originalParticle M boundary carrier.second.1 secondEdge := by
    intro same
    have sameLine := Identity.equivFin.injective same
    exact carrier.clusters_ne
      (((boundary.clusters.realizes carrier.first.1).lineEquiv
        (molecules.first.data.incidence.lineOfEdge firstEdge)).2.symm.trans
        ((congrArg (definition57ExactClusterOfLine M.molecule) sameLine).trans
          ((boundary.clusters.realizes carrier.second.1).lineEquiv
            (molecules.second.data.incidence.lineOfEdge secondEdge)).2))
  refine ⟨⟨different, ?_⟩, ?_, ?_⟩
  · rw [firstRead, secondRead]
    exact overlap.precollisional.2
  · change ContinuousAt _ time
    rw [show trajectoryVelocity (physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial)
        (originalParticle M boundary carrier.first.1 firstEdge) = _ from
      funext fun current => congrArg Boltzmann.velocity (firstRead current)]
    exact overlap.firstContinuous
  · change ContinuousAt _ time
    rw [show trajectoryVelocity (physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial)
        (originalParticle M boundary carrier.second.1 secondEdge) = _ from
      funext fun current => congrArg Boltzmann.velocity (secondRead current)]
    exact overlap.secondContinuous

/-- Every original paper O-time is a genuine overlap of the actual global
cluster product at its ORIGINAL unordered particle pair. ONE physical-input
AE set precedes all indexings, realizations and original O-atoms. -/
private theorem ae_actualPhysicalClusterProduct_original_paper_overlaps
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (hd : 2 ≤ d) (positive : 0 < epsilon) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (indexing : Definition57ExactPaperOAtomIndexing M)
        (times : PaperOverlapTimeRealization M boundary hd positive Lambda Gamma tau initial indexing)
        (atom : Definition57LayerOAtom M),
        OverlapAtUnorderedPair epsilon
          (physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial)
          (times.overlapTime atom) (definition57ExactOAtomParticlePair M atom) := by
  have pairs (pair : Definition57ExactJoinedClusterEdgePair M) :
      let carrier := boundary.joinedPair pair
      ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
        ∀ (context : EdgeContext hd positive Lambda Gamma tau (joinedPairMolecules M boundary pair) initial)
          (firstEdge : (boundary.clusters.molecule carrier.first.1).data.incidence.Edge)
          (secondEdge : (boundary.clusters.molecule carrier.second.1).data.incidence.Edge) (time : ℝ≥0),
          EdgePrecollisionAt context firstEdge secondEdge time →
          ∃ normal : Velocity d,
            OverlapAtPair epsilon
              (composedUnionTrajectory hd positive Lambda Gamma (joinedPairMolecules M boundary pair) initial)
              time ((joinedPairMolecules M boundary pair).firstEdgeParticle firstEdge)
              ((joinedPairMolecules M boundary pair).secondEdgeParticle secondEdge) normal := by
    let carrier := boundary.joinedPair pair
    let molecules := joinedPairMolecules M boundary pair
    exact ae_actualEdgeContact_is_overlap hd positive molecules
  have simultaneous := ae_all_iff.mpr pairs
  filter_upwards [simultaneous] with initial good
  intro indexing times atom
  let carrier := boundary.joinedPair (indexing.joinedPair atom)
  obtain ⟨normal, overlap⟩ := good (indexing.joinedPair atom) (times.interaction atom).context
    carrier.firstEdge carrier.secondEdge (times.overlapTime atom) (times.actualPrecollision atom)
  exact ⟨originalParticle M boundary carrier.first.1 carrier.firstEdge,
    originalParticle M boundary carrier.second.1 carrier.secondEdge, normal,
    original_pair M boundary indexing atom,
    lift_overlap M boundary hd positive (indexing.joinedPair atom)
      carrier.firstEdge carrier.secondEdge (times.overlapTime atom) normal overlap⟩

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
    (hd : 2 ≤ d) (positive : 0 < epsilon)
    {initial : Definition51FullConfiguration d N}
    (witnesses : (cluster : Definition57ExactCluster M.molecule) →
      ActualMoleculeWitness hd positive Lambda Gamma tau (boundary.clusters.molecule cluster) initial)
    {indexing : Definition57ExactPaperOAtomIndexing M}
    (times : PaperOverlapTimeRealization M boundary hd positive Lambda Gamma tau initial indexing)
    (atom : Definition57LayerOAtom M) :
    let carrier := boundary.joinedPair (indexing.joinedPair atom)
    let pieces := physicalClusterProductSegmentPieceEquiv M boundary hd positive Lambda Gamma initial witnesses
    times.overlapTime atom ∈ (pieces carrier.first.2.1).1.times ∧
      times.overlapTime atom ∈ (pieces carrier.second.2.1).1.times ∧
      definition57ExactOAtomParticlePair M atom =
        Sym2.mk (pieces carrier.first.2.1).1.particle (pieces carrier.second.2.1).1.particle := by
  let carrier := boundary.joinedPair (indexing.joinedPair atom)
  let pieces := physicalClusterProductSegmentPieceEquiv M boundary hd positive Lambda Gamma initial witnesses
  have firstSpec := physicalClusterProductSegmentPieceEquiv_cluster M boundary
    hd positive Lambda Gamma initial witnesses carrier.first.1
      ((boundary.clusters.molecule carrier.first.1).data.incidence.maximalOvSegmentOf carrier.firstEdge)
  have secondSpec := physicalClusterProductSegmentPieceEquiv_cluster M boundary
    hd positive Lambda Gamma initial witnesses carrier.second.1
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
    (hd : 2 ≤ d) (positive : 0 < epsilon)
    {initial : Definition51FullConfiguration d N}
    (witnesses : (cluster : Definition57ExactCluster M.molecule) →
      ActualMoleculeWitness hd positive Lambda Gamma tau (boundary.clusters.molecule cluster) initial)
    {indexing : Definition57ExactPaperOAtomIndexing M}
    (times : PaperOverlapTimeRealization M boundary hd positive Lambda Gamma tau initial indexing) :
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
  let pieces := physicalClusterProductSegmentPieceEquiv M boundary hd positive Lambda Gamma initial witnesses
  have firstData := paper_piece_data M boundary hd positive witnesses times first
  have secondData := paper_piece_data M boundary hd positive witnesses times second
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
private theorem ae_actualPhysicalClusterProduct_overlapEmbedding
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (hd : 2 ≤ d) (positive : 0 < epsilon) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ _witnesses : (cluster : Definition57ExactCluster M.molecule) →
          ActualMoleculeWitness hd positive Lambda Gamma tau (boundary.clusters.molecule cluster) initial,
        ∀ (indexing : Definition57ExactPaperOAtomIndexing M)
          (times : PaperOverlapTimeRealization M boundary hd positive Lambda Gamma tau initial indexing),
          ∃ embedding : M.molecule.data.incidence.OverlapAtom ↪
              OverlapOccurrenceOn epsilon
                (physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial)
                (associatedTransportTime M.molecule.data tau),
            ∀ atom : M.molecule.data.incidence.OverlapAtom,
              (embedding atom).1 = (times.overlapTime (M.oAtomEquiv atom),
                definition57ExactOAtomParticlePair M (M.oAtomEquiv atom)) := by
  filter_upwards [ae_actualPhysicalClusterProduct_original_paper_overlaps
    M boundary hd positive] with initial good
  intro witnesses indexing times
  let eventMap : M.molecule.data.incidence.OverlapAtom →
      OverlapOccurrenceOn epsilon
        (physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial)
        (associatedTransportTime M.molecule.data tau) := fun atom =>
    ⟨(times.overlapTime (M.oAtomEquiv atom), definition57ExactOAtomParticlePair M (M.oAtomEquiv atom)),
      by simpa only [definition57ExactAssociatedTransportTime_eq] using
        (times.actualPrecollision (M.oAtomEquiv atom)).1,
      good indexing times (M.oAtomEquiv atom)⟩
  have injective : Function.Injective eventMap := by
    intro first second same
    apply M.oAtomEquiv.injective
    apply paper_event_injective M boundary hd positive witnesses times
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
private theorem ae_actualPhysicalClusterProduct_paper_piece_neighborhoods
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (hd : 2 ≤ d) (positive : 0 < epsilon) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ witnesses : (cluster : Definition57ExactCluster M.molecule) →
          ActualMoleculeWitness hd positive Lambda Gamma tau (boundary.clusters.molecule cluster) initial,
        ∀ (indexing : Definition57ExactPaperOAtomIndexing M)
          (times : PaperOverlapTimeRealization M boundary hd positive Lambda Gamma tau initial indexing)
          (atom : Definition57LayerOAtom M),
          let carrier := boundary.joinedPair (indexing.joinedPair atom)
          let pieces := physicalClusterProductSegmentPieceEquiv M boundary hd positive Lambda Gamma initial witnesses
          (pieces carrier.first.2.1).1.times ∈ nhds (times.overlapTime atom) ∧
            (pieces carrier.second.2.1).1.times ∈ nhds (times.overlapTime atom) := by
  have pairs (pair : Definition57ExactJoinedClusterEdgePair M) :
      let carrier := boundary.joinedPair pair
      ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
        ∀ (context : EdgeContext hd positive Lambda Gamma tau (joinedPairMolecules M boundary pair) initial)
          (firstEdge : (boundary.clusters.molecule carrier.first.1).data.incidence.Edge)
          (secondEdge : (boundary.clusters.molecule carrier.second.1).data.incidence.Edge) (time : ℝ≥0),
          EdgePrecollisionAt context firstEdge secondEdge time →
          (context.firstEdgePiece firstEdge).times ∈ nhds time ∧
            (context.secondEdgePiece secondEdge).times ∈ nhds time := by
    let carrier := boundary.joinedPair pair
    let molecules := joinedPairMolecules M boundary pair
    filter_upwards [ae_actualEdgeContact_mem_Ioo hd positive molecules,
      ae_actualEdgeContact_ne_cluster_atom_times hd positive molecules]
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
  have firstSpec := physicalClusterProductSegmentPieceEquiv_cluster M boundary
    hd positive Lambda Gamma initial witnesses carrier.first.1
      ((boundary.clusters.molecule carrier.first.1).data.incidence.maximalOvSegmentOf carrier.firstEdge)
  have secondSpec := physicalClusterProductSegmentPieceEquiv_cluster M boundary
    hd positive Lambda Gamma initial witnesses carrier.second.1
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
private theorem ae_actualPhysicalClusterProduct_overlapEmbedding_incidence
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (hd : 2 ≤ d) (positive : 0 < epsilon) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ witnesses : (cluster : Definition57ExactCluster M.molecule) →
          ActualMoleculeWitness hd positive Lambda Gamma tau (boundary.clusters.molecule cluster) initial,
        ∀ (indexing : Definition57ExactPaperOAtomIndexing M)
          (times : PaperOverlapTimeRealization M boundary hd positive Lambda Gamma tau initial indexing),
          ∃ embedding : M.molecule.data.incidence.OverlapAtom ↪
              OverlapOccurrenceOn epsilon
                (physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial)
                (associatedTransportTime M.molecule.data tau),
            (∀ atom : M.molecule.data.incidence.OverlapAtom,
              (embedding atom).1 = (times.overlapTime (M.oAtomEquiv atom),
                definition57ExactOAtomParticlePair M (M.oAtomEquiv atom))) ∧
            ∀ (atom : M.molecule.data.incidence.OverlapAtom)
              (segment : M.molecule.data.incidence.MaximalOvSegment) (side : Side),
              segment.IncidentAtOnSide atom.1 side →
              ((physicalClusterProductSegmentPieceEquiv M boundary hd positive Lambda Gamma initial witnesses)
                segment).1.TouchesOverlapOnSide side (embedding atom) := by
  filter_upwards [ae_actualPhysicalClusterProduct_overlapEmbedding M boundary hd positive,
    ae_actualPhysicalClusterProduct_paper_piece_neighborhoods M boundary hd positive]
    with initial embeddings neighborhoods
  intro witnesses indexing times
  obtain ⟨embedding, read⟩ := embeddings witnesses indexing times
  refine ⟨embedding, read, ?_⟩
  intro atom segment side incidence
  let pieces := physicalClusterProductSegmentPieceEquiv M boundary hd positive Lambda Gamma initial witnesses
  let carrier := boundary.joinedPair (indexing.joinedPair (M.oAtomEquiv atom))
  have nearby := neighborhoods witnesses indexing times (M.oAtomEquiv atom)
  have data := paper_piece_data M boundary hd positive witnesses times (M.oAtomEquiv atom)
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


end OriginalOverlaps

section MixedAssembly
variable {N ell : ℕ} (M : Definition57OneLayerMolecule ell)

private def actualEvents
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {gamma : RawTrajectory d M.molecule.data.incidence.lineCount}
    (collisions : M.molecule.data.incidence.CollisionAtom ≃
      CollisionOccurrenceOn epsilon gamma (associatedTransportTime M.molecule.data tau))
    (overlaps : M.molecule.data.incidence.OverlapAtom ↪
      OverlapOccurrenceOn epsilon gamma (associatedTransportTime M.molecule.data tau)) :
    AssociatedAtomEventCorrespondence M.molecule.data epsilon gamma tau := by
  have isO (atom : M.molecule.data.incidence.Atom)
      (notC : ¬ M.molecule.data.incidence.atomKind atom = .C) :
      M.molecule.data.incidence.atomKind atom = .O := by
    cases kind : M.molecule.data.incidence.atomKind atom <;> simp_all
  let eventTime := fun atom => if kind : M.molecule.data.incidence.atomKind atom = .C
    then (collisions ⟨atom, kind⟩).time else (overlaps ⟨atom, isO atom kind⟩).time
  refine ⟨eventTime, collisions, overlaps, ?_, ?_⟩
  · intro atom
    dsimp only [eventTime]
    rw [dite_eq_left atom.2]
  · intro atom
    have notC : ¬ M.molecule.data.incidence.atomKind atom.1 = .C := by rw [atom.2]; decide
    dsimp only [eventTime]
    rw [dite_eq_right notC]

private theorem parent_order_of_actual_incidence
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {gamma : RawTrajectory d M.molecule.data.incidence.lineCount}
    (pieces : M.molecule.data.incidence.MaximalOvSegment ≃
      MaximalTrajectoryLinearPiece gamma (associatedTransportTime M.molecule.data tau))
    (events : AssociatedAtomEventCorrespondence M.molecule.data epsilon gamma tau)
    (admissible : AdmissibleTrajectoryOn epsilon gamma
      (associatedReductionTimeWindow M.molecule.data tau))
    (collisionIncidence : ∀ (atom : M.molecule.data.incidence.CollisionAtom)
      (segment : M.molecule.data.incidence.MaximalOvSegment) (side : Side),
      segment.IncidentAtOnSide atom.1 side →
        (pieces segment).1.TouchesCollisionOnSide side (events.collisionEquiv atom))
    (overlapIncidence : ∀ (atom : M.molecule.data.incidence.OverlapAtom)
      (segment : M.molecule.data.incidence.MaximalOvSegment) (side : Side),
      segment.IncidentAtOnSide atom.1 side →
        (pieces segment).1.TouchesOverlapOnSide side (events.overlapEmbedding atom))
    (overlapTime : Definition57LayerOAtom M → ℝ≥0)
    (overlapRead : ∀ atom : M.molecule.data.incidence.OverlapAtom,
      events.eventTime atom.1 = overlapTime (M.oAtomEquiv atom))
    (order : Definition57OverlapOrderEvent M overlapTime) :
    ∀ {parent child : M.molecule.data.incidence.Atom},
      M.molecule.data.incidence.Parent parent child →
        events.eventTime child < events.eventTime parent := by
  intro parent child relation
  obtain ⟨edge, _, parentIncidence, childIncidence⟩ := relation
  let segment := M.molecule.data.incidence.maximalOvSegmentOf edge
  have parentSide : segment.IncidentAtOnSide parent .bottom :=
    ⟨edge, M.molecule.data.incidence.mem_maximalOvSegmentOf edge, parentIncidence⟩
  have childSide : segment.IncidentAtOnSide child .top :=
    ⟨edge, M.molecule.data.incidence.mem_maximalOvSegmentOf edge, childIncidence⟩
  cases parentKind : M.molecule.data.incidence.atomKind parent with
  | C =>
      let parentC : M.molecule.data.incidence.CollisionAtom := ⟨parent, parentKind⟩
      have parentTouch := collisionIncidence parentC segment .bottom parentSide
      cases childKind : M.molecule.data.incidence.atomKind child with
      | C =>
          let childC : M.molecule.data.incidence.CollisionAtom := ⟨child, childKind⟩
          have childTouch := collisionIncidence childC segment .top childSide
          obtain ⟨query, member⟩ := (pieces segment).1.nonempty
          have lower := (pieces segment).1.collisionTime_lt_of_touchesCollisionOnSide_top
            admissible (events.collisionEquiv childC) childTouch query member
          have upper := (pieces segment).1.le_collisionTime_of_touchesCollisionOnSide_bottom
            (events.collisionEquiv parentC) parentTouch query member
          rw [events.collision_time childC, events.collision_time parentC]
          exact lower.trans_le upper
      | O =>
          let childO : M.molecule.data.incidence.OverlapAtom := ⟨child, childKind⟩
          have childTouch := overlapIncidence childO segment .top childSide
          obtain ⟨query, member, after⟩ := TrajectoryLinearPiece.exists_lt_of_approaches_top childTouch.1
          have upper := (pieces segment).1.le_collisionTime_of_touchesCollisionOnSide_bottom
            (events.collisionEquiv parentC) parentTouch query member
          rw [events.overlap_time childO, events.collision_time parentC]
          exact after.trans_le upper
  | O =>
      let parentO : M.molecule.data.incidence.OverlapAtom := ⟨parent, parentKind⟩
      cases childKind : M.molecule.data.incidence.atomKind child with
      | C =>
          let childC : M.molecule.data.incidence.CollisionAtom := ⟨child, childKind⟩
          have parentTouch := overlapIncidence parentO segment .bottom parentSide
          have childTouch := collisionIncidence childC segment .top childSide
          obtain ⟨query, member, before⟩ := TrajectoryLinearPiece.exists_le_of_approaches_bottom parentTouch.1
          have lower := (pieces segment).1.collisionTime_lt_of_touchesCollisionOnSide_top
            admissible (events.collisionEquiv childC) childTouch query member
          rw [events.collision_time childC, events.overlap_time parentO]
          exact lower.trans_le before
      | O =>
          let childO : M.molecule.data.incidence.OverlapAtom := ⟨child, childKind⟩
          rw [overlapRead childO, overlapRead parentO]
          exact order (M.oAtomEquiv childO) (M.oAtomEquiv parentO)
            (M.molecule.data.incidence.precedes_of_parent ⟨edge, by
              exact M.molecule.wellFormed.linePathWellFormed.edgeForm_eq_bond_of_bottom_top_incidence
                parentIncidence childIncidence, parentIncidence, childIncidence⟩)
            ⟨segment, ⟨.top, childSide⟩, ⟨.bottom, parentSide⟩⟩

/-- Actual first-factor cluster witnesses and the literal second-factor
O-time realization/order produce a COMPLETE reduction of the original
canonical physical cluster product to the ORIGINAL mixed molecule. -/
private theorem ae_actualCanonicalClusterProduct_associatedReduction
    (globalDeletion : AllODeletedCMolecule M.molecule.data)
    (labelBounds : ∀ line : M.molecule.data.incidence.Line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (labelInjective : Function.Injective M.molecule.labels)
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (hd : 2 ≤ d) (positive : 0 < epsilon) (htau : 0 < tau) :
    let boundary := definition57ExactCanonicalCarrierBoundary_of_labels
      M globalDeletion labelBounds labelInjective
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ witnesses : (cluster : Definition57ExactCluster M.molecule) →
          ActualMoleculeWitness hd positive Lambda Gamma tau (boundary.clusters.molecule cluster) initial,
        ∀ (indexing : Definition57ExactPaperOAtomIndexing M)
          (times : PaperOverlapTimeRealization M boundary hd positive Lambda Gamma tau initial indexing),
          Definition57OverlapOrderEvent M times.overlapTime →
          ∃ reduction : AssociatedTopologicalReduction M.molecule.data epsilon
              (physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial) tau,
            (∀ edge : M.molecule.data.incidence.Edge,
              (reduction.segmentPieceEquiv (M.molecule.data.incidence.maximalOvSegmentOf edge)).1.particle =
                Identity.equivFin (M.molecule.data.incidence.lineOfEdge edge)) ∧
            (∀ (cluster : Definition57ExactCluster M.molecule)
              (atom : (boundary.clusters.molecule cluster).data.incidence.CollisionAtom),
              reduction.events.eventTime ((boundary.clusters.realizes cluster).cAtomEquiv atom).1.1 =
                (witnesses cluster).reduction.events.eventTime atom.1) ∧
            (∀ atom : M.molecule.data.incidence.OverlapAtom,
              reduction.events.eventTime atom.1 = times.overlapTime (M.oAtomEquiv atom)) := by
  let boundary := definition57ExactCanonicalCarrierBoundary_of_labels
    M globalDeletion labelBounds labelInjective
  filter_upwards [ae_physicalClusterProduct_admissible M boundary hd positive Lambda Gamma tau,
    ae_canonicalClusterProduct_collisionEquiv_incidence
      M globalDeletion labelBounds labelInjective hd positive Lambda Gamma tau,
    ae_actualPhysicalClusterProduct_overlapEmbedding_incidence M boundary hd positive]
    with initial admissible collisions overlaps
  intro witnesses indexing times paperOrder
  obtain ⟨collisionMap, collisionRead, collisionIncidence⟩ := collisions witnesses
  obtain ⟨overlapMap, overlapMapRead, overlapIncidence⟩ := overlaps witnesses indexing times
  let pieces := physicalClusterProductSegmentPieceEquiv M boundary hd positive Lambda Gamma initial witnesses
  let events := actualEvents M collisionMap overlapMap
  have overlapRead (atom : M.molecule.data.incidence.OverlapAtom) :
      events.eventTime atom.1 = times.overlapTime (M.oAtomEquiv atom) :=
    (events.overlap_time atom).trans (congrArg Prod.fst (overlapMapRead atom))
  have originalLayer (atom : M.molecule.data.incidence.Atom) :
      (M.molecule.data.layers.atomLayer atom).1 = ell := by
    have lower := AtomLayer.lower_le (M.molecule.data.layers.atomLayer atom)
    have upper := AtomLayer.le_upper (M.molecule.data.layers.atomLayer atom)
    have lowest := M.lowestLayer_eq
    have highest := M.highestLayer_eq
    omega
  let reduction : AssociatedTopologicalReduction M.molecule.data epsilon
      (physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial) tau :=
    { dimension_at_least_two := hd
      lowestLayerPositive := by rw [M.lowestLayer_eq]; exact M.layer_positive
      epsilon_pos := positive
      tau_pos := htau
      moleculeWellFormed := M.molecule.wellFormed
      trajectoryAdmissible := admissible witnesses
      segmentPieceEquiv := pieces
      events := events
      collision_incidence := collisionIncidence
      overlap_incidence := overlapIncidence
      parent_time_order := parent_order_of_actual_incidence M pieces events (admissible witnesses)
        collisionIncidence overlapIncidence times.overlapTime overlapRead paperOrder
      sameLine_sameParticle := by
        intro first second related
        obtain ⟨firstEdge, firstMember, secondEdge, secondMember, sameLine⟩ := related
        have firstRead := physicalClusterProductSegmentPieceEquiv_particle
          M boundary hd positive Lambda Gamma initial witnesses firstEdge
        have secondRead := physicalClusterProductSegmentPieceEquiv_particle
          M boundary hd positive Lambda Gamma initial witnesses secondEdge
        rw [← M.molecule.data.incidence.eq_maximalOvSegmentOf_of_mem first firstMember] at firstRead
        rw [← M.molecule.data.incidence.eq_maximalOvSegmentOf_of_mem second secondMember] at secondRead
        exact firstRead.trans ((congrArg Identity.equivFin sameLine).trans secondRead.symm)
      layer_time := by
        intro atom
        simp only [associatedLayerTimeWindow, originalLayer atom, M.lowestLayer_eq,
          Nat.sub_self, Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul]
        cases kind : M.molecule.data.incidence.atomKind atom with
        | C =>
            let collisionAtom : M.molecule.data.incidence.CollisionAtom := ⟨atom, kind⟩
            rw [events.collision_time collisionAtom]
            simpa only [definition57ExactAssociatedTransportTime_eq] using
              (events.collisionEquiv collisionAtom).time_mem_window
        | O =>
            let overlapAtom : M.molecule.data.incidence.OverlapAtom := ⟨atom, kind⟩
            rw [events.overlap_time overlapAtom]
            simpa only [definition57ExactAssociatedTransportTime_eq] using
              (events.overlapEmbedding overlapAtom).time_mem_window }
  refine ⟨reduction, ?_, ?_, overlapRead⟩
  · exact physicalClusterProductSegmentPieceEquiv_particle M boundary hd positive Lambda Gamma initial witnesses
  · intro cluster atom
    exact (events.collision_time ((boundary.clusters.realizes cluster).cAtomEquiv atom).1).trans
      (collisionRead cluster atom)


end MixedAssembly

section SupportReadback
variable {N ell : ℕ} (M : Definition57OneLayerMolecule ell)

private theorem exists_actualClusterCAtom
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (atom : M.molecule.data.incidence.CollisionAtom) :
    ∃ (cluster : Definition57ExactCluster M.molecule)
      (localAtom : (boundary.clusters.molecule cluster).data.incidence.CollisionAtom),
      ((boundary.clusters.realizes cluster).cAtomEquiv localAtom).1 = atom := by
  let pair := M.molecule.data.incidence.bottomPortPair
    M.molecule.wellFormed.atomsHaveTwoBottomPorts atom.1
  let edge := M.molecule.data.incidence.portEdge pair.first
  let cluster := definition57ExactClusterOfEdge M.molecule edge
  have member : atom ∈ definition57ExactClusterCAtoms M.molecule cluster :=
    (definition57_mem_exactClusterCAtoms_iff M.molecule cluster atom).mpr
      ⟨edge, .bottom, rfl, M.molecule.data.incidence.edgeAtAtomOnBottom_portEdge pair.first_mem⟩
  obtain ⟨localAtom, equal⟩ := (boundary.clusters.realizes cluster).cAtomEquiv.surjective ⟨atom, member⟩
  exact ⟨cluster, localAtom, congrArg Subtype.val equal⟩

private theorem witness_event_mem_Ioo
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    {Lambda Gamma : ℕ} (tau : PositiveLayerWidth)
    (clusterM : Definition53OneLayerCMolecule N ell)
    {initial : Definition51FullConfiguration d N}
    (witness : ActualMoleculeWitness hd positive Lambda Gamma tau.1 clusterM initial)
    (domain : witness.reduction.absoluteClockAtomTimes ∈
      definition73RealAssociatedTimeDomain clusterM.data.layers tau)
    (atom : clusterM.data.incidence.Atom) :
    witness.reduction.events.eventTime atom ∈ Set.Ioo 0 tau.1 := by
  have layer : (clusterM.data.layers.atomLayer atom).1 = ell := by
    have bounds := Finset.mem_Icc.mp (clusterM.data.layers.atomLayer atom).2
    have lowest := clusterM.lowestLayer_eq
    have highest := clusterM.highestLayer_eq
    omega
  have range := domain.1 atom
  change (((clusterM.data.layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ) <
      witness.reduction.absoluteClockAtomTimes atom ∧
    witness.reduction.absoluteClockAtomTimes atom <
      ((clusterM.data.layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ) at range
  simp only [AssociatedTopologicalReduction.absoluteClockAtomTimes,
    AssociatedTopologicalReduction.realClockOrigin, layer, clusterM.lowestLayer_eq] at range
  have lower : (0 : ℝ) < (witness.reduction.events.eventTime atom : ℝ) := by nlinarith [range.1]
  have upper : (witness.reduction.events.eventTime atom : ℝ) < (tau.1 : ℝ) := by nlinarith [range.2]
  exact ⟨by exact_mod_cast lower, by exact_mod_cast upper⟩

private theorem ae_actualBodyOrderedContact_reduction
    (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : PositiveLayerWidth)
    (indexing : Definition57ExactPaperOAtomIndexing M) :
    let boundary := definition57ExactCanonicalCarrierBoundary_of_labels
      M deleted bounds M.molecule.labels.injective
    let gamma := physicalClusterProductTrajectory M boundary hd positive Lambda Gamma
    let origin : ℝ := ((ell : ℝ) - 1) * (tau.1 : ℝ)
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      clusterSupportIndicator M boundary hd positive Lambda Gamma tau.1 initial *
        definition57PropositionIndicator
          (paperOrderedContactEvent M boundary hd positive Lambda Gamma tau.1 indexing initial) ≠ 0 →
      ∃ r : AssociatedTopologicalReduction M.molecule.data epsilon (gamma initial) tau.1,
        r.lineParticleEquiv = Identity.equivFin ∧
        r.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain M.molecule.data.layers tau ∧
        (∀ line : M.molecule.data.incidence.Line,
          r.absoluteClockEdgePhase (M.molecule.wellFormed.lineEndWellFormed.bottomEndOf line).1 =
            Kinetic.freeTransport (-origin) (initial ⟨M.molecule.labels line, bounds line⟩)) ∧
        (∀ line : M.molecule.data.incidence.Line,
          gamma initial tau.1 (Identity.equivFin line) =
            Kinetic.freeTransport ((ell : ℝ) * (tau.1 : ℝ))
              (r.absoluteClockEdgePhase (M.molecule.wellFormed.lineEndWellFormed.topEndOf line).1)) := by
  let boundary := definition57ExactCanonicalCarrierBoundary_of_labels
    M deleted bounds M.molecule.labels.injective
  let gamma := physicalClusterProductTrajectory M boundary hd positive Lambda Gamma
  have pairInterior (pair : Definition57ExactJoinedClusterEdgePair M) :=
    ae_actualEdgeContact_mem_Ioo (tau := tau.1) (Lambda := Lambda) (Gamma := Gamma)
      hd positive (joinedPairMolecules M boundary pair)
  filter_upwards [ae_actualCanonicalClusterProduct_associatedReduction
    (tau := tau.1) (Lambda := Lambda) (Gamma := Gamma)
    M deleted bounds M.molecule.labels.injective hd positive tau.2,
    ae_allTopologicalMolecules_strictTimeDomain (N := N) hd positive Lambda Gamma tau,
    ae_all_iff.mpr pairInterior] with initial assemble strict interior
  intro supported
  have body : clusterSupportIndicator M boundary hd positive Lambda Gamma tau.1 initial ≠ 0 :=
    (mul_ne_zero_iff.mp supported).1
  have orderedFactor := (mul_ne_zero_iff.mp supported).2
  have ordered : paperOrderedContactEvent M boundary hd positive Lambda Gamma tau.1 indexing initial := by
    by_contra absent
    exact orderedFactor ((definition57PropositionIndicator_eq_zero_iff _).mpr absent)
  obtain ⟨times, paperOrder⟩ := ordered
  have clusterEvents := (clusterSupportIndicator_ne_zero_iff M boundary hd positive Lambda Gamma tau.1 initial).mp body
  let witnesses : (cluster : Definition57ExactCluster M.molecule) →
      ActualMoleculeWitness hd positive Lambda Gamma tau.1 (boundary.clusters.molecule cluster) initial :=
    fun cluster => Classical.choice (clusterEvents cluster)
  obtain ⟨r, particles, cClocks, oClocks⟩ := assemble witnesses indexing times paperOrder
  have named : r.lineParticleEquiv = Identity.equivFin := by
    apply Equiv.ext
    intro line
    change (r.segmentPieceEquiv (M.molecule.data.incidence.maximalOvSegmentOf
      (r.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1)).1.particle = Identity.equivFin line
    exact (particles _).trans (congrArg Identity.equivFin
      (r.moleculeWellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf line))
  have eventInterior (atom : M.molecule.data.incidence.Atom) :
      r.events.eventTime atom ∈ Set.Ioo 0 tau.1 := by
    cases kind : M.molecule.data.incidence.atomKind atom with
    | C =>
        obtain ⟨cluster, localAtom, same⟩ := exists_actualClusterCAtom M boundary ⟨atom, kind⟩
        have source : ((boundary.clusters.realizes cluster).cAtomEquiv localAtom).1.1 = atom :=
          congrArg Subtype.val same
        rw [← source, cClocks cluster localAtom]
        exact witness_event_mem_Ioo hd positive tau (boundary.clusters.molecule cluster)
          (witnesses cluster) (strict ell (boundary.clusters.molecule cluster) (witnesses cluster)) localAtom.1
    | O =>
        let overlap : M.molecule.data.incidence.OverlapAtom := ⟨atom, kind⟩
        rw [oClocks overlap]
        let atomO := M.oAtomEquiv overlap
        let pair := indexing.joinedPair atomO
        let carrier := boundary.joinedPair pair
        exact interior pair (times.interaction atomO).context carrier.firstEdge carrier.secondEdge
          (times.overlapTime atomO) (times.actualPrecollision atomO)
  have originRead : r.realClockOrigin = ((ell : ℝ) - 1) * (tau.1 : ℝ) := by
    rw [AssociatedTopologicalReduction.realClockOrigin, M.lowestLayer_eq]
  have domain : r.absoluteClockAtomTimes ∈
      definition73RealAssociatedTimeDomain M.molecule.data.layers tau := by
    refine ⟨?_, fun _ _ related => r.absoluteClockAtomTimes_lt_of_parent related⟩
    intro atom
    have layer : (M.molecule.data.layers.atomLayer atom).1 = ell := by
      have lower := AtomLayer.lower_le (M.molecule.data.layers.atomLayer atom)
      have upper := AtomLayer.le_upper (M.molecule.data.layers.atomLayer atom)
      have lowest := M.lowestLayer_eq
      have highest := M.highestLayer_eq
      omega
    have lower : (0 : ℝ) < (r.events.eventTime atom : ℝ) := by exact_mod_cast (eventInterior atom).1
    have upper : (r.events.eventTime atom : ℝ) < (tau.1 : ℝ) := by exact_mod_cast (eventInterior atom).2
    change (((M.molecule.data.layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ) <
        r.absoluteClockAtomTimes atom ∧
      r.absoluteClockAtomTimes atom < ((M.molecule.data.layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ)
    simp only [AssociatedTopologicalReduction.absoluteClockAtomTimes, layer, originRead]
    constructor <;> nlinarith
  refine ⟨r, named, domain, ?_, ?_⟩
  · intro line
    have owner : r.lineParticle line = Identity.equivFin line := DFunLike.congr_fun named line
    have zero := physicalClusterProductTrajectory_zero M boundary hd positive Lambda Gamma initial line
    have label : (boundary.ambient.lineLabelEquiv line).1 =
        (⟨M.molecule.labels line, bounds line⟩ : Definition46ParticleLabel N) :=
      Subtype.ext (boundary.ambient.label_eq line)
    rw [label] at zero
    have read := r.absoluteClockEdgePhase_bottomEndOf_eq_initial line
    rw [owner, zero, originRead] at read
    exact read
  · intro line
    have horizon : associatedTransportTime M.molecule.data tau.1 = tau.1 := by
      simp only [associatedTransportTime, associatedLayerCount, M.lowestLayer_eq, M.highestLayer_eq,
        Nat.sub_self, zero_add, Nat.cast_one, one_mul]
    have read := r.finalPhase_eq_freeTransport_absoluteTop_of_mem_realAssociatedTimeDomain domain line
    rw [horizon, named, originRead] at read
    have clock : (tau.1 : ℝ) + ((ell : ℝ) - 1) * (tau.1 : ℝ) =
        (ell : ℝ) * (tau.1 : ℝ) := by ring
    rw [clock] at read
    exact read

end SupportReadback

section ActualWeight
variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
  (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) s_le_N).AllRootComponentsSmall
    parameters.Lambda split.source.2.1.1)
  (Hprev : Finset ℕ)
  (roots : Definition510Equation525PhysicalSourceHasPaperRoots split.source)

private abbrev owner := (canonicalSourceSplit split).retainedOwnerMolecule small
private abbrev ActualPart := Option (Definition514SingleRoot (owner split small) Hprev)
private abbrev actualM (part : ActualPart split small Hprev) :=
  definition514ActualComponentOneLayerMolecule (owner split small) Hprev part
private abbrev actualBoundary (part : ActualPart split small Hprev) :=
  definition57ExactCanonicalCarrierBoundary_of_labels (actualM split small Hprev part)
    (markedActualDeletion split small Hprev roots part)
    (markedActualComponentBounds split small Hprev roots part)
    (actualM split small Hprev part).molecule.labels.injective

/-- Nonzero SAME signed actual marked weight constructs the ORIGINAL mixed
reduction of its actual cluster product.  Every original particle, bottom
phase, strict absolute clock and top-end reader is retained.  The sign and
AL-prime are used only to extract the genuine nonzero BODY/ordered factors;
no Footnote-7 condition, raw-source converse or target equality is a premise.
This is the witness consumed by the masked joint/root-set readback in I3. -/
theorem ae_markedActualComponentLocalWeight_mixedReduction
    (part : ActualPart split small Hprev)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    let M := actualM split small Hprev part
    let boundary := actualBoundary split small Hprev roots part
    let gamma := physicalClusterProductTrajectory M boundary hd positive parameters.Lambda parameters.Gamma
    let origin : ℝ := ((ell : ℝ) - 1) * (tau.1 : ℝ)
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      markedActualComponentLocalWeight split small Hprev roots hd positive tau part initial ≠ 0 →
      ∃ r : AssociatedTopologicalReduction M.molecule.data epsilon (gamma initial) tau.1,
        r.lineParticleEquiv = Identity.equivFin ∧
        r.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain M.molecule.data.layers tau ∧
        (∀ line : M.molecule.data.incidence.Line,
          r.absoluteClockEdgePhase (M.molecule.wellFormed.lineEndWellFormed.bottomEndOf line).1 =
            Kinetic.freeTransport (-origin)
              (initial ⟨M.molecule.labels line, markedActualComponentBounds split small Hprev roots part line⟩)) ∧
        (∀ line : M.molecule.data.incidence.Line,
          gamma initial tau.1 (Identity.equivFin line) =
            Kinetic.freeTransport ((ell : ℝ) * (tau.1 : ℝ))
              (r.absoluteClockEdgePhase (M.molecule.wellFormed.lineEndWellFormed.topEndOf line).1)) := by
  let M := actualM split small Hprev part
  let index := definition57ExactPaperOAtomIndexing_of_forest M
    ((definition514ActualComponentRestriction (owner split small) Hprev part).deletedClusterGraph_isForest_of_source
      (owner split small).2.1.2.2.2.2.2)
  filter_upwards [ae_actualBodyOrderedContact_reduction M
    (markedActualDeletion split small Hprev roots part)
    (markedActualComponentBounds split small Hprev roots part)
    hd positive parameters.Lambda parameters.Gamma tau index] with initial reduction
  intro supported
  apply reduction
  unfold markedActualComponentLocalWeight at supported
  have supportedFactors := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp supported).1).2
  exact supportedFactors

end ActualWeight
end
end Boltzmann.HardSphere.Section5ActualAE.Topological
