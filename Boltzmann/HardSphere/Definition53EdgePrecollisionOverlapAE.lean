module

public import Boltzmann.Molecule.IndependentRegularStateAtomContactNullity
public import Boltzmann.HardSphere.Definition53DisjointPhysicalInitialBottomAE
public import Boltzmann.Molecule.Definition73AllODeletionStateTransport
public import Boltzmann.Molecule.AssociatedReductionResidualContact
public import Boltzmann.HardSphere.Definition53ComposedEdgeVirtualPhaseContact
public import Boltzmann.HardSphere.PenroseMolecules

/-!
# Actual pair-composed edge pre-collisions are overlaps almost everywhere

The independent full-history/contact nullity transfers to the original
physical initial volume through the genuine disjoint bottom coordinates.
The common source layer cancels both actual clock origins. One finite
intersection covers all original atoms and edge pairs before either actual
reduction witness is chosen.

Thus an actual Definition-5.3 edge pre-collision is not at an atom time of
either cluster. Their actual collision correspondences exclude all velocity
discontinuities at that time. The existing exact pair-composed coordinate
readers give a genuine overlap of the original displayed particle pair.
No overlap, time separation, or velocity continuity is a premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
  {rule : Definition51ModifiedEvolutionRule d N epsilon}
  (truncated : Definition53TruncatedPartialDynamicsRealization d N epsilon tau Lambda Gamma rule)
  (molecules : Definition53DisjointMoleculePair N ell)
  (hd : 0 < d) (hepsilon : 0 < epsilon)

include hd hepsilon

private theorem physical_no_contact_at_atom :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (firstWitness : Definition53MoleculeReductionWitness truncated molecules.first initial)
        (secondWitness : Definition53MoleculeReductionWitness truncated molecules.second initial)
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
      hd hepsilon atom firstEdge secondEdge
  have simultaneous := ae_all_iff.mpr fun atom => ae_all_iff.mpr fun firstEdge =>
    ae_all_iff.mpr (each atom firstEdge)
  have physical := ae_definition53DisjointPhysicalInitialBottom_of_ae
    molecules firstOrigin secondOrigin simultaneous
  filter_upwards [physical] with initial good
  intro firstWitness secondWitness atom firstEdge secondEdge
  have firstBoundary := firstWitness.absoluteClockBottomPhases_eq_physicalInitialBottom
  have secondBoundary := secondWitness.absoluteClockBottomPhases_eq_physicalInitialBottom
  rw [firstWitness.realClockOrigin_eq_source] at firstBoundary
  rw [secondWitness.realClockOrigin_eq_source] at secondBoundary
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
theorem ae_definition53EdgePrecollisionAt_ne_cluster_atom_times :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (context : Definition57FixedInteractionContext truncated molecules.first molecules.second initial)
        (firstEdge : molecules.first.data.incidence.Edge)
        (secondEdge : molecules.second.data.incidence.Edge) (time : ℝ≥0),
        Definition53EdgePrecollisionAt context.toDefinition53InteractionContext firstEdge secondEdge time →
        (∀ atom : molecules.first.data.incidence.Atom,
          time ≠ context.firstReduction.reduction.events.eventTime atom) ∧
        (∀ atom : molecules.second.data.incidence.Atom,
          time ≠ context.secondReduction.reduction.events.eventTime atom) := by
  let swapped : Definition53DisjointMoleculePair N ell :=
    ⟨molecules.second, molecules.first, molecules.particleSets_disjoint.symm⟩
  filter_upwards [physical_no_contact_at_atom truncated molecules hd hepsilon,
    physical_no_contact_at_atom truncated swapped hd hepsilon] with initial firstGood secondGood
  intro context firstEdge secondEdge time precollision
  obtain ⟨normal, contact⟩ := definition53EdgePrecollisionAt_precollisional_virtualPhases
    context.toDefinition53InteractionContext firstEdge secondEdge precollision
  have distance := contactAtNormal_dist hepsilon.le contact.1
  constructor
  · intro atom same
    apply firstGood context.firstReduction context.secondReduction atom firstEdge secondEdge
    rw [← same]
    exact (dist_comm _ _).trans distance
  · intro atom same
    apply secondGood context.secondReduction context.firstReduction atom secondEdge firstEdge
    rw [← same]
    exact distance

omit hd hepsilon in
private theorem velocityContinuous_of_no_atom_time
    {initial : Definition51FullConfiguration d N} {molecule : Definition53OneLayerCMolecule N ell}
    (witness : Definition53MoleculeReductionWitness truncated molecule initial)
    (time : ℝ≥0) (inWindow : time ∈ Set.Icc 0 tau)
    (noAtom : ∀ atom : molecule.data.incidence.Atom,
      time ≠ witness.reduction.events.eventTime atom)
    (particle : Fin molecule.data.incidence.lineCount) :
    VelocityContinuousAt (definition53MoleculePartialTrajectory truncated molecule initial) particle time := by
  by_contra discontinuous
  have window : time ∈ Set.Icc 0 (associatedTransportTime molecule.data tau) := by
    simpa only [molecule.associatedTransportTime_eq] using inWindow
  let event : CollisionOccurrenceOn epsilon
      (definition53MoleculePartialTrajectory truncated molecule initial)
      (associatedTransportTime molecule.data tau) :=
    ⟨time, window, witness.reduction.trajectoryAdmissible.collisionLaw window ⟨particle, discontinuous⟩⟩
  obtain ⟨atom, atomEq⟩ := witness.reduction.events.collisionEquiv.surjective event
  have clockEq := congrArg CollisionOccurrenceOn.time atomEq
  exact noAtom atom.1 ((witness.reduction.events.collision_time atom).trans clockEq).symm

/-- The actual displayed pair in every Definition-5.3 edge pre-collision
has a genuine overlap of the SAME composed trajectory, including both
velocity-continuity clauses, at one original physical-input AE set. -/
theorem ae_definition53EdgePrecollisionAt_is_overlap :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (context : Definition57FixedInteractionContext truncated molecules.first molecules.second initial)
        (firstEdge : molecules.first.data.incidence.Edge)
        (secondEdge : molecules.second.data.incidence.Edge) (time : ℝ≥0),
        Definition53EdgePrecollisionAt context.toDefinition53InteractionContext firstEdge secondEdge time →
        ∃ normal : Velocity d,
          OverlapAtPair epsilon
            (definition53ComposedUnionTrajectory truncated
              context.toDefinition53InteractionContext.molecules initial) time
            (context.toDefinition53InteractionContext.molecules.firstEdgeParticle firstEdge)
            (context.toDefinition53InteractionContext.molecules.secondEdgeParticle secondEdge) normal := by
  filter_upwards [ae_definition53EdgePrecollisionAt_ne_cluster_atom_times
    truncated molecules hd hepsilon] with initial separated
  intro context firstEdge secondEdge time precollision
  have noAtoms := separated context firstEdge secondEdge time precollision
  have firstContinuous := velocityContinuous_of_no_atom_time truncated context.firstReduction time
    precollision.1 noAtoms.1 (molecules.first.edgeParticle firstEdge)
  have secondContinuous := velocityContinuous_of_no_atom_time truncated context.secondReduction time
    precollision.1 noAtoms.2 (molecules.second.edgeParticle secondEdge)
  have firstPath : trajectoryVelocity
      (definition53ComposedUnionTrajectory truncated context.toDefinition53InteractionContext.molecules initial)
      (context.toDefinition53InteractionContext.molecules.firstEdgeParticle firstEdge) =
      trajectoryVelocity (definition53MoleculePartialTrajectory truncated molecules.first initial)
        (molecules.first.edgeParticle firstEdge) := by
    funext current
    exact congrArg Boltzmann.velocity (definition53ComposedUnionTrajectory_firstEdgeParticle
      truncated context.toDefinition53InteractionContext.molecules initial current firstEdge)
  have secondPath : trajectoryVelocity
      (definition53ComposedUnionTrajectory truncated context.toDefinition53InteractionContext.molecules initial)
      (context.toDefinition53InteractionContext.molecules.secondEdgeParticle secondEdge) =
      trajectoryVelocity (definition53MoleculePartialTrajectory truncated molecules.second initial)
        (molecules.second.edgeParticle secondEdge) := by
    funext current
    exact congrArg Boltzmann.velocity (definition53ComposedUnionTrajectory_secondEdgeParticle
      truncated context.toDefinition53InteractionContext.molecules initial current secondEdge)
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

end

end Boltzmann.HardSphere
