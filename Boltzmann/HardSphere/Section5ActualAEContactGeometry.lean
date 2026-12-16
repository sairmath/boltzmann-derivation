module

public import Boltzmann.Molecule.IndependentRegularStateAtomContactNullity
public import Boltzmann.HardSphere.Definition53DisjointPhysicalInitialBottomAE
public import Boltzmann.Molecule.Definition73AllODeletionStateTransport
public import Boltzmann.Molecule.AssociatedReductionResidualContact
public import Boltzmann.HardSphere.Section5TopologicalInteractionTimeRigidity
public import Boltzmann.Molecule.IndependentRegularStateFixedTimeContact
public import Boltzmann.HardSphere.PenroseMolecules

/-!
# Actual selected AE edge contacts are interior overlaps with original clocks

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
The common proof uses the selected AE subset trajectories and genuine
body witnesses. The original stronger-event interfaces are retained below. No legacy total dynamics realization is a parameter. Original
closed-window contacts are proved interior using fixed-clock nullity;
the input event itself is not strengthened or redefined.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (Lambda Gamma : ℕ) (tau : ℝ≥0) (molecules : Definition53DisjointMoleculePair N ell)

private theorem contact_virtual_phases {initial : Definition51FullConfiguration d N}
    (context : EdgeContext hd positive Lambda Gamma tau molecules initial)
    (firstEdge : molecules.first.data.incidence.Edge)
    (secondEdge : molecules.second.data.incidence.Edge) {time : ℝ≥0}
    (contact : EdgePrecollisionAt context firstEdge secondEdge time) :
    Precollisional epsilon
      (Kinetic.freeTransport (time : ℝ) (context.firstReduction.reduction.localClockEdgePhase firstEdge))
      (Kinetic.freeTransport (time : ℝ) (context.secondReduction.reduction.localClockEdgePhase secondEdge)) := by
  have pairContact := contact.2.2.2
  rw [Definition53DisjointMoleculePair.edgeParticlePair,
    particlePairPrecollisionalAt_distinctParticlePair_iff] at pairContact
  obtain ⟨normal, _, phases⟩ := pairContact
  have firstRead := (context.firstEdgePiece firstEdge).eq_freeTransport_virtualPhase contact.2.1
  have secondRead := (context.secondEdgePiece secondEdge).eq_freeTransport_virtualPhase contact.2.2.1
  have firstParticle := context.firstReduction.particleLines firstEdge
  have secondParticle := context.secondReduction.particleLines secondEdge
  change (context.firstEdgePiece firstEdge).particle = _ at firstParticle
  change (context.secondEdgePiece secondEdge).particle = _ at secondParticle
  rw [firstParticle] at firstRead
  rw [secondParticle] at secondRead
  refine ⟨normal, ?_⟩
  rw [composedUnionTrajectory_firstEdgeParticle, composedUnionTrajectory_secondEdgeParticle,
    firstRead, secondRead] at phases
  exact phases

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
theorem ae_edgePrecollisionAt_ne_cluster_atom_times :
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
  filter_upwards [physical_no_contact_at_atom hd positive Lambda Gamma tau molecules,
    physical_no_contact_at_atom hd positive Lambda Gamma tau swapped] with initial firstGood secondGood
  intro context firstEdge secondEdge time precollision
  obtain ⟨normal, contact⟩ := contact_virtual_phases hd positive Lambda Gamma tau molecules
    context firstEdge secondEdge precollision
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
theorem ae_edgePrecollisionAt_is_overlap :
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
  filter_upwards [ae_edgePrecollisionAt_ne_cluster_atom_times
    hd positive Lambda Gamma tau molecules] with initial separated
  intro context firstEdge secondEdge time precollision
  have noAtoms := separated context firstEdge secondEdge time precollision
  have firstContinuous := velocityContinuous_of_no_atom_time hd positive Lambda Gamma tau context.firstReduction time
    precollision.1 noAtoms.1 (molecules.first.edgeParticle firstEdge)
  have secondContinuous := velocityContinuous_of_no_atom_time hd positive Lambda Gamma tau context.secondReduction time
    precollision.1 noAtoms.2 (molecules.second.edgeParticle secondEdge)
  have firstPath : trajectoryVelocity
      (composedUnionTrajectory hd positive Lambda Gamma molecules initial)
      (molecules.firstEdgeParticle firstEdge) =
      trajectoryVelocity (moleculePartialTrajectory hd positive Lambda Gamma molecules.first initial)
        (molecules.first.edgeParticle firstEdge) := by
    funext current
    exact congrArg Boltzmann.velocity (composedUnionTrajectory_firstEdgeParticle
      (hd := hd) (positive := positive) (Lambda := Lambda) (Gamma := Gamma)
      (molecules := molecules) (initial := initial) current firstEdge)
  have secondPath : trajectoryVelocity
      (composedUnionTrajectory hd positive Lambda Gamma molecules initial)
      (molecules.secondEdgeParticle secondEdge) =
      trajectoryVelocity (moleculePartialTrajectory hd positive Lambda Gamma molecules.second initial)
        (molecules.second.edgeParticle secondEdge) := by
    funext current
    exact congrArg Boltzmann.velocity (composedUnionTrajectory_secondEdgeParticle
      (hd := hd) (positive := positive) (Lambda := Lambda) (Gamma := Gamma)
      (molecules := molecules) (initial := initial) current secondEdge)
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
theorem ae_edgePrecollisionAt_mem_Ioo :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (context : EdgeContext hd positive Lambda Gamma tau molecules initial)
        (firstEdge : molecules.first.data.incidence.Edge)
        (secondEdge : molecules.second.data.incidence.Edge) (time : ℝ≥0),
        EdgePrecollisionAt context firstEdge secondEdge time →
        time ∈ Set.Ioo 0 tau := by
  filter_upwards [physical_no_contact_at_fixed_time hd positive Lambda Gamma tau molecules 0,
    physical_no_contact_at_fixed_time hd positive Lambda Gamma tau molecules tau] with initial atZero atEnd
  intro context firstEdge secondEdge time precollision
  obtain ⟨normal, contact⟩ := contact_virtual_phases hd positive Lambda Gamma tau molecules
    context firstEdge secondEdge precollision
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


end

end Boltzmann.HardSphere.Section5ActualAE.Topological

namespace Boltzmann.HardSphere.Section5ActualAE

open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (Lambda Gamma : ℕ) (tau : ℝ≥0) (molecules : Definition53DisjointMoleculePair N ell)

/-- The retained stronger-event interface consumes the body proof. -/
theorem ae_edgePrecollisionAt_ne_cluster_atom_times :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (context : EdgeContext hd positive Lambda Gamma tau molecules initial)
        (firstEdge : molecules.first.data.incidence.Edge)
        (secondEdge : molecules.second.data.incidence.Edge) (time : ℝ≥0),
        EdgePrecollisionAt context firstEdge secondEdge time →
        (∀ atom : molecules.first.data.incidence.Atom,
          time ≠ context.firstReduction.reduction.events.eventTime atom) ∧
        (∀ atom : molecules.second.data.incidence.Atom,
          time ≠ context.secondReduction.reduction.events.eventTime atom) := by
  filter_upwards [Topological.ae_edgePrecollisionAt_ne_cluster_atom_times hd positive Lambda Gamma tau molecules]
    with initial good
  intro context firstEdge secondEdge time contact
  exact good ⟨context.firstReduction.toTopological, context.secondReduction.toTopological⟩
    firstEdge secondEdge time contact

/-- The retained stronger-event interface consumes the body proof. -/
theorem ae_edgePrecollisionAt_is_overlap :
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
  filter_upwards [Topological.ae_edgePrecollisionAt_is_overlap hd positive Lambda Gamma tau molecules]
    with initial good
  intro context firstEdge secondEdge time contact
  exact good ⟨context.firstReduction.toTopological, context.secondReduction.toTopological⟩
    firstEdge secondEdge time contact

/-- The retained stronger-event interface consumes the body proof. -/
theorem ae_edgePrecollisionAt_mem_Ioo :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (context : EdgeContext hd positive Lambda Gamma tau molecules initial)
        (firstEdge : molecules.first.data.incidence.Edge)
        (secondEdge : molecules.second.data.incidence.Edge) (time : ℝ≥0),
        EdgePrecollisionAt context firstEdge secondEdge time →
        time ∈ Set.Ioo 0 tau := by
  filter_upwards [Topological.ae_edgePrecollisionAt_mem_Ioo hd positive Lambda Gamma tau molecules]
    with initial good
  intro context firstEdge secondEdge time contact
  exact good ⟨context.firstReduction.toTopological, context.secondReduction.toTopological⟩
    firstEdge secondEdge time contact

end
end Boltzmann.HardSphere.Section5ActualAE
