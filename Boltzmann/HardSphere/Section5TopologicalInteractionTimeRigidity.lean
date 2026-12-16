module

public import Boltzmann.HardSphere.Section5TopologicalInteractions
public import Boltzmann.Molecule.IndependentRegularStateEdgeVelocities
public import Boltzmann.HardSphere.Definition53DisjointPhysicalInitialBottomAE
public import Boltzmann.Molecule.AssociatedReductionResidualContact
public import Boltzmann.Molecule.Proposition104NoTwoOvSegments

/-!
# Actual AE edge-contact time rigidity

The molecule pair is fixed before one original-full-input AE quantifier.
All actual reduction witnesses and their original edges are quantified
after it. Their complete bottom phases are the genuine physical chart,
so independent-bottom genericity separates their edge velocities.
The contact-time consequences retain the original non-strict incoming
condition, closed window and complete edge-piece carriers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal

noncomputable section

private theorem affine_contact_time_unique
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    {first second : Boltzmann.PhasePoint d} {firstTime secondTime : ℝ≥0}
    (firstContact : Precollisional epsilon
      (Kinetic.freeTransport (firstTime : ℝ) first)
      (Kinetic.freeTransport (firstTime : ℝ) second))
    (secondContact : Precollisional epsilon
      (Kinetic.freeTransport (secondTime : ℝ) first)
      (Kinetic.freeTransport (secondTime : ℝ) second))
    (different : Boltzmann.velocity first ≠ Boltzmann.velocity second) :
    firstTime = secondTime := by
  by_contra unequal
  apply different
  obtain ⟨firstNormal, firstNormalContact⟩ := firstContact
  obtain ⟨secondNormal, secondNormalContact⟩ := secondContact
  rcases lt_or_gt_of_ne unequal with earlier | later
  · exact relativeVelocity_eq_zero_of_two_affine_contacts hd positive
      (by exact_mod_cast earlier : (firstTime : ℝ) < (secondTime : ℝ))
      firstNormalContact.1 secondNormalContact
  · exact relativeVelocity_eq_zero_of_two_affine_contacts hd positive
      (by exact_mod_cast later : (secondTime : ℝ) < (firstTime : ℝ))
      secondNormalContact.1 firstNormalContact

/-- For a fixed disjoint molecule pair, one original full-input conull
set works for all actual reduction witnesses and every original edge pair. -/
theorem ae_disjointWitnesses_all_edge_virtualVelocities_ne
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0)
    (molecules : Definition53DisjointMoleculePair N ell) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (firstWitness : ActualMoleculeWitness hd positive Lambda Gamma tau molecules.first initial)
        (secondWitness : ActualMoleculeWitness hd positive Lambda Gamma tau molecules.second initial)
        (firstEdge : molecules.first.data.incidence.Edge)
        (secondEdge : molecules.second.data.incidence.Edge),
        Boltzmann.velocity
            (firstWitness.reduction.segmentPieceEquiv
              (molecules.first.data.incidence.maximalOvSegmentOf firstEdge)).1.virtualPhase ≠
          Boltzmann.velocity
            (secondWitness.reduction.segmentPieceEquiv
              (molecules.second.data.incidence.maximalOvSegmentOf secondEdge)).1.virtualPhase := by
  let firstSchedule := molecules.first.wellFormed.parentAcyclic.definition73AtomLinearization
  let secondSchedule := molecules.second.wellFormed.parentAcyclic.definition73AtomLinearization
  let firstPresentations := molecules.first.wellFormed.definition73AtomBranchPresentationFamily
  let secondPresentations := molecules.second.wellFormed.definition73AtomBranchPresentationFamily
  let firstOrigin : ℝ := ((molecules.first.data.layers.bounds.ellLo : ℝ) - 1) * (tau : ℝ)
  let secondOrigin : ℝ := ((molecules.second.data.layers.bounds.ellLo : ℝ) - 1) * (tau : ℝ)
  have bottomGood := ae_definition73IndependentRegularStates_all_edge_velocities_ne
    firstSchedule secondSchedule
    molecules.first.wellFormed.linePathWellFormed
    molecules.second.wellFormed.linePathWellFormed
    firstPresentations secondPresentations (by omega : 0 < d)
    (epsilon := epsilon) positive
  have physicalGood := ae_definition53DisjointPhysicalInitialBottom_of_ae
    molecules firstOrigin secondOrigin bottomGood
  filter_upwards [physicalGood] with initial good
  intro firstWitness secondWitness firstEdge secondEdge
  have firstBoundary := actualWitness_bottomPhases_eq hd positive firstWitness
  have secondBoundary := actualWitness_bottomPhases_eq hd positive secondWitness
  have different := good
    (firstWitness.reduction.absoluteClockEdgePhase, firstWitness.reduction.absoluteClockAtomTimes)
    (secondWitness.reduction.absoluteClockEdgePhase, secondWitness.reduction.absoluteClockAtomTimes)
    firstBoundary secondBoundary
    (firstWitness.reduction.absoluteClock_regularContact_of_isCMolecule
      firstPresentations molecules.first.isCMolecule)
    (secondWitness.reduction.absoluteClock_regularContact_of_isCMolecule
      secondPresentations molecules.second.isCMolecule)
    firstEdge secondEdge
  simpa only [AssociatedTopologicalReduction.absoluteClockEdgePhase,
    AssociatedTopologicalReduction.localClockEdgePhase, Boltzmann.velocity,
    Kinetic.freeTransport_velocity] using different

variable {d N ell : ℕ} {hd : 2 ≤ d} {epsilon : ℝ} {positive : 0 < epsilon}
  {Lambda Gamma : ℕ} {tau : ℝ≥0} {molecules : Definition53DisjointMoleculePair N ell}
  {initial : Definition51FullConfiguration d N}

private theorem firstEdgeComposedPhase_eq_freeTransport_virtualPhase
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

private theorem secondEdgeComposedPhase_eq_freeTransport_virtualPhase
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

private theorem edgePrecollisionAt_precollisional_virtualPhases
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
  rw [← firstEdgeComposedPhase_eq_freeTransport_virtualPhase context firstEdge firstMember,
    ← secondEdgeComposedPhase_eq_freeTransport_virtualPhase context secondEdge secondMember]
  exact precollision

/-- The exact original contact predicate at the same time is independent
of both actual reduction-witness choices, including both complete carriers. -/
theorem edgePrecollisionAt_context_iff
    (context context' : EdgeContext hd positive Lambda Gamma tau molecules initial)
    (firstEdge : molecules.first.data.incidence.Edge)
    (secondEdge : molecules.second.data.incidence.Edge) (time : ℝ≥0) :
    EdgePrecollisionAt context firstEdge secondEdge time ↔
      EdgePrecollisionAt context' firstEdge secondEdge time := by
  have first : context.firstEdgePiece firstEdge = context'.firstEdgePiece firstEdge :=
    congrArg Subtype.val
      (definition53Reduction_edgePiece_eq molecules.first.wellFormed
        context.firstReduction.particleLines context'.firstReduction.particleLines firstEdge)
  have second : context.secondEdgePiece secondEdge = context'.secondEdgePiece secondEdge :=
    congrArg Subtype.val
      (definition53Reduction_edgePiece_eq molecules.second.wellFormed
        context.secondReduction.particleLines context'.secondReduction.particleLines secondEdge)
  unfold EdgePrecollisionAt
  rw [first, second]

/-- On one full-input conull set, any two contact times of the same
original edge pair agree, even when their actual reduction witnesses differ.
Neither contact is required to be a first contact. -/
theorem ae_edgePrecollisionAt_time_unique
    (hd : 2 ≤ d) (positive : 0 < epsilon) (Lambda Gamma : ℕ) (tau : ℝ≥0)
    (molecules : Definition53DisjointMoleculePair N ell) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (context context' : EdgeContext hd positive Lambda Gamma tau molecules initial)
        (firstEdge : molecules.first.data.incidence.Edge)
        (secondEdge : molecules.second.data.incidence.Edge)
        (firstTime secondTime : ℝ≥0),
        EdgePrecollisionAt context firstEdge secondEdge firstTime →
        EdgePrecollisionAt context' firstEdge secondEdge secondTime →
        firstTime = secondTime := by
  filter_upwards [ae_disjointWitnesses_all_edge_virtualVelocities_ne
    hd positive Lambda Gamma tau molecules] with initial different
  intro context context' firstEdge secondEdge firstTime secondTime firstContact secondContact
  have sameContextContact :=
    (edgePrecollisionAt_context_iff context context' firstEdge secondEdge secondTime).mpr
      secondContact
  exact affine_contact_time_unique hd positive
    (edgePrecollisionAt_precollisional_virtualPhases context firstEdge secondEdge firstContact)
    (edgePrecollisionAt_precollisional_virtualPhases context firstEdge secondEdge sameContextContact)
    (different context.firstReduction context.secondReduction firstEdge secondEdge)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
