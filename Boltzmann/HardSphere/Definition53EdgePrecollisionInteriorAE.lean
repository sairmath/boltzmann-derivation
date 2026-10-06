module

public import Boltzmann.Molecule.IndependentRegularStateFixedTimeContact
public import Boltzmann.HardSphere.Definition53EdgePrecollisionOverlapAE

/-!
# Actual edge pre-collisions avoid the closed-window endpoints

Independent fixed-clock contact nullity pulls back through the genuine
physical bottom coordinates. Both endpoint clocks are fixed before the
physical AE quantifier, which precedes all actual reduction witnesses.
Every actual edge pre-collision therefore lies in the original OPEN window.
The original event times are unchanged; no endpoint restriction is assumed.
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

private theorem physical_no_contact_at_fixed_time (time : ℝ≥0) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (firstWitness : Definition53MoleculeReductionWitness truncated molecules.first initial)
        (secondWitness : Definition53MoleculeReductionWitness truncated molecules.second initial)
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
      hd hepsilon ((time : ℝ) + firstOrigin) firstEdge secondEdge
  have simultaneous := ae_all_iff.mpr fun firstEdge => ae_all_iff.mpr (each firstEdge)
  have physical := ae_definition53DisjointPhysicalInitialBottom_of_ae
    molecules firstOrigin secondOrigin simultaneous
  filter_upwards [physical] with initial good
  intro firstWitness secondWitness firstEdge secondEdge
  have firstBoundary := firstWitness.absoluteClockBottomPhases_eq_physicalInitialBottom
  have secondBoundary := secondWitness.absoluteClockBottomPhases_eq_physicalInitialBottom
  rw [firstWitness.realClockOrigin_eq_source] at firstBoundary
  rw [secondWitness.realClockOrigin_eq_source] at secondBoundary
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
    firstWitness.realClockOrigin_eq_source.symm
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
theorem ae_definition53EdgePrecollisionAt_mem_Ioo :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (context : Definition57FixedInteractionContext truncated molecules.first molecules.second initial)
        (firstEdge : molecules.first.data.incidence.Edge)
        (secondEdge : molecules.second.data.incidence.Edge) (time : ℝ≥0),
        Definition53EdgePrecollisionAt context.toDefinition53InteractionContext firstEdge secondEdge time →
        time ∈ Set.Ioo 0 tau := by
  filter_upwards [physical_no_contact_at_fixed_time truncated molecules hd hepsilon 0,
    physical_no_contact_at_fixed_time truncated molecules hd hepsilon tau] with initial atZero atEnd
  intro context firstEdge secondEdge time precollision
  obtain ⟨normal, contact⟩ := definition53EdgePrecollisionAt_precollisional_virtualPhases
    context.toDefinition53InteractionContext firstEdge secondEdge precollision
  have distance := (dist_comm _ _).trans (contactAtNormal_dist hepsilon.le contact.1)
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

end Boltzmann.HardSphere
