module

public import Boltzmann.Molecule.IndependentRegularStateEdgeVelocities
public import Boltzmann.HardSphere.Definition53PhysicalInitialBottomCoordinates
public import Boltzmann.HardSphere.Definition53DisjointPhysicalInitialBottomAE
public import Boltzmann.Molecule.Definition73AllODeletionStateTransport
public import Boltzmann.Molecule.AssociatedReductionResidualContact

/-!
# Genuine independent Definition-5.3 edge velocities at almost every initial point

Fix TWO original one-layer C-molecules with disjoint actual physical
particle sets, together with the original truncated partial-dynamics family.
The schedules and branch presentations are constructed from their existing
well-formedness. Both absolute clock origins are fixed by the SOURCE layer
metadata and width, before the initial-volume exceptional set is selected.

The proved product-bottom genericity transfers through the genuine disjoint
physical-coordinate chart. Only AFTER that one original initial-volume AE
quantifier are both arbitrary actual Definition-5.3 reduction witnesses
introduced. Their complete bottom tuples agree with the physical chart by
the existing particle-line and initial-condition proof. Actual C-reduction
regularity supplies the hypotheses of the state theorem, rather than being
assumed. Inverse free transport leaves velocity unchanged, so the conclusion
concerns the SAME actual maximal edge pieces and their LOCAL virtual phases.

No measurable witness selection, bottom-alignment premise, assumed phase
absolute continuity, local velocity inequality, composed admissibility or
identification with dynamics on the union occurs. The molecule pair is fixed
before AE; no uncountable intersection over molecule presentations is made.
This theorem does not itself assert order-factor identification or (5.59).

Source: Definitions 3.7--3.8, 5.1(3), 5.3 and 7.3, Remark 5.4 and the local
calculation (7.15) of the locked arXiv:2408.07818v3 paper.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-- For a FIXED genuine disjoint molecule pair, almost every ORIGINAL full
physical initial configuration works for BOTH arbitrary actual reduction
witnesses and ALL original edge pairs. The velocities belong to those
witnesses' exact represented maximal pieces, not substituted trajectories. -/
theorem ae_definition53DisjointReductionWitnesses_all_edge_virtualVelocities_ne
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (molecules : Definition53DisjointMoleculePair N ell)
    (hd : 0 < d) (hepsilon : 0 < epsilon) :
    ∀ᵐ z0 : Definition51FullConfiguration d N ∂volume,
      ∀ (firstWitness : Definition53MoleculeReductionWitness truncated molecules.first z0)
        (secondWitness : Definition53MoleculeReductionWitness truncated molecules.second z0)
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
    firstPresentations secondPresentations hd (epsilon := epsilon) hepsilon
  have physicalGood := ae_definition53DisjointPhysicalInitialBottom_of_ae
    molecules firstOrigin secondOrigin bottomGood
  filter_upwards [physicalGood] with z0 good
  intro firstWitness secondWitness firstEdge secondEdge
  have firstBoundary := firstWitness.absoluteClockBottomPhases_eq_physicalInitialBottom
  have secondBoundary := secondWitness.absoluteClockBottomPhases_eq_physicalInitialBottom
  rw [firstWitness.realClockOrigin_eq_source] at firstBoundary
  rw [secondWitness.realClockOrigin_eq_source] at secondBoundary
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

end

end Boltzmann.HardSphere
