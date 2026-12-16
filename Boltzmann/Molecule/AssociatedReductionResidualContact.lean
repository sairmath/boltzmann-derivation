module

public import Boltzmann.Molecule.Definition73FixedBottomResidualDirac
public import Boltzmann.Molecule.AssociatedReductionContactConstraints

/-!
# Actual reduction residuals and the collision-only regular fiber

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8, Definition 3.12,
and the original C/O constraints of Definition 7.3, printed pages 27--29
and 64--67. The absolute-clock phases and times of an actual associated
reduction satisfy every original vector/radius residual equation. This
holds for O-atoms too, without asserting strictness at grazing overlaps.

For an actual C-event, the existing local admissibility and collision
right-limit argument supplies strict incoming sign. Simultaneous forward
clock translation and inverse virtual-phase transport preserve that sign.
Thus an actual reduction of an existing C-molecule gives an all-atom regular
state, and its actual bottom fiber of the independent residual-Dirac measure
is exactly Dirac at its original output history.

No physical particle matching, phase alignment, nonzero Jacobian, extra
strictness or measure identity is assumed. The actual reduction retains
its own dimension, positive diameter, positive width and local trajectory
conditions. All bottom ends and original atom times are kept; the empty
C-molecule case is included. This is a forward geometric/C-only result,
not general O regularity or a converse physical realization theorem.
Actual closed layer bands do not yield membership in the strict source D.
No endpoint exclusion, physical-indicator identity or Proposition 7.5
conclusion follows here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory
open scoped InnerProductSpace NNReal

noncomputable section

/-- Strict radial incoming sign is invariant under the same simultaneous
time/virtual-phase origin change used by the actual reduction. -/
theorem definition73IncomingTimes_clockOrigin {d : ℕ}
    (time origin : ℝ) (incoming : PhasePoint d × PhasePoint d) :
    time + origin ∈ definition73IncomingTimes
        ((Kinetic.freeTransport (-origin) incoming.1).1 -
          (Kinetic.freeTransport (-origin) incoming.2).1)
        ((Kinetic.freeTransport (-origin) incoming.1).2 -
          (Kinetic.freeTransport (-origin) incoming.2).2) ↔
      time ∈ definition73IncomingTimes
        (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) := by
  have hseparation :
      (incoming.1.1 + (-origin) • incoming.1.2) -
          (incoming.2.1 + (-origin) • incoming.2.2) +
          (time + origin) • (incoming.1.2 - incoming.2.2) =
        incoming.1.1 - incoming.2.1 + time • (incoming.1.2 - incoming.2.2) := by
    module
  change ⟪incoming.1.2 - incoming.2.2,
      (incoming.1.1 + (-origin) • incoming.1.2) -
        (incoming.2.1 + (-origin) • incoming.2.2) +
        (time + origin) • (incoming.1.2 - incoming.2.2)⟫_ℝ < 0 ↔
    ⟪incoming.1.2 - incoming.2.2,
      incoming.1.1 - incoming.2.1 + time • (incoming.1.2 - incoming.2.2)⟫_ℝ < 0
  rw [hseparation]

namespace AssociatedTopologicalReduction

variable {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
  {gamma : HardSphere.RawTrajectory d N} {tau : ℝ≥0}
  (r : AssociatedTopologicalReduction data epsilon gamma tau)

/-- Every actual C/O atom satisfies the original vector/radius target
equations at its absolute-clock phases and time, including grazing O-events. -/
theorem absoluteClock_localPrintedResidual_eq_zero_radius
    {atom : data.incidence.Atom}
    (presentation : data.incidence.Definition73AtomBranchPresentation atom) :
    definition73PrintedPhaseRadiusCoordinates (data.incidence.atomKind atom) epsilon
        (presentation.incomingPhasePair r.absoluteClockEdgePhase)
        (presentation.outgoingPhasePair r.absoluteClockEdgePhase,
          r.absoluteClockAtomTimes atom) = (0, epsilon) := by
  apply (definition73PrintedPhaseRadiusCoordinates_eq_zero_radius_iff
    (data.incidence.atomKind atom) epsilon
    (presentation.incomingPhasePair r.absoluteClockEdgePhase)
    (presentation.outgoingPhasePair r.absoluteClockEdgePhase,
      r.absoluteClockAtomTimes atom)).mpr
  exact ⟨r.absoluteClockEdgePhase_topPair_eq_serialOutput presentation,
    (r.absoluteClock_separationNorm_and_incomingCoefficient presentation).1⟩

/-- The absolute-clock time of an actual C-atom is strictly incoming.
The local physical collision proves strictness; no O-event claim is made. -/
theorem absoluteClock_incomingTime_of_C
    {atom : data.incidence.Atom}
    (presentation : data.incidence.Definition73AtomBranchPresentation atom)
    (hC : data.incidence.atomKind atom = .C) :
    r.absoluteClockAtomTimes atom ∈ definition73IncomingTimes
      ((presentation.incomingPhasePair r.absoluteClockEdgePhase).1.1 -
        (presentation.incomingPhasePair r.absoluteClockEdgePhase).2.1)
      ((presentation.incomingPhasePair r.absoluteClockEdgePhase).1.2 -
        (presentation.incomingPhasePair r.absoluteClockEdgePhase).2.2) := by
  obtain ⟨omega, _, bridge⟩ := r.exists_collisionContactBridge_localClock presentation hC
  exact (definition73IncomingTimes_clockOrigin (r.events.eventTime atom : ℝ)
    r.realClockOrigin
    (r.localClockEdgePhase (data.incidence.portEdge presentation.bottomFirst),
      r.localClockEdgePhase (data.incidence.portEdge presentation.bottomSecond))).mpr
        bridge.time_mem_definition73IncomingTimes

/-- All actual local residual identities assemble on one shared-edge
history with the actual bottom tuple. This asserts no strictness for O-atoms. -/
theorem absoluteClock_fixedBottomPrintedResidual_eq_zero_radius
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    definition73FixedBottomPrintedResidual r.moleculeWellFormed.linePathWellFormed
        presentations epsilon (definition73BottomEndPhaseRestriction r.absoluteClockEdgePhase)
        (fun atom ↦ (presentations atom).kernelOutputCoordinates
          (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes)) =
      fun _ : data.incidence.Atom ↦ (0, epsilon) := by
  let state : Definition73AllEdgeRealAssociatedVariables d data.incidence :=
    (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes)
  have hdecode := definition73AtomOutputHistoryMeasurableEquiv_reconstruct
    r.moleculeWellFormed.linePathWellFormed presentations state
  funext atom
  change definition73PrintedPhaseRadiusCoordinates (data.incidence.atomKind atom) epsilon
      ((presentations atom).incomingPhasePair
        ((definition73AtomOutputHistoryMeasurableEquiv
          r.moleculeWellFormed.linePathWellFormed presentations).symm
          (definition73BottomEndPhaseRestriction state.1,
            fun current ↦ (presentations current).kernelOutputCoordinates state)).1)
      ((presentations atom).kernelOutputCoordinates state) = (0, epsilon)
  rw [hdecode]
  exact r.absoluteClock_localPrintedResidual_eq_zero_radius (presentations atom)

/-- For the existing C-molecule predicate, every atom of the actual
absolute-clock state is regular. This is not membership in strict time D. -/
theorem absoluteClock_regularContact_of_isCMolecule
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hC : data.incidence.IsCMolecule) :
    ∀ atom : data.incidence.Atom,
      (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes) ∈
        (presentations atom).definition73RegularContactStateSet epsilon := by
  intro atom
  exact ⟨r.absoluteClock_incomingTime_of_C (presentations atom) (hC atom),
    (r.absoluteClock_separationNorm_and_incomingCoefficient (presentations atom)).1,
    r.absoluteClockEdgePhase_topPair_eq_serialOutput (presentations atom)⟩

/-- An actual C-only reduction determines the independent regular fiber
at its literal bottom as Dirac at its actual full output/time history.
There is no assumed fiber equality, mass normalization, or additional
event-existence premise beyond the given actual reduction. -/
theorem absoluteClock_residualDirac_eq_dirac_of_isCMolecule
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hC : data.incidence.IsCMolecule) :
    definition73FixedBottomResidualDiracMeasure r.moleculeWellFormed.linePathWellFormed
        presentations epsilon (definition73BottomEndPhaseRestriction r.absoluteClockEdgePhase) =
      Measure.dirac (fun atom ↦ (presentations atom).kernelOutputCoordinates
        (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes)) := by
  let state : Definition73AllEdgeRealAssociatedVariables d data.incidence :=
    (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes)
  let outputs := fun atom ↦ (presentations atom).kernelOutputCoordinates state
  have hdecode := definition73AtomOutputHistoryMeasurableEquiv_reconstruct
    r.moleculeWellFormed.linePathWellFormed presentations state
  have hregular : ∀ atom : data.incidence.Atom,
      (definition73AtomOutputHistoryMeasurableEquiv
        r.moleculeWellFormed.linePathWellFormed presentations).symm
          (definition73BottomEndPhaseRestriction state.1, outputs) ∈
        (presentations atom).definition73RegularContactStateSet epsilon := by
    rw [show (definition73AtomOutputHistoryMeasurableEquiv
        r.moleculeWellFormed.linePathWellFormed presentations).symm
          (definition73BottomEndPhaseRestriction state.1, outputs) = state from hdecode]
    exact r.absoluteClock_regularContact_of_isCMolecule presentations hC
  have hfiber := (definition73FixedBottomPrintedResidual_eq_zero_radius_iff_regularContact
    r.moleculeWellFormed.linePathWellFormed presentations epsilon
    (definition73BottomEndPhaseRestriction state.1) outputs).mpr hregular
  exact definition73FixedBottomResidualDiracMeasure_eq_dirac_of_residual
    schedule r.moleculeWellFormed.linePathWellFormed presentations epsilon
    (definition73BottomEndPhaseRestriction state.1) outputs hfiber.1 hfiber.2

end AssociatedTopologicalReduction

end

end Boltzmann.Molecule
