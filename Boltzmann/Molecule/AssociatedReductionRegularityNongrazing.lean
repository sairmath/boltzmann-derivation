module

public import Boltzmann.Molecule.AssociatedReductionResidualContact
public import Boltzmann.HardSphere.CollisionQuotient

/-!
# Actual overlap nongrazing and all-atom regularity

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and the original
C/O factors of Definition 7.3 and Proposition 7.5, printed pages 27--29
and 64--67. An actual overlap permits zero incoming coefficient. The only
additional condition here is nonzero physical contact-normal velocity at
each selected original O-event, evaluated on its actual represented
bottom-port particles. No virtual-phase alignment or normal is supplied.

The existing physical scalar is independent of the ordering of the pair.
Its nonzero condition, together with actual nonpositive pre-collision,
gives the strict local physical bridge and then absolute-clock incoming
sign. This condition on O-events is exactly equivalent to regularity at
every original atom: actual C-events already have strict incoming sign.
The independent residual fiber is consequently Dirac at the actual history.

All original shared edges, bottom ends and real atom times are retained.
This is a pointwise conditional geometric result, not a grazing-null
theorem, a strict time-domain conclusion, a prescribed-dynamics indicator
identity, or an identification of an unrestricted physical measure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Boltzmann.HardSphere
open scoped InnerProductSpace NNReal

noncomputable section

namespace AssociatedTopologicalReduction

variable {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
  {gamma : RawTrajectory d N} {tau : ℝ≥0}
  (r : AssociatedTopologicalReduction data epsilon gamma tau)

/-- Absolute affine incoming sign is exactly the physical contact-normal
velocity sign at the actual local event and its represented particles. -/
theorem absoluteClock_incomingTime_iff_contactNormalVelocityScalar_neg
    {atom : data.incidence.Atom}
    (presentation : data.incidence.Definition73AtomBranchPresentation atom) :
    r.absoluteClockAtomTimes atom ∈ definition73IncomingTimes
        ((presentation.incomingPhasePair r.absoluteClockEdgePhase).1.1 -
          (presentation.incomingPhasePair r.absoluteClockEdgePhase).2.1)
        ((presentation.incomingPhasePair r.absoluteClockEdgePhase).1.2 -
          (presentation.incomingPhasePair r.absoluteClockEdgePhase).2.2) ↔
      contactNormalVelocityScalar (gamma (r.events.eventTime atom))
        (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf
          (data.incidence.portEdge presentation.bottomFirst))).1.particle
        (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf
          (data.incidence.portEdge presentation.bottomSecond))).1.particle < 0 := by
  have hfirst := r.eq_freeTransport_absoluteClockEdgePhase_of_bottom_incidence
    (RawIncidence.edgeAtAtomOnBottom_portEdge presentation.bottomFirst_mem)
  have hsecond := r.eq_freeTransport_absoluteClockEdgePhase_of_bottom_incidence
    (RawIncidence.edgeAtAtomOnBottom_portEdge presentation.bottomSecond_mem)
  rw [contactNormalVelocityScalar, hfirst, hsecond]
  let incoming := presentation.incomingPhasePair r.absoluteClockEdgePhase
  let time := r.absoluteClockAtomTimes atom
  change ⟪incoming.1.2 - incoming.2.2,
      incoming.1.1 - incoming.2.1 + time • (incoming.1.2 - incoming.2.2)⟫_ℝ < 0 ↔
    ⟪incoming.1.2 - incoming.2.2,
      (incoming.1.1 + time • incoming.1.2) -
        (incoming.2.1 + time • incoming.2.2)⟫_ℝ < 0
  rw [show (incoming.1.1 + time • incoming.1.2) -
      (incoming.2.1 + time • incoming.2.2) =
      incoming.1.1 - incoming.2.1 + time • (incoming.1.2 - incoming.2.2) by module]

/-- Nongrazing at the actual O-pair constructs the existing strict physical
bridge, with both phase readers derived, and preserves it under the clock change. -/
theorem absoluteClock_incomingTime_of_O_of_nongrazing
    {atom : data.incidence.Atom}
    (presentation : data.incidence.Definition73AtomBranchPresentation atom)
    (hO : data.incidence.atomKind atom = .O)
    (hnongrazing : contactNormalVelocityScalar (gamma (r.events.eventTime atom))
      (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf
        (data.incidence.portEdge presentation.bottomFirst))).1.particle
      (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf
        (data.incidence.portEdge presentation.bottomSecond))).1.particle ≠ 0) :
    r.absoluteClockAtomTimes atom ∈ definition73IncomingTimes
      ((presentation.incomingPhasePair r.absoluteClockEdgePhase).1.1 -
        (presentation.incomingPhasePair r.absoluteClockEdgePhase).2.1)
      ((presentation.incomingPhasePair r.absoluteClockEdgePhase).1.2 -
        (presentation.incomingPhasePair r.absoluteClockEdgePhase).2.2) := by
  obtain ⟨omega, hoverlap⟩ :=
    r.exists_overlapAtPair_incomingPieceParticles presentation hO
  have hcoefficient :=
    (contactNormalVelocityScalar_eq_zero_iff_collisionCoefficient_eq_zero
      r.epsilon_pos (gamma (r.events.eventTime atom)) _ _ omega
      hoverlap.precollisional.2.1).not.mp hnongrazing
  have hstrict := lt_of_le_of_ne hoverlap.precollisional.2.2 hcoefficient
  have bridge := Definition715PhysicalAffineContactBridge.ofOverlapAtPair_of_strict
    (z := (r.localClockEdgePhase (data.incidence.portEdge presentation.bottomFirst),
      r.localClockEdgePhase (data.incidence.portEdge presentation.bottomSecond)))
    r.epsilon_pos hoverlap hstrict
    (r.eq_freeTransport_localClockEdgePhase_of_bottom_incidence
      (RawIncidence.edgeAtAtomOnBottom_portEdge presentation.bottomFirst_mem))
    (r.eq_freeTransport_localClockEdgePhase_of_bottom_incidence
      (RawIncidence.edgeAtAtomOnBottom_portEdge presentation.bottomSecond_mem))
  exact (definition73IncomingTimes_clockOrigin (r.events.eventTime atom : ℝ)
    r.realClockOrigin
    (r.localClockEdgePhase (data.incidence.portEdge presentation.bottomFirst),
      r.localClockEdgePhase (data.incidence.portEdge presentation.bottomSecond))).mpr
        bridge.time_mem_definition73IncomingTimes

/-- For an actual general C/O reduction, all-atom regularity is equivalent
to physical nongrazing at precisely its selected original O-events. -/
theorem absoluteClock_regularContact_iff_overlap_nongrazing
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    (∀ atom : data.incidence.Atom,
      (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes) ∈
        (presentations atom).definition73RegularContactStateSet epsilon) ↔
      ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .O →
        contactNormalVelocityScalar (gamma (r.events.eventTime atom))
          (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf
            (data.incidence.portEdge (presentations atom).bottomFirst))).1.particle
          (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf
            (data.incidence.portEdge (presentations atom).bottomSecond))).1.particle ≠ 0 := by
  constructor
  · intro hregular atom _
    exact ne_of_lt
      ((r.absoluteClock_incomingTime_iff_contactNormalVelocityScalar_neg
        (presentations atom)).mp (hregular atom).1)
  · intro hnongrazing atom
    refine ⟨?_, (r.absoluteClock_separationNorm_and_incomingCoefficient
      (presentations atom)).1,
      r.absoluteClockEdgePhase_topPair_eq_serialOutput (presentations atom)⟩
    cases hkind : data.incidence.atomKind atom with
    | C => exact r.absoluteClock_incomingTime_of_C (presentations atom) hkind
    | O =>
        exact r.absoluteClock_incomingTime_of_O_of_nongrazing
          (presentations atom) hkind (hnongrazing atom hkind)

/-- The independent strict residual measure at the actual bottom tuple is
Dirac at the actual complete output history when its physical O-events are
nongrazing. No grazing-null or physical-indicator conclusion is asserted. -/
theorem absoluteClock_residualDirac_eq_dirac_of_overlap_nongrazing
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hnongrazing : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .O →
      contactNormalVelocityScalar (gamma (r.events.eventTime atom))
        (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf
          (data.incidence.portEdge (presentations atom).bottomFirst))).1.particle
        (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf
          (data.incidence.portEdge (presentations atom).bottomSecond))).1.particle ≠ 0) :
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
    exact (r.absoluteClock_regularContact_iff_overlap_nongrazing presentations).mpr hnongrazing
  have hfiber := (definition73FixedBottomPrintedResidual_eq_zero_radius_iff_regularContact
    r.moleculeWellFormed.linePathWellFormed presentations epsilon
    (definition73BottomEndPhaseRestriction state.1) outputs).mpr hregular
  exact definition73FixedBottomResidualDiracMeasure_eq_dirac_of_residual
    schedule r.moleculeWellFormed.linePathWellFormed presentations epsilon
    (definition73BottomEndPhaseRestriction state.1) outputs hfiber.1 hfiber.2

end AssociatedTopologicalReduction

end

end Boltzmann.Molecule
