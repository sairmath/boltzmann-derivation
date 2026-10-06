module

public import Boltzmann.HardSphere.ExtendedReductionEventCompleteness
public import Boltzmann.Molecule.AssociatedReductionStrictPastFrontierReader
public import Boltzmann.Molecule.Definition73LocalVectorDelta

/-!
# Actual E-frontiers have no unlisted strict affine contact

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 4.1,
Remark 4.2 and Appendix A, printed pages 27--28, 35 and 186--188.
A strict incoming affine radius contact defines the literal normalized
contact vector and the genuine physical pre-collisional condition after
free transport. The exact actual strict-past frontier reader transfers
this fact to the SAME physical trajectory and its actual line labels.

For an E-certified trajectory, such a contact at an unlisted time in
the original reduction window contradicts the proved original C-event
coverage. Neither a no-missed-contact assumption nor a supplied physical
phase alignment is added. This is a necessary actual-frontier constraint,
not a construction or uniqueness theorem for arbitrary gated words.
The query retains its incoming convention; no outgoing lower-endpoint
reader or right-germ assertion is substituted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical Set Boltzmann.HardSphere
open scoped NNReal InnerProductSpace

noncomputable section

/-- Strict affine contact gives the actual physical contact with the
literal Definition-7.3 normal; its unit norm and incoming sign are derived. -/
theorem precollisionalAtNormal_freeTransport_of_strictIncomingContact
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (incoming : PhasePoint d × PhasePoint d) (time : ℝ)
    (strict : time ∈ definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2))
    (radius : ‖incoming.1.1 - incoming.2.1 +
      time • (incoming.1.2 - incoming.2.2)‖ = epsilon) :
    PrecollisionalAtNormal epsilon (Kinetic.freeTransport time incoming.1)
      (Kinetic.freeTransport time incoming.2)
      (definition73ContactNormal epsilon (time, incoming)) := by
  have coefficient : collisionCoefficient incoming.1.2 incoming.2.2
      (definition73ContactNormal epsilon (time, incoming)) < 0 := by
    change ⟪incoming.1.2 - incoming.2.2,
      epsilon⁻¹ • (incoming.1.1 - incoming.2.1 +
        time • (incoming.1.2 - incoming.2.2))⟫_ℝ < 0
    rw [real_inner_smul_right]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr he) strict
  refine ⟨⟨?_, norm_definition73ContactNormal he (time, incoming) radius⟩, coefficient.le⟩
  change (incoming.1.1 + time • incoming.1.2) -
    (incoming.2.1 + time • incoming.2.2) =
      epsilon • definition73ContactNormal epsilon (time, incoming)
  dsimp only [definition73ContactNormal]
  rw [smul_smul, mul_inv_cancel₀ he.ne', one_smul]
  module

namespace AssociatedTopologicalReduction

/-- Strict contact of two DISTINCT original frontier lines at the actual
query yields the genuine ordered physical pre-collision. All phase/clock
identities come from the actual strict-past frontier reader. -/
theorem precollisionalAt_scheduledFrontier_of_strictContact
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {gamma : RawTrajectory d data.incidence.lineCount}
    (r : AssociatedTopologicalReduction data epsilon gamma tau)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (count : ℕ) (hcount : count ≤ data.incidence.atomCount)
    (query : ℝ≥0) (queryIn : query ∈ associatedReductionTimeWindow data tau)
    (cut : ∀ atom, (schedule.indexOf atom).val < count ↔
      (r.events.eventTime atom : ℝ) < (query : ℝ))
    (first second : data.incidence.Line) (different : first ≠ second) :
    let phases := fun line => r.absoluteClockEdgePhase
      (schedule.definition73ScheduledFrontierEdges
        r.moleculeWellFormed.linePathWellFormed presentations count hcount line)
    let incoming := (phases first, phases second)
    let clock := (query : ℝ) + r.realClockOrigin
    clock ∈ definition73IncomingTimes
        (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) →
      ‖incoming.1.1 - incoming.2.1 + clock • (incoming.1.2 - incoming.2.2)‖ = epsilon →
      PrecollisionalAt epsilon gamma query (r.lineParticleEquiv first) (r.lineParticleEquiv second)
        (definition73ContactNormal epsilon (clock, incoming)) := by
  let phase (line : data.incidence.Line) : PhasePoint d := r.absoluteClockEdgePhase
    (schedule.definition73ScheduledFrontierEdges
      r.moleculeWellFormed.linePathWellFormed presentations count hcount line)
  let incoming : PhasePoint d × PhasePoint d := (phase first, phase second)
  let clock : ℝ := (query : ℝ) + r.realClockOrigin
  change clock ∈ definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) →
    ‖incoming.1.1 - incoming.2.1 + clock • (incoming.1.2 - incoming.2.2)‖ = epsilon →
    PrecollisionalAt epsilon gamma query (r.lineParticleEquiv first) (r.lineParticleEquiv second)
      (definition73ContactNormal epsilon (clock, incoming))
  intro strict radius
  have physical : PrecollisionalAtNormal epsilon
      (Kinetic.freeTransport clock incoming.1) (Kinetic.freeTransport clock incoming.2)
      (definition73ContactNormal epsilon (clock, incoming)) :=
    precollisionalAtNormal_freeTransport_of_strictIncomingContact
      r.epsilon_pos incoming clock strict radius
  have firstReader : gamma query (r.lineParticleEquiv first) =
      Kinetic.freeTransport clock incoming.1 :=
    r.physicalQuery_eq_freeTransport_scheduledFrontier
      schedule presentations count hcount query queryIn cut first
  have secondReader : gamma query (r.lineParticleEquiv second) =
      Kinetic.freeTransport clock incoming.2 :=
    r.physicalQuery_eq_freeTransport_scheduledFrontier
      schedule presentations count hcount query queryIn cut second
  refine ⟨fun equal => different (r.lineParticleEquiv.injective equal), ?_⟩
  exact (congrArg₂ (fun left right : PhasePoint d =>
    PrecollisionalAtNormal epsilon left right (definition73ContactNormal epsilon (clock, incoming)))
    firstReader secondReader).mpr physical

end AssociatedTopologicalReduction

end

end Boltzmann.Molecule

namespace Boltzmann.HardSphere.ExtendedDynamicsCertificate

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-- In an actual E-reduction, no DISTINCT original frontier pair has a
strict incoming affine radius contact at an unlisted physical query.
The event-coverage contradiction is proved, not assumed as a new gate. -/
theorem associatedReduction_no_strictContact_at_unlisted_frontier
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {z0 : Configuration d data.incidence.lineCount}
    (certificate : ExtendedDynamicsCertificate epsilon z0)
    (r : AssociatedTopologicalReduction data epsilon certificate.trajectory tau)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (count : ℕ) (hcount : count ≤ data.incidence.atomCount)
    (query : ℝ≥0) (queryIn : query ∈ associatedReductionTimeWindow data tau)
    (cut : ∀ atom, (schedule.indexOf atom).val < count ↔
      (r.events.eventTime atom : ℝ) < (query : ℝ))
    (unlisted : ∀ atom : data.incidence.Atom, r.events.eventTime atom ≠ query)
    (first second : data.incidence.Line) (different : first ≠ second) :
    let phases := fun line => r.absoluteClockEdgePhase
      (schedule.definition73ScheduledFrontierEdges
        r.moleculeWellFormed.linePathWellFormed presentations count hcount line)
    let incoming := (phases first, phases second)
    let clock := (query : ℝ) + r.realClockOrigin
    ¬ (clock ∈ definition73IncomingTimes
        (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) ∧
      ‖incoming.1.1 - incoming.2.1 + clock • (incoming.1.2 - incoming.2.2)‖ = epsilon) := by
  dsimp only
  rintro ⟨strict, radius⟩
  exact certificate.associatedReduction_not_precollisional_of_no_eventTime r queryIn unlisted
    (r.lineParticleEquiv first) (r.lineParticleEquiv second) _
    (r.precollisionalAt_scheduledFrontier_of_strictContact schedule presentations
      count hcount query queryIn cut first second different strict radius)

end

end Boltzmann.HardSphere.ExtendedDynamicsCertificate
