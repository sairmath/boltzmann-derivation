module

public import Boltzmann.HardSphere.Section5ComposedTrajectoryAdmissibility
public import Boltzmann.HardSphere.PrescribedCollisionEventGraph
public import Boltzmann.Molecule.StrictPrefixCollisionLocality

/-!
# Actual event-set regularity from the supplied semantic reduction context

Locked source: arXiv:2408.07818v3, Definitions 3.7, 3.17, 4.3 and 5.3.
The existing truncated realization supplies semantic reduction soundness
for every admissible prefix. Applying it at `T + 1` controls all actual
velocity events up to `T`, while retaining their strict-past outgoing germ.
Finite bounded event sections imply closedness of the full event set.

This discharges the discrete-union premise of actual composed-trajectory
admissibility. Time-disjointness remains explicit. No semantic oracle is
constructed, and no common good set, AE statement, unconditional interaction
context, equation (5.15), Proposition 3.25 or chapter closure is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Filter
open scoped NNReal

noncomputable section

private theorem composedCertificate_eventSections_finite
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    {initial : Boltzmann.Configuration d N}
    (context : SemanticallyCertifiedDefinition43TruncationContext
      d N epsilon tau Lambda Gamma)
    (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
    (T : ℝ≥0) :
    (velocityDiscontinuityTimes certificate.trajectory ∩ Set.Iic T).Finite := by
  classical
  have hTU : T < T + 1 := lt_add_of_pos_right T zero_lt_one
  have collisionTransfer
      (gamma : RawTrajectory d N)
      (history_eq : restrictTrajectory gamma (T + 1) =
        (certificate.history (T + 1)).1)
      {time : ℝ≥0}
      (hjump : time ∈ velocityDiscontinuityTimes certificate.trajectory)
      (htime : time ≤ T) :
      CollisionAt epsilon gamma time := by
    have hprefix :
        TrajectoryPrefixEquivalent (T + 1) certificate.trajectory gamma := by
      simpa only [TrajectoryPrefixEquivalent,
        ModifiedDynamicsCertificate.history_val] using history_eq.symm
    obtain ⟨first, second, normal, collision⟩ :=
      certificate.admissible.collisionLaw hjump
    exact ⟨first, second, normal,
      (hprefix.collisionAtPair_iff_of_lt
        (lt_of_le_of_lt htime hTU) epsilon first second normal).mp collision⟩
  let oracle := context.toDefinition43TruncationContext.reductionOracle
  obtain ⟨witness⟩ := context.reduction_semantically_sound
    (T + 1) (certificate.history (T + 1))
    (oracle.selected (T + 1) (certificate.history (T + 1)))
    (oracle.selected_reduces (T + 1) (certificate.history (T + 1)))
  generalize oracle.selected (T + 1) (certificate.history (T + 1)) = view at witness
  cases witness with
  | zeroLayer gamma _admissible history_eq reduction =>
      refine (Set.finite_empty : (∅ : Set ℝ≥0).Finite).subset ?_
      rintro time ⟨hjump, htime⟩
      exact (reduction.not_collisionOccurrence
        ⟨time, ⟨⟨zero_le, htime.trans hTU.le⟩,
          collisionTransfer gamma history_eq hjump htime⟩⟩).elim
  | positiveLayers view gamma _admissible history_eq reduction _labels =>
      letI := reduction.collisionEventFintype
      refine (Set.finite_range
        (fun event : CollisionOccurrenceOn epsilon gamma (T + 1) =>
          event.time)).subset ?_
      rintro time ⟨hjump, htime⟩
      exact ⟨⟨time, ⟨⟨zero_le, htime.trans hTU.le⟩,
        collisionTransfer gamma history_eq hjump htime⟩⟩, rfl⟩

private theorem composedEventSet_isClosed_of_finite_sections
    (events : Set ℝ≥0)
    (finite : ∀ T : ℝ≥0, (events ∩ Set.Iic T).Finite) :
    IsClosed events := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro time htime
  have outside : time ∉ events ∩ Set.Iic (time + 1) :=
    fun inside => htime inside.1
  filter_upwards [(finite (time + 1)).isClosed.compl_mem_nhds outside,
    Iio_mem_nhds (lt_add_of_pos_right time zero_lt_one)] with query hquery hbefore
  have hle : query ≤ time + 1 := le_of_lt hbefore
  exact fun event => hquery ⟨event, hle⟩

/-- The original selected subset certificate has a closed full-axis event
set, using the semantic reduction context already supplied by `truncated`. -/
theorem definition53PartialDynamics_discontinuityTimes_isClosed
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (lambda : Definition51ParticleSubset N)
    (z0 : Definition51FullConfiguration d N) :
    IsClosed (velocityDiscontinuityTimes
      (definition51PartialDynamicsCertificate truncated.partialDynamics lambda
        (definition51RestrictConfiguration lambda z0)).trajectory) := by
  apply composedEventSet_isClosed_of_finite_sections
  intro T
  exact composedCertificate_eventSections_finite (truncated.truncationContext lambda)
    (definition51PartialDynamicsCertificate truncated.partialDynamics lambda
      (definition51RestrictConfiguration lambda z0)) T

/-- Full-axis admissibility of the actual composition with only event-time
disjointness supplied separately; union discreteness is derived internally. -/
theorem definition53ComposedUnionTrajectory_admissible_of_disjoint_event_times
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (molecules : Definition53DisjointMoleculePair N ell)
    (z0 : Definition51FullConfiguration d N) :
    let first := definition51PartialDynamicsCertificate
      truncated.partialDynamics molecules.first.particleSet
      (definition51RestrictConfiguration molecules.first.particleSet z0)
    let second := definition51PartialDynamicsCertificate
      truncated.partialDynamics molecules.second.particleSet
      (definition51RestrictConfiguration molecules.second.particleSet z0)
    Disjoint (velocityDiscontinuityTimes first.trajectory)
      (velocityDiscontinuityTimes second.trajectory) →
    AdmissibleTrajectory epsilon
      (definition53ComposedUnionTrajectory truncated molecules z0) := by
  dsimp only
  intro hdisjoint
  apply definition53ComposedUnionTrajectory_admissible_of_disjoint_discontinuities
    truncated molecules z0 hdisjoint
  exact (definition51PartialDynamicsCertificate truncated.partialDynamics
      molecules.first.particleSet
      (definition51RestrictConfiguration molecules.first.particleSet z0)).admissible.discontinuityTimesDiscrete.union
    (definition51PartialDynamicsCertificate truncated.partialDynamics
      molecules.second.particleSet
      (definition51RestrictConfiguration molecules.second.particleSet z0)).admissible.discontinuityTimesDiscrete
    (definition53PartialDynamics_discontinuityTimes_isClosed
      truncated molecules.first.particleSet z0)
    (definition53PartialDynamics_discontinuityTimes_isClosed
      truncated molecules.second.particleSet z0)

end

end Boltzmann.HardSphere
