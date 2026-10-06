module

public import Boltzmann.HardSphere.ModifiedDynamics
public import Boltzmann.Molecule.TopologicalReduction

/-!
# Actual collision locality strictly before a history endpoint

Locked source: arXiv:2408.07818v3, Definitions 3.7 and 3.15--3.17,
including Footnote 6, printed pages 27 and 29--30. The incoming-valued
closed history contains a full relative neighborhood of every strictly
earlier time, including time zero when the endpoint is positive. Thus
the actual velocity discontinuities and outgoing collision germ at such
times are determined by that history.

The equivalence below restricts the existing collision-occurrence carrier;
it preserves its literal time and does not replace events by a count or
an arbitrary supplied predicate. The strict endpoint inequality is essential.
No terminal-event locality, maximal-piece reconstruction, reduction oracle,
governing-flow existence or Proposition 7.5 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Filter
open Boltzmann.Molecule
open scoped NNReal

noncomputable section

namespace TrajectoryPrefixEquivalent

variable {d N : ℕ} {gamma delta : RawTrajectory d N} {terminal : ℝ≥0}

/-- A strict-past collision has the same ordered particles, contact normal,
exact discontinuity pair and outgoing law in any two equal closed prefixes.
No admissibility, dimension or diameter hypothesis is needed. -/
theorem collisionAtPair_iff_of_lt
    (hprefix : TrajectoryPrefixEquivalent terminal gamma delta)
    {query : ℝ≥0} (hquery : query < terminal) (epsilon : ℝ)
    (first second : Fin N) (normal : Boltzmann.Velocity d) :
    CollisionAtPair epsilon gamma query first second normal ↔
      CollisionAtPair epsilon delta query first second normal := by
  have hequal : gamma =ᶠ[nhds query] delta := by
    filter_upwards [Iio_mem_nhds hquery] with time htime
    exact (trajectoryPrefixEquivalent_iff.mp hprefix) time (le_of_lt htime)
  have hpoint : gamma query = delta query := hequal.eq_of_nhds
  have hdiscontinuous (particle : Fin N) :
      VelocityDiscontinuousAt gamma particle query ↔
        VelocityDiscontinuousAt delta particle query := by
    unfold VelocityDiscontinuousAt VelocityContinuousAt
    apply not_congr
    apply continuousAt_congr
    exact hequal.mono fun time htime ↦
      congrArg (fun configuration : Boltzmann.Configuration d N ↦
        Boltzmann.velocity (configuration particle)) htime
  have hpair : (fun time ↦ (gamma time first, gamma time second))
      =ᶠ[nhdsWithin query (Set.Ioi query)]
        (fun time ↦ (delta time first, delta time second)) := by
    exact (hequal.filter_mono nhdsWithin_le_nhds).mono fun time htime ↦
      congrArg (fun configuration : Boltzmann.Configuration d N ↦
        (configuration first, configuration second)) htime
  have houtgoing (output : Boltzmann.PhasePoint d × Boltzmann.PhasePoint d) :
      HasOutgoingPhasePairAt gamma first second query output ↔
        HasOutgoingPhasePairAt delta first second query output :=
    tendsto_congr' hpair
  constructor
  · intro collision
    refine ⟨?_, ?_, ?_⟩
    · simpa only [PrecollisionalAt, hpoint] using collision.precollisional
    · refine ⟨collision.discontinuities.distinct,
        (hdiscontinuous first).mp collision.discontinuities.first,
        (hdiscontinuous second).mp collision.discontinuities.second, ?_⟩
      intro particle
      exact (hdiscontinuous particle).symm.trans (collision.discontinuities.only particle)
    · simpa only [hpoint] using (houtgoing _).mp collision.outgoing
  · intro collision
    refine ⟨?_, ?_, ?_⟩
    · simpa only [PrecollisionalAt, hpoint] using collision.precollisional
    · refine ⟨collision.discontinuities.distinct,
        (hdiscontinuous first).mpr collision.discontinuities.first,
        (hdiscontinuous second).mpr collision.discontinuities.second, ?_⟩
      intro particle
      exact (hdiscontinuous particle).trans (collision.discontinuities.only particle)
    · apply (houtgoing _).mpr
      simpa only [hpoint] using collision.outgoing

private theorem collisionAt_iff_of_lt
    (hprefix : TrajectoryPrefixEquivalent terminal gamma delta)
    {query : ℝ≥0} (hquery : query < terminal) (epsilon : ℝ) :
    CollisionAt epsilon gamma query ↔ CollisionAt epsilon delta query := by
  constructor
  · rintro ⟨first, second, normal, collision⟩
    exact ⟨first, second, normal,
      (hprefix.collisionAtPair_iff_of_lt hquery epsilon first second normal).mp collision⟩
  · rintro ⟨first, second, normal, collision⟩
    exact ⟨first, second, normal,
      (hprefix.collisionAtPair_iff_of_lt hquery epsilon first second normal).mpr collision⟩

/-- Equal closed histories give a literal-time equivalence of the actual
collision occurrences strictly before their common endpoint. At endpoint
zero both carriers are empty; no positive-endpoint premise is inserted. -/
def strictCollisionOccurrenceEquiv
    (hprefix : TrajectoryPrefixEquivalent terminal gamma delta) (epsilon : ℝ) :
    {event : CollisionOccurrenceOn epsilon gamma terminal // event.time < terminal} ≃
      {event : CollisionOccurrenceOn epsilon delta terminal // event.time < terminal} where
  toFun event :=
    ⟨⟨event.1.time, event.1.time_mem_window,
      (hprefix.collisionAt_iff_of_lt event.2 epsilon).mp event.1.collisionAt⟩, event.2⟩
  invFun event :=
    ⟨⟨event.1.time, event.1.time_mem_window,
      (hprefix.collisionAt_iff_of_lt event.2 epsilon).mpr event.1.collisionAt⟩, event.2⟩
  left_inv event := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv event := by
    apply Subtype.ext
    apply Subtype.ext
    rfl

/-- The strict-past occurrence equivalence preserves the exact event time. -/
theorem strictCollisionOccurrenceEquiv_time
    (hprefix : TrajectoryPrefixEquivalent terminal gamma delta) (epsilon : ℝ)
    (event : {event : CollisionOccurrenceOn epsilon gamma terminal //
      event.time < terminal}) :
    (hprefix.strictCollisionOccurrenceEquiv epsilon event).1.time = event.1.time :=
  rfl

end TrajectoryPrefixEquivalent

end

end Boltzmann.HardSphere
