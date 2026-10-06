module

public import Boltzmann.HardSphere.ProfileFiniteFlightFragment
public import Boltzmann.HardSphere.ActualTrajectorySpeed

/-!
# Regularity and actual positive speed on exact profile fragments

Locked source: arXiv:2408.07818v3, Definition 3.7 and the COMPLETE
Appendix A proof of Proposition 4.5(6), printed pages 27 and 187--188.
The terminal time of an exact closed profile fragment is not assumed
either smaller or larger than the original observation horizon.

For ANY supplied terminal with the proved exact event-set equality,
every actual collision up to that terminal already lies in the original
finite horizon: those before the profile's first time are bounded by an
actual original fiber event; those in the fragment belong to that same
original fiber. This derives regularity up to the terminal, rather than
assuming it from discreteness or from an ordering of the two horizons.

The actual finite-history speed theorem then applies on the entire
derived regular horizon. A genuine indexed collision forces strictly
positive ORIGINAL initial speed. The final existence theorem keeps the
SAME terminal, original closed fiber, cell and event clocks constructed
by the existing fragment theorem. Zero, query and transition-cut events
are retained. No billiard record, extra event, two-sided initial table
germ, positive-speed premise or BFK collision bound is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ExtendedDynamicsCertificate

open Set
open scoped NNReal

noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N} {horizon : ℝ≥0}

/-- ANY terminal with this exact actual-event identity has a genuinely
finite complete history. No ordering of terminal and horizon is assumed,
and no separation-persistence premise is needed for this implication. -/
theorem regularTrajectoryOn_of_exact_profile_fragment
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory horizon)
    (profile : Finset (DistinctParticlePair N))
    (nonempty : 0 < (certificate.collisionTimeProfileFiber regular profile).card)
    {terminal : ℝ≥0}
    (exactEvents :
      {time | time ∈ Icc (certificate.separatedProfileFirstTime profile) terminal ∧
        Boltzmann.HardSphere.CollisionAt epsilon certificate.trajectory time} =
          (certificate.collisionTimeProfileFiber regular profile : Set ℝ≥0)) :
    RegularTrajectoryOn epsilon certificate.trajectory terminal := by
  let index : Fin (certificate.collisionTimeProfileFiber regular profile).card := ⟨0, nonempty⟩
  have event := certificate.collisionTimeProfileFiberTime_spec regular profile index
  have startBound : certificate.separatedProfileFirstTime profile ≤ horizon :=
    (certificate.separatedProfileFirstTime_le_of_mem event.2).trans event.1.2
  refine ⟨certificate.admissible, regular.collisionTimesFinite.subset ?_⟩
  rintro time ⟨collision, timeBound⟩
  refine ⟨collision, ?_⟩
  by_cases before : time < certificate.separatedProfileFirstTime profile
  · exact before.le.trans startBound
  · have member : time ∈
        {time | time ∈ Icc (certificate.separatedProfileFirstTime profile) terminal ∧
          Boltzmann.HardSphere.CollisionAt epsilon certificate.trajectory time} :=
      ⟨⟨le_of_not_gt before, timeBound⟩, collision⟩
    rw [exactEvents] at member
    exact ((certificate.mem_collisionTimeProfileFiber regular profile time).mp member).1.2

/-- The SAME arbitrary exact terminal supports actual speed conservation
throughout its whole horizon. Positivity comes from a true original fiber
event, not an imposed initial kinetic condition. -/
theorem speed_of_exact_profile_fragment
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory horizon)
    (profile : Finset (DistinctParticlePair N))
    (nonempty : 0 < (certificate.collisionTimeProfileFiber regular profile).card)
    {terminal : ℝ≥0}
    (exactEvents :
      {time | time ∈ Icc (certificate.separatedProfileFirstTime profile) terminal ∧
        Boltzmann.HardSphere.CollisionAt epsilon certificate.trajectory time} =
          (certificate.collisionTimeProfileFiber regular profile : Set ℝ≥0)) :
    0 < ‖configurationEuclideanVelocity initial‖ ∧
      ∀ time : ℝ≥0, time ≤ terminal →
        ‖configurationEuclideanVelocity (certificate.trajectory time)‖ =
          ‖configurationEuclideanVelocity initial‖ := by
  have terminalRegular := certificate.regularTrajectoryOn_of_exact_profile_fragment
    regular profile nonempty exactEvents
  let index : Fin (certificate.collisionTimeProfileFiber regular profile).card := ⟨0, nonempty⟩
  have event := certificate.collisionTimeProfileFiberTime_spec regular profile index
  obtain ⟨first, second, normal, collision⟩ := event.1.1
  refine ⟨certificate.initialEuclideanSpeed_pos_of_collisionAtPair
    regular event.1.2 collision, ?_⟩
  intro time withinTerminal
  exact certificate.norm_configurationEuclideanVelocity_eq_initial_of_regularTrajectoryOn
    terminalRegular withinTerminal

/-- Construct a genuine exact same-profile fragment WITH its derived
regular horizon and common positive original-initial Euclidean speed.
The terminal and all original incoming endpoint events are unchanged. -/
theorem exists_exact_closed_profile_fragment_with_speed
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory horizon)
    (preserved : ExtendedSeparationPreserved certificate)
    (profile : Finset (DistinctParticlePair N))
    (nonempty : 0 < (certificate.collisionTimeProfileFiber regular profile).card) :
    ∃ terminal : ℝ≥0,
      (∀ index, certificate.collisionTimeProfileFiberTime regular profile index < terminal) ∧
      (∀ time ∈ Icc (certificate.separatedProfileFirstTime profile) terminal,
        certificate.separatedPairProfile time = profile) ∧
      {time | time ∈ Icc (certificate.separatedProfileFirstTime profile) terminal ∧
        Boltzmann.HardSphere.CollisionAt epsilon certificate.trajectory time} =
          (certificate.collisionTimeProfileFiber regular profile : Set ℝ≥0) ∧
      RegularTrajectoryOn epsilon certificate.trajectory terminal ∧
      0 < ‖configurationEuclideanVelocity initial‖ ∧
      (∀ time : ℝ≥0, time ≤ terminal →
        ‖configurationEuclideanVelocity (certificate.trajectory time)‖ =
          ‖configurationEuclideanVelocity initial‖) := by
  obtain ⟨terminal, eventsBefore, sameProfile, exactEvents⟩ :=
    certificate.exists_exact_closed_profile_fragment regular preserved profile nonempty
  have terminalRegular := certificate.regularTrajectoryOn_of_exact_profile_fragment
    regular profile nonempty exactEvents
  have speed := certificate.speed_of_exact_profile_fragment regular profile nonempty exactEvents
  exact ⟨terminal, eventsBefore, sameProfile, exactEvents, terminalRegular, speed.1, speed.2⟩

end

end Boltzmann.HardSphere.ExtendedDynamicsCertificate
