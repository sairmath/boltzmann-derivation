module

public import Boltzmann.HardSphere.AlexanderRealTimeBFK
public import Boltzmann.HardSphere.AlexanderCompletedMeasure

/-!
# Source-level Euclidean Alexander/BFK flow conclusion

This module collects the proved external finite equal-sphere Euclidean
conclusions. The actual all-real-time phase maps form a group, preserve
completed nonoverlap Lebesgue volume, and give almost every initial state
its unique literal original trajectory. Actual collision times on the
whole real line obey the single BFK bound, with nonsimultaneity proved
almost everywhere rather than assumed in this existence theorem.

Every ingredient is constructed in the imported proofs. No physical
trajectory, inverse, local-finiteness, Jacobian or measure-preservation
certificate is an input. The stationary null fallback is not asserted to
be a physical trajectory. This is the finite equal-mass equal-radius
R^d specialization, not reflecting-wall, unequal-mass or infinite-system
scope, and it makes no collision-quotient topological claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory Set

/-- The same actual real-time representative, without replacing its values,
preserves completed nonoverlap Lebesgue volume. Both completed measurable
spaces are explicit; raw Borel measurability is not asserted. -/
theorem measurePreserving_alexanderOriginalRealTimeFlow_completed
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (t : ℝ) :
    @MeasurePreserving
      (NullMeasurableSpace (Boltzmann.Configuration d N)
        (volume.restrict (Boltzmann.nonoverlapSet d N ε)))
      (NullMeasurableSpace (Boltzmann.Configuration d N)
        (volume.restrict (Boltzmann.nonoverlapSet d N ε)))
      (NullMeasurableSpace.instMeasurableSpace
        (μ := volume.restrict (Boltzmann.nonoverlapSet d N ε)))
      (NullMeasurableSpace.instMeasurableSpace
        (μ := volume.restrict (Boltzmann.nonoverlapSet d N ε)))
      (alexanderOriginalRealTimeFlow hε t)
      (volume.restrict (Boltzmann.nonoverlapSet d N ε)).completion
      (volume.restrict (Boltzmann.nonoverlapSet d N ε)).completion := by
  obtain ⟨measurable, preserves⟩ := aemeasurable_map_alexanderOriginalRealTimeFlow (N := N) hd hε t
  exact measurePreserving_completed_of_aemeasurable_map_eq measurable preserves

/-- There exists an actual all-real-time equal-sphere Euclidean flow with
the exact group law, completed physical-volume preservation, and almost
everywhere unique original trajectories with the whole-real-line BFK
collision bound. The only hypotheses are `2 ≤ d` and `0 < ε`; no initial
trajectory or imported Alexander/BFK assertion is an assumption. -/
theorem alexanderBFK_euclidean_realTimeFlow_exists
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) :
    let μ : Measure (Boltzmann.Configuration d N) :=
      volume.restrict (Boltzmann.nonoverlapSet d N ε)
    ∃ F : ℝ → Boltzmann.Configuration d N → Boltzmann.Configuration d N,
      (∀ Z, F 0 Z = Z) ∧
      (∀ s t Z, F (s + t) Z = F t (F s Z)) ∧
      (∀ t, @MeasurePreserving
        (NullMeasurableSpace (Boltzmann.Configuration d N) μ)
        (NullMeasurableSpace (Boltzmann.Configuration d N) μ)
        (NullMeasurableSpace.instMeasurableSpace (μ := μ))
        (NullMeasurableSpace.instMeasurableSpace (μ := μ))
        (F t) μ.completion μ.completion) ∧
      (∀ᵐ Z ∂μ,
        RealTimeOriginalHardSphereTrajectory ε (fun t => F t Z) ∧
        RealTimeNoSimultaneousCollisions ε (fun t => F t Z) ∧
        (realTimeOriginalCollisionTimes ε (fun t => F t Z)).Finite ∧
        ((realTimeOriginalCollisionTimes ε (fun t => F t Z)).ncard : ℝ) ≤ bFKCollisionBound N ∧
        ∀ Γ : ℝ → Boltzmann.Configuration d N,
          RealTimeOriginalHardSphereTrajectory ε Γ → Γ 0 = Z → Γ = (fun t => F t Z)) := by
  refine ⟨alexanderOriginalRealTimeFlow hε, alexanderOriginalRealTimeFlow_zero hε,
    alexanderOriginalRealTimeFlow_add hε,
    measurePreserving_alexanderOriginalRealTimeFlow_completed hd hε, ?_⟩
  filter_upwards [alexanderOriginalRealTimeFlow_original_ae (N := N) hd hε,
    alexanderOriginalRealTimeFlow_noSimultaneousCollisions_ae (N := N) hd hε,
    alexanderOriginalRealTimeFlow_collisionBound_bFK_ae (N := N) hd hε]
    with Z original noSimultaneous bound
  refine ⟨original, noSimultaneous, bound.1, bound.2, ?_⟩
  intro Γ candidate initial
  exact candidate.trajectory_eq_of_eq_at original hε 0
    (initial.trans (alexanderOriginalRealTimeFlow_zero hε Z).symm)

end Boltzmann.HardSphere
