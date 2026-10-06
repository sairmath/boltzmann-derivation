module

public import Boltzmann.Statistical.ContactBoundary
public import Boltzmann.HardSphere.Trajectory

/-!
# One initial null set excludes zero-time collisions on every trajectory

Locked source: arXiv:2408.07818v3, Definition 3.7(2), Remark 4.2
and Appendix A, printed pages 27--28, 35 and 186--188.
The existing exact contact-boundary theorem gives one ordinary physical
initial full-volume set with no radius equality on any particle pair.
Every trajectory starting there has no collision at time zero, because
the literal collision predicate already contains that contact equation.

This conclusion is uniform over ALL raw trajectories after the AE
quantifier; it assumes neither trajectory existence, selection,
measurability nor an Alexander field. It concerns ONLY time zero, where
the state is the actual initial configuration. It is not a null set
excluding collisions at every time, and it does not replace the closed
hard-sphere domain by a strict pointwise domain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Set

noncomputable section

/-- Positive-radius contact is absent simultaneously on all initial
particle pairs almost everywhere in the complete physical volume. -/
theorem ae_initialConfiguration_noContact
    {d N : ℕ} {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ initial : Configuration d N ∂volume,
      ∀ first second : Fin N,
        dist (Boltzmann.position (initial first))
          (Boltzmann.position (initial second)) ≠ epsilon := by
  rw [ae_all_iff]
  intro first
  rw [ae_all_iff]
  intro second
  exact measure_eq_zero_iff_ae_notMem.mp
    (Statistical.configurationContactSet_volume_zero (d := d) he first second)

/-- ONE physical initial full-volume set excludes time-zero collisions
of EVERY raw trajectory with that actual initial configuration. -/
theorem ae_allTrajectories_noInitialCollision
    {d N : ℕ} {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ initial : Configuration d N ∂volume,
      ∀ gamma : RawTrajectory d N, gamma 0 = initial →
        ¬ CollisionAt epsilon gamma 0 := by
  filter_upwards [ae_initialConfiguration_noContact (d := d) (N := N) he]
    with initial noContact
  intro gamma initialEq collision
  obtain ⟨first, second, normal, pairCollision⟩ := collision
  have contact := contactAtNormal_dist he.le pairCollision.precollisional.2.1
  rw [initialEq] at contact
  exact noContact first second contact

end

end Boltzmann.HardSphere
