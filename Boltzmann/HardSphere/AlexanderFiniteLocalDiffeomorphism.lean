module

public import Boltzmann.HardSphere.AlexanderOriginalFiniteIntervalTransition
public import Boltzmann.HardSphere.AlexanderOriginalIntervalTransitionVolume

/-!
# Actual finite-time local volume-preserving diffeomorphisms

Given only a literal original and two interior real observation times,
finite matching continuation constructs a genuine local diffeomorphism
between their actual quotient values. The whole source has constructed
literal original witnesses. Both smooth directions and actual quotient
volume preservation concern this SAME partial homeomorphism and its
actual source/target comaps.

The observation times may be in either order. Reversing their order
inverts the already constructed actual partial map and uses the same
original witnesses with exchanged observations. It does not reverse an
incoming phase path incorrectly or assume an inverse physical solution.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set MeasureTheory

/-- Arbitrary finite interior observations are linked by a constructed
actual local volume-preserving diffeomorphism. The physical witness,
regularity and measure statements all refer to its exact same map and
carriers; none is supplied as an extra physical hypothesis. -/
theorem OriginalHardSphereTrajectoryOnOpenInterval.exists_finite_local_diffeomorphism
    {d N : ℕ} {ε a b A B : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (hd : 2 ≤ d) (hε : 0 < ε) (hA : A ∈ Ioo a b) (hB : B ∈ Ioo a b) :
    ∃ e : OpenPartialHomeomorph (AlexanderCollisionQuotient d N ε hε)
      (AlexanderCollisionQuotient d N ε hε),
      OriginalIntervalTransition hε A B e ∧
      AlexanderSmoothPartialTransition hε e ∧
      MeasurePreserving e.toHomeomorphSourceTarget
        ((alexanderCollisionQuotientVolume d N hε).comap (Subtype.val : e.source →
          AlexanderCollisionQuotient d N ε hε))
        ((alexanderCollisionQuotientVolume d N hε).comap (Subtype.val : e.target →
          AlexanderCollisionQuotient d N ε hε)) ∧
      original.alexanderCollisionQuotientTrajectory hε ⟨A, hA⟩ ∈ e.source ∧
      e (original.alexanderCollisionQuotientTrajectory hε ⟨A, hA⟩) =
        original.alexanderCollisionQuotientTrajectory hε ⟨B, hB⟩ := by
  rcases le_total A B with forward | backward
  · obtain ⟨e, physical, smooth, source, value⟩ :=
      original.exists_finite_interval_transition hε hA hB forward
    exact ⟨e, physical, smooth, physical.measurePreserving_sourceTarget hd, source, value⟩
  · obtain ⟨e, physical, smooth, source, value⟩ :=
      original.exists_finite_interval_transition hε hB hA backward
    have target : original.alexanderCollisionQuotientTrajectory hε ⟨A, hA⟩ ∈ e.target := by
      rw [← value]
      exact e.map_source source
    refine ⟨e.symm, physical.symm, smooth.symm,
      physical.symm.measurePreserving_sourceTarget hd, target, ?_⟩
    rw [← value]
    exact e.left_inv source

end Boltzmann.HardSphere
