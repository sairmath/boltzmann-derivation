import Boltzmann.HardSphere.ExtendedSeparationCounterexample

/-!
# The finite-collision-only obstruction to Remark 4.2

The exact existing E-certificate permits a binary collision simultaneous
with another pair's outward contact. Finite collision counts alone therefore
do not prove the non-strict, all-starting-times assertion. The witness below
has dimension two, positive diameter, three original labels, non-overlapping
initial data and just one actual collision.

These results refute the universal certificate statement. They do not
refute an almost-everywhere statement after a suitable singular set has
been excluded. No exceptional-set theorem is assumed here.
-/

namespace Boltzmann.HardSphere

open scoped NNReal

noncomputable section

/-- A genuine E-certificate is regular on every closed bounded horizon and
starts in the original non-strict domain, but neither separation persistence
nor the original domain invariant holds. -/
theorem exists_regular_extendedCertificate_not_preserved :
    ∃ (z0 : Boltzmann.Configuration 2 3)
      (certificate : ExtendedDynamicsCertificate 1 z0),
      Boltzmann.Nonoverlap 1 z0 ∧
      (∀ T : ℝ≥0, RegularTrajectoryOn 1 certificate.trajectory T) ∧
      ¬ ExtendedSeparationPreserved certificate ∧
      ¬ Boltzmann.Nonoverlap 1 (certificate.trajectory 1) := by
  refine ⟨extendedSeparationCounterexampleInitial,
    extendedSeparationCounterexampleCertificate,
    extendedSeparationCounterexample_initial_nonoverlap, ?_,
    extendedSeparationCounterexample_not_preserved,
    extendedSeparationCounterexample_not_nonoverlap_one⟩
  intro T
  exact ⟨extendedSeparationCounterexample_admissible,
    extendedSeparationCounterexample_finiteCollisions T⟩

/-- The proposed finite-horizon theorem with the original non-strict
Euclidean inequalities is false, already at diameter one in dimension two.
The closed starting endpoint in this counterexample is the actual initial
state, not an outgoing germ. -/
theorem not_extendedSeparation_from_finite_horizon :
    ¬ (∀ (z0 : Boltzmann.Configuration 2 3)
      (certificate : ExtendedDynamicsCertificate 1 z0)
      (T : ℝ≥0),
      (collisionTimesUpTo 1 certificate.trajectory T).Finite →
      ∀ (i j : Fin 3), i ≠ j → ∀ (s t : ℝ≥0), s ≤ t → t ≤ T →
      1 ≤ dist (Boltzmann.position (certificate.trajectory s i))
        (Boltzmann.position (certificate.trajectory s j)) →
      1 ≤ dist (Boltzmann.position (certificate.trajectory t i))
        (Boltzmann.position (certificate.trajectory t j))) := by
  intro universal
  apply extendedSeparationCounterexample_not_preserved
  intro i j hij s t hst hsep
  exact universal extendedSeparationCounterexampleInitial
    extendedSeparationCounterexampleCertificate t
    (extendedSeparationCounterexample_finiteCollisions t)
    i j hij s t hst le_rfl hsep

end

end Boltzmann.HardSphere
