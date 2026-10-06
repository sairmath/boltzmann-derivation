module

public import Boltzmann.HardSphere.AlexanderOneCollisionInverse
public import Boltzmann.HardSphere.AlexanderExceptionalSet

/-!
# The actual velocity reversal preserves configuration volume

Velocity reversal changes only the Euclidean velocity coordinates. Its
volume law follows from coordinatewise negation, not from a claimed
time-reversal symmetry of an already constructed hard-sphere flow. The
literal nonoverlap carrier is fixed because positions are unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory

/-- Actual reversal of all particle velocities preserves full phase volume. -/
theorem measurePreserving_reverseConfigurationVelocities (d N : ℕ) :
    MeasurePreserving (reverseConfigurationVelocities (d := d) (N := N))
      volume volume := by
  exact volume_preserving_pi fun _ : Fin N =>
    (MeasurePreserving.id (volume : Measure (Boltzmann.Position d))).prod
      (Measure.measurePreserving_neg (volume : Measure (Boltzmann.Velocity d)))

/-- Reversal fixes the literal nonoverlap carrier pointwise in positions. -/
theorem preimage_nonoverlapSet_reverseConfigurationVelocities
    (d N : ℕ) (ε : ℝ) :
    reverseConfigurationVelocities ⁻¹' Boltzmann.nonoverlapSet d N ε =
      Boltzmann.nonoverlapSet d N ε := by
  rfl

/-- Velocity reversal also preserves the exact nonoverlap-restricted volume. -/
theorem measurePreserving_reverseConfigurationVelocities_nonoverlap
    (d N : ℕ) (ε : ℝ) :
    MeasurePreserving (reverseConfigurationVelocities (d := d) (N := N))
      (volume.restrict (Boltzmann.nonoverlapSet d N ε))
      (volume.restrict (Boltzmann.nonoverlapSet d N ε)) := by
  simpa only [preimage_nonoverlapSet_reverseConfigurationVelocities] using
    (measurePreserving_reverseConfigurationVelocities d N).restrict_preimage
      (Boltzmann.measurableSet_nonoverlapSet d N ε)

/-- A null set of physical initial states remains null after actual velocity
reversal. This does not assert any reversed trajectory exists. -/
theorem volume_reverseConfigurationVelocities_preimage_inter_nonoverlap_of_null
    {d N : ℕ} (ε : ℝ) {s : Set (Boltzmann.Configuration d N)}
    (hs : (volume.restrict (Boltzmann.nonoverlapSet d N ε)) s = 0) :
    (volume.restrict (Boltzmann.nonoverlapSet d N ε))
      (reverseConfigurationVelocities ⁻¹' s) = 0 :=
  (measurePreserving_reverseConfigurationVelocities_nonoverlap d N ε).quasiMeasurePreserving.preimage_null hs

end Boltzmann.HardSphere
