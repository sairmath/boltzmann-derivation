module

public import Boltzmann.HardSphere.AlexanderOriginalFlowNullity
public import Boltzmann.HardSphere.AlexanderVelocityReversalMeasure

/-!
# Actual forward trajectories for a prospective reverse endpoint

The explicit candidate below is R composed with the actual forward map
composed with R, where R reverses velocities. It is not called an inverse:
the reversed-trajectory comparison is still a separate theorem. The
already proved null pullbacks of the actual original flow, together with
the elementary volume law of R, show that almost every physical target
supplies both actual forward trajectories needed for that comparison.
Neither measurability of the original flow nor backward existence is an
input. The observation time is fixed outside every AE quantifier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory Set
open scoped NNReal

/-- The explicit velocity-reversed forward endpoint. Its inverse property
is not assumed by this definition and is not asserted in this module. -/
def alexanderOriginalReverseCandidate {d N : ℕ} (ε : ℝ) (T : ℝ≥0)
    (Y : Boltzmann.Configuration d N) : Boltzmann.Configuration d N :=
  reverseConfigurationVelocities
    (alexanderOriginalFlow ε T (reverseConfigurationVelocities Y))

/-- The prospective reverse map is exactly the identity at time zero,
using the already proved zero-time law and actual reversal involution. -/
theorem alexanderOriginalReverseCandidate_zero {d N : ℕ} (ε : ℝ)
    (Y : Boltzmann.Configuration d N) :
    alexanderOriginalReverseCandidate ε 0 Y = Y := by
  rw [alexanderOriginalReverseCandidate, alexanderOriginalFlow_zero]
  exact reverseConfigurationVelocities_involutive d N Y

/-- Every ambient null target has a null preimage under the explicit
reverse candidate inside the actual nonoverlap measure. This uses only
proved outer-measure null pullbacks; the original flow is not silently
treated as measurable or measure preserving. -/
theorem measure_preimage_alexanderOriginalReverseCandidate_of_null
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (T : ℝ≥0)
    {bad : Set (Boltzmann.Configuration d N)} (bad_null : volume bad = 0) :
    (volume.restrict (Boltzmann.nonoverlapSet d N ε))
      (alexanderOriginalReverseCandidate ε T ⁻¹' bad) = 0 := by
  have reversedNull : volume (reverseConfigurationVelocities ⁻¹' bad) = 0 :=
    (measurePreserving_reverseConfigurationVelocities d N).quasiMeasurePreserving.preimage_null
      bad_null
  have forwardNull := measure_preimage_alexanderOriginalFlow_of_null hd hε T reversedNull
  exact (measurePreserving_reverseConfigurationVelocities_nonoverlap d N ε).quasiMeasurePreserving
    |>.preimage_null forwardNull

/-- An actual original path from the reversed seed ensures nonoverlap
of the candidate endpoint. Reversal fixes positions, and the actual
forward trajectory already stays in the literal nonoverlap carrier. -/
theorem alexanderOriginalReverseCandidate_nonoverlap_of_reverse_exists
    {d N : ℕ} {ε : ℝ} {Y : Boltzmann.Configuration d N}
    (existsReverse : OriginalDynamicsExistsAt ε (reverseConfigurationVelocities Y))
    (T : ℝ≥0) :
    Boltzmann.Nonoverlap ε (alexanderOriginalReverseCandidate ε T Y) :=
  (alexanderOriginalTrajectory_spec existsReverse).remainsNonoverlapping T

/-- At every fixed observation time, almost every physical target yields
the two genuine forward source trajectories used in reverse comparison.
Both the target and the observed reversed trajectory are contact-free;
the candidate initial point is outside the explicit dynamical bad set.
There is no supplied backward path, preimage, branch selector or flow
measurability premise. The conclusion does not yet identify the candidate's
forward image with the target. -/
theorem alexanderOriginalReverseCandidate_data_ae
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (T : ℝ≥0) :
    ∀ᵐ Y : Boltzmann.Configuration d N ∂volume.restrict (Boltzmann.nonoverlapSet d N ε),
      Boltzmann.Nonoverlap ε Y ∧
      alexanderOriginalReverseCandidate ε T Y ∉ alexanderDynamicalExceptionalSet d N ε ∧
      Y ∉ configurationContactBoundary d N ε ∧
      alexanderOriginalFlow ε T (reverseConfigurationVelocities Y) ∉
        configurationContactBoundary d N ε ∧
      OriginalHardSphereTrajectory ε (reverseConfigurationVelocities Y)
        (alexanderOriginalTrajectory ε (reverseConfigurationVelocities Y)) ∧
      OriginalHardSphereTrajectory ε (alexanderOriginalReverseCandidate ε T Y)
        (alexanderOriginalTrajectory ε (alexanderOriginalReverseCandidate ε T Y)) := by
  have regular : ∀ᵐ Y : Boltzmann.Configuration d N
      ∂volume.restrict (Boltzmann.nonoverlapSet d N ε),
      Y ∉ alexanderDynamicalExceptionalSet d N ε :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp
      (volume_alexanderDynamicalExceptionalSet (d := d) (N := N) hε))
  have reversedRegular :=
    (measurePreserving_reverseConfigurationVelocities_nonoverlap d N ε).quasiMeasurePreserving.ae
      regular
  have candidateRegular := measure_eq_zero_iff_ae_notMem.mp
    (measure_preimage_alexanderOriginalReverseCandidate_of_null hd hε T
      (volume_alexanderDynamicalExceptionalSet (d := d) (N := N) hε))
  have noContact : ∀ᵐ Y : Boltzmann.Configuration d N
      ∂volume.restrict (Boltzmann.nonoverlapSet d N ε),
      Y ∉ configurationContactBoundary d N ε :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp
      (volume_configurationContactBoundary (d := d) (N := N) hε))
  have observedNoContact := measure_eq_zero_iff_ae_notMem.mp
    (measure_preimage_alexanderOriginalFlow_of_null hd hε T
      (volume_configurationContactBoundary (d := d) (N := N) hε))
  have reversedObservedNoContact :=
    (measurePreserving_reverseConfigurationVelocities_nonoverlap d N ε).quasiMeasurePreserving.ae
      observedNoContact
  filter_upwards [ae_restrict_mem (Boltzmann.measurableSet_nonoverlapSet d N ε),
    reversedRegular, candidateRegular, noContact, reversedObservedNoContact]
    with Y nonoverlap reversedRegular candidateRegular noContact observedNoContact
  have existsReverse : OriginalDynamicsExistsAt ε (reverseConfigurationVelocities Y) :=
    (originalHardSphereTrajectory_existsUnique_of_notMem_exceptional hd hε
      (reverseConfigurationVelocities Y) reversedRegular nonoverlap).exists
  have existsCandidate : OriginalDynamicsExistsAt ε (alexanderOriginalReverseCandidate ε T Y) :=
    (originalHardSphereTrajectory_existsUnique_of_notMem_exceptional hd hε
      (alexanderOriginalReverseCandidate ε T Y) candidateRegular
      (alexanderOriginalReverseCandidate_nonoverlap_of_reverse_exists existsReverse T)).exists
  exact ⟨nonoverlap, candidateRegular, noContact, observedNoContact,
    alexanderOriginalTrajectory_spec existsReverse,
    alexanderOriginalTrajectory_spec existsCandidate⟩

end Boltzmann.HardSphere
