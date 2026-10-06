module

public import Boltzmann.HardSphere.AlexanderOriginalSemigroup
public import Boltzmann.HardSphere.AlexanderFixedTimeNullity

/-!
# Null pullbacks of the actual original forward flow

On the literal nonoverlap carrier and outside the constructed dynamical
exceptional set, the actual original flow equals the previously constructed
E-flow. This is equality of source trajectories, proved using original
uniqueness, not an equality chosen by a measurable branch selector.

The existing countable physical-branch null-pullback theorem therefore
applies to the actual original map. At each fixed observation time it gives
a null-measurable conull source carrier excluding initial exceptional states
and geometric contact at that observation time. The restricted volume is
exactly the original nonoverlap volume.

No measurable-flow, inverse, volume-preservation or all-time invariant-set
claim is made here. In particular the observation time is fixed before
taking measure, and no union over all real times is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory Set
open scoped NNReal

/-- The actual original and constructed E maps agree at every observation
time from a nonoverlapping initial state outside the explicit exceptional
set. The equality follows from original-source uniqueness. -/
theorem alexanderOriginalFlow_eq_regularExtendedFlow
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (t : ℝ≥0)
    (Z : Boltzmann.Configuration d N)
    (regular : Z ∉ alexanderDynamicalExceptionalSet d N ε)
    (initial : Boltzmann.Nonoverlap ε Z) :
    alexanderOriginalFlow ε t Z =
      (alexanderModifiedDynamicsRegularRealization hd hε
        (extendedGoverningProperty d N ε)).flowMap t Z := by
  let realization := alexanderModifiedDynamicsRegularRealization hd hε
    (extendedGoverningProperty d N ε)
  have regular' : Z ∉ realization.exceptional := regular
  let certificate : ExtendedDynamicsCertificate ε Z := realization.certificate Z regular'
  have original := certificate.originalHardSphereTrajectory_of_notMem_exceptional regular initial
  have same := original.eq_alexanderOriginalTrajectory hε
  change alexanderOriginalTrajectory ε Z t = realization.trajectory Z t
  rw [ModifiedDynamicsRegularRealization.trajectory,
    realization.extendTrajectory_eq_certificate _ regular']
  exact (congrFun same t).symm

/-- The comparison holds almost everywhere for the literal restricted
nonoverlap volume. Nothing is claimed about equality on overlapping data. -/
theorem alexanderOriginalFlow_ae_eq_regularExtendedFlow
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (t : ℝ≥0) :
    alexanderOriginalFlow (d := d) (N := N) ε t =ᵐ[
      volume.restrict (Boltzmann.nonoverlapSet d N ε)]
      (alexanderModifiedDynamicsRegularRealization hd hε
        (extendedGoverningProperty d N ε)).flowMap t := by
  have regular : ∀ᵐ Z : Boltzmann.Configuration d N
      ∂volume.restrict (Boltzmann.nonoverlapSet d N ε),
      Z ∉ alexanderDynamicalExceptionalSet d N ε :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp
      (volume_alexanderDynamicalExceptionalSet (d := d) (N := N) hε))
  filter_upwards [regular,
    ae_restrict_mem (Boltzmann.measurableSet_nonoverlapSet d N ε)] with Z hregular hinitial
  exact alexanderOriginalFlow_eq_regularExtendedFlow hd hε t Z hregular hinitial

/-- Every ambient null target has a null original-flow preimage inside the
literal nonoverlap source. This outer-measure statement does not assume the
actual original map is measurable. -/
theorem volume_preimage_alexanderOriginalFlow_inter_nonoverlap_of_null
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (t : ℝ≥0)
    {bad : Set (Boltzmann.Configuration d N)} (bad_null : volume bad = 0) :
    volume ((alexanderOriginalFlow ε t ⁻¹' bad) ∩
      Boltzmann.nonoverlapSet d N ε) = 0 := by
  let realization := alexanderModifiedDynamicsRegularRealization hd hε
    (extendedGoverningProperty d N ε)
  have preimage_null : volume (realization.flowMap t ⁻¹' bad) = 0 :=
    volume_preimage_alexanderModifiedFlow_of_null hd hε
      (extendedGoverningProperty d N ε) t bad_null
  apply measure_mono_null (t := alexanderDynamicalExceptionalSet d N ε ∪
    (realization.flowMap t ⁻¹' bad)) ?_
    (measure_union_null (volume_alexanderDynamicalExceptionalSet hε) preimage_null)
  intro Z hZ
  by_cases exceptional : Z ∈ alexanderDynamicalExceptionalSet d N ε
  · exact Or.inl exceptional
  · apply Or.inr
    have same := alexanderOriginalFlow_eq_regularExtendedFlow hd hε t Z exceptional hZ.2
    change realization.flowMap t Z ∈ bad
    rw [← same]
    exact hZ.1

/-- Restricted nonoverlap volume pulls every ambient null target back to
zero. This is not a `QuasiMeasurePreserving` declaration, whose measurable
map field would still need an independent proof. -/
theorem measure_preimage_alexanderOriginalFlow_of_null
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (t : ℝ≥0)
    {bad : Set (Boltzmann.Configuration d N)} (bad_null : volume bad = 0) :
    (volume.restrict (Boltzmann.nonoverlapSet d N ε))
      (alexanderOriginalFlow ε t ⁻¹' bad) = 0 := by
  rw [Measure.restrict_apply' (Boltzmann.measurableSet_nonoverlapSet d N ε)]
  exact volume_preimage_alexanderOriginalFlow_inter_nonoverlap_of_null hd hε t bad_null

/-- The exact geometric contact-at-observation initial carrier, restricted
to nonoverlapping initial states. The observation time is a fixed parameter;
both particle labels remain existential in the actual contact boundary. -/
def alexanderOriginalContactAtFixedTimeInitialSet (d N : ℕ) (ε : ℝ) (t : ℝ≥0) :
    Set (Boltzmann.Configuration d N) :=
  (alexanderOriginalFlow ε t ⁻¹' configurationContactBoundary d N ε) ∩
    Boltzmann.nonoverlapSet d N ε

/-- At a fixed nonnegative observation time, initial nonoverlapping states
whose actual original image has any geometric contact form an ambient
Lebesgue-null set. The statement includes observation time zero. -/
theorem volume_alexanderOriginalContactAtFixedTimeInitialSet
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (t : ℝ≥0) :
    volume (alexanderOriginalContactAtFixedTimeInitialSet d N ε t) = 0 :=
  volume_preimage_alexanderOriginalFlow_inter_nonoverlap_of_null hd hε t
    (volume_configurationContactBoundary hε)

/-- A fixed-time source carrier for local charts of the original flow.
It removes only the explicit dynamical bad set and actual contact at the
chosen observation time from the literal nonoverlap domain. This set is
not asserted to be invariant under the flow. -/
def alexanderOriginalFixedTimeRegularSet (d N : ℕ) (ε : ℝ) (t : ℝ≥0) :
    Set (Boltzmann.Configuration d N) :=
  Boltzmann.nonoverlapSet d N ε \ (alexanderDynamicalExceptionalSet d N ε ∪
    alexanderOriginalContactAtFixedTimeInitialSet d N ε t)

/-- The fixed-time carrier retains its three exact physical conditions:
initial nonoverlap, the displayed exceptional-set exclusion, and no contact
in the actual incoming phase at the chosen observation time. -/
theorem mem_alexanderOriginalFixedTimeRegularSet_iff
    {d N : ℕ} {ε : ℝ} {t : ℝ≥0} {Z : Boltzmann.Configuration d N} :
    Z ∈ alexanderOriginalFixedTimeRegularSet d N ε t ↔
      Boltzmann.Nonoverlap ε Z ∧
        Z ∉ alexanderDynamicalExceptionalSet d N ε ∧
        alexanderOriginalFlow ε t Z ∉ configurationContactBoundary d N ε := by
  change (Boltzmann.Nonoverlap ε Z ∧
    ¬ (Z ∈ alexanderDynamicalExceptionalSet d N ε ∨
      (alexanderOriginalFlow ε t Z ∈ configurationContactBoundary d N ε ∧
        Boltzmann.Nonoverlap ε Z))) ↔ _
  tauto

/-- The fixed-time carrier is null measurable for ambient configuration
volume. Measurability of the original flow itself is not used to establish
this fact: the two removed sets are proved null. -/
theorem nullMeasurableSet_alexanderOriginalFixedTimeRegularSet
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (t : ℝ≥0) :
    NullMeasurableSet (alexanderOriginalFixedTimeRegularSet d N ε t) volume :=
  (Boltzmann.measurableSet_nonoverlapSet d N ε).nullMeasurableSet.diff
    (NullMeasurableSet.of_null (measure_union_null
      (volume_alexanderDynamicalExceptionalSet hε)
      (volume_alexanderOriginalContactAtFixedTimeInitialSet hd hε t)))

/-- Removing the fixed-time exceptional carrier changes no original
nonoverlap carrier almost everywhere. This is an ambient set-level
statement, suitable for the null-measurable change-of-variables theorem. -/
theorem alexanderOriginalFixedTimeRegularSet_ae_eq_nonoverlap
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (t : ℝ≥0) :
    alexanderOriginalFixedTimeRegularSet d N ε t =ᵐ[volume]
      Boltzmann.nonoverlapSet d N ε := by
  have removed_null : volume (alexanderDynamicalExceptionalSet d N ε ∪
      alexanderOriginalContactAtFixedTimeInitialSet d N ε t) = 0 :=
    measure_union_null (volume_alexanderDynamicalExceptionalSet hε)
      (volume_alexanderOriginalContactAtFixedTimeInitialSet hd hε t)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp removed_null] with Z hZ
  apply propext
  change (Z ∈ Boltzmann.nonoverlapSet d N ε ∧
    Z ∉ alexanderDynamicalExceptionalSet d N ε ∪
      alexanderOriginalContactAtFixedTimeInitialSet d N ε t) ↔
        Z ∈ Boltzmann.nonoverlapSet d N ε
  simp only [hZ, not_false_eq_true, and_true]

/-- Removing the fixed-time exceptional carrier changes no original
nonoverlap volume. This is equality of restricted measures, not equality
of their underlying sets. -/
theorem restrict_alexanderOriginalFixedTimeRegularSet_eq_nonoverlap
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (t : ℝ≥0) :
    volume.restrict (alexanderOriginalFixedTimeRegularSet d N ε t) =
    volume.restrict (Boltzmann.nonoverlapSet d N ε) :=
  Measure.restrict_congr_set (alexanderOriginalFixedTimeRegularSet_ae_eq_nonoverlap hd hε t)

/-- Almost every initial nonoverlapping state belongs to the fixed-time
chart carrier. The time is fixed outside the almost-everywhere quantifier. -/
theorem ae_mem_alexanderOriginalFixedTimeRegularSet
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (t : ℝ≥0) :
    ∀ᵐ Z : Boltzmann.Configuration d N ∂volume.restrict (Boltzmann.nonoverlapSet d N ε),
      Z ∈ alexanderOriginalFixedTimeRegularSet d N ε t := by
  rw [← restrict_alexanderOriginalFixedTimeRegularSet_eq_nonoverlap hd hε t]
  exact ae_restrict_mem₀ (nullMeasurableSet_alexanderOriginalFixedTimeRegularSet hd hε t)

end Boltzmann.HardSphere
