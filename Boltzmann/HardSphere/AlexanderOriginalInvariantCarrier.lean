module

public import Boltzmann.HardSphere.AlexanderOriginalConullImage
public import Boltzmann.HardSphere.AlexanderIntegerPastCore

/-!
# A conull carrier with arbitrarily long actual past

The exact forward-existence domain need not be onto. Intersecting its
actual integer-time images instead retains precisely those forward states
which have an arbitrarily long actual past. Countability and the proved
conull actual images establish the measure statement without an assumed
backward-existence certificate or an uncountable null-set union.

The carrier includes genuine incoming collision states. It does not remove
all contact times, and no Borel regularity is inferred from null measurability.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory Set
open scoped NNReal

/-- Exact original existence implies physical nonoverlap at the initial
state, including a possible incoming collision at time zero. -/
theorem originalDynamicsExistsDomain_subset_nonoverlap
    {d N : ℕ} {ε : ℝ} :
    {Z : Boltzmann.Configuration d N | OriginalDynamicsExistsAt ε Z} ⊆
      Boltzmann.nonoverlapSet d N ε := by
  intro Z existsPath
  have original := alexanderOriginalTrajectory_spec existsPath
  change Boltzmann.Nonoverlap ε Z
  simpa only [original.initial] using original.remainsNonoverlapping 0

/-- The exact forward-existence source agrees with the nonoverlap carrier
almost everywhere; the equality says nothing about its being onto. -/
theorem originalDynamicsExistsDomain_ae_eq_nonoverlap
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) :
    {Z : Boltzmann.Configuration d N | OriginalDynamicsExistsAt ε Z} =ᵐ[volume]
      Boltzmann.nonoverlapSet d N ε := by
  have ambient := (ae_restrict_iff' (Boltzmann.measurableSet_nonoverlapSet d N ε)).mp
    (originalDynamicsExistsAt_ae (N := N) hd hε)
  filter_upwards [ambient] with Z existsPath
  exact propext ⟨fun member => originalDynamicsExistsDomain_subset_nonoverlap member, existsPath⟩

/-- Every fixed-time actual image of the full forward-existence source is
conull in the physical carrier. This follows by inclusion of the already
proved regular-source image, not by asserting source surjectivity. -/
theorem alexanderOriginalFlow_image_existsDomain_ae_eq_nonoverlap
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (T : ℝ≥0) :
    alexanderOriginalFlow ε T ''
        {Z : Boltzmann.Configuration d N | OriginalDynamicsExistsAt ε Z} =ᵐ[volume]
      Boltzmann.nonoverlapSet d N ε := by
  filter_upwards [alexanderOriginalFlow_image_fixedTimeRegularSet_ae_eq_nonoverlap
    (N := N) hd hε T] with Y image
  apply propext
  constructor
  · rintro ⟨Z, existsPath, rfl⟩
    exact originalDynamicsExistsDomain_subset_nonoverlap (existsPath.flow T)
  · intro physical
    obtain ⟨Z, member, reaches⟩ := (Iff.of_eq image).mpr physical
    obtain ⟨initial, regular, _⟩ := mem_alexanderOriginalFixedTimeRegularSet_iff.mp member
    exact ⟨Z,
      (originalHardSphereTrajectory_existsUnique_of_notMem_exceptional hd hε Z regular initial).exists,
      reaches⟩

/-- The actual arbitrarily-long-past carrier: exact forward existence and
membership in every actual integer-time image. No inverse choice is a field. -/
def alexanderOriginalInvariantCarrier (d N : ℕ) (ε : ℝ) :
    Set (Boltzmann.Configuration d N) :=
  integerPastCore {Z | OriginalDynamicsExistsAt ε Z} (alexanderOriginalFlow ε)

/-- Every point of the past-complete carrier has an actual original future. -/
theorem alexanderOriginalInvariantCarrier_subset_existsDomain
    {d N : ℕ} {ε : ℝ} :
    alexanderOriginalInvariantCarrier d N ε ⊆ {Z | OriginalDynamicsExistsAt ε Z} :=
  fun _ member => member.1

/-- Countably many conull actual integer-time images produce one conull
past-complete carrier. Incoming contact states are retained, not excluded
at every real time by an illegitimate uncountable intersection. -/
theorem alexanderOriginalInvariantCarrier_ae_eq_nonoverlap
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) :
    alexanderOriginalInvariantCarrier d N ε =ᵐ[volume]
      Boltzmann.nonoverlapSet d N ε := by
  have images : ∀ᵐ Z : Boltzmann.Configuration d N ∂volume, ∀ n : ℕ,
      (Z ∈ alexanderOriginalFlow ε (n : ℝ≥0) '' {Y | OriginalDynamicsExistsAt ε Y}) =
        (Z ∈ Boltzmann.nonoverlapSet d N ε) :=
    ae_all_iff.mpr (fun n =>
      alexanderOriginalFlow_image_existsDomain_ae_eq_nonoverlap hd hε (n : ℝ≥0))
  filter_upwards [originalDynamicsExistsDomain_ae_eq_nonoverlap (N := N) hd hε, images]
    with Z existsPath past
  apply propext
  constructor
  · intro member
    exact (Iff.of_eq existsPath).mp member.1
  · intro physical
    exact ⟨(Iff.of_eq existsPath).mpr physical,
      fun n => (Iff.of_eq (past n)).mpr physical⟩

/-- The actual past-complete carrier is null measurable for configuration
volume. No Borel claim for its raw existential presentation is made. -/
theorem nullMeasurableSet_alexanderOriginalInvariantCarrier
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) :
    NullMeasurableSet (alexanderOriginalInvariantCarrier d N ε) volume :=
  (Boltzmann.measurableSet_nonoverlapSet d N ε).nullMeasurableSet.congr
    (alexanderOriginalInvariantCarrier_ae_eq_nonoverlap hd hε).symm

/-- The past-complete source carries exactly the physical restricted volume. -/
theorem restrict_alexanderOriginalInvariantCarrier_eq_nonoverlap
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) :
    volume.restrict (alexanderOriginalInvariantCarrier d N ε) =
      volume.restrict (Boltzmann.nonoverlapSet d N ε) :=
  Measure.restrict_congr_set (alexanderOriginalInvariantCarrier_ae_eq_nonoverlap hd hε)

/-- Almost every nonoverlapping initial state has an arbitrarily long
actual past as well as an actual original future. -/
theorem ae_mem_alexanderOriginalInvariantCarrier
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) :
    ∀ᵐ Z : Boltzmann.Configuration d N ∂volume.restrict (Boltzmann.nonoverlapSet d N ε),
      Z ∈ alexanderOriginalInvariantCarrier d N ε := by
  rw [← restrict_alexanderOriginalInvariantCarrier_eq_nonoverlap hd hε]
  exact ae_restrict_mem₀ (nullMeasurableSet_alexanderOriginalInvariantCarrier hd hε)

end Boltzmann.HardSphere
