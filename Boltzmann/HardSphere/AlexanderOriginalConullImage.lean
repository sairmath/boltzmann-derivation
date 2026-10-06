module

public import Boltzmann.HardSphere.AlexanderOriginalReverseCandidate
public import Boltzmann.HardSphere.AlexanderOriginalReverseComparison

/-!
# A genuine conull image for the actual original time map

The prospective reversed endpoint becomes a right inverse almost everywhere
by comparing the two actual source trajectories already constructed for
almost every target. No inverse-existence hypothesis is inserted. This
gives conullness of the actual image of the fixed-time regular source,
which is the missing target-carrier input for change of variables.

The time is fixed outside the AE quantifier. This does not assert that the
fixed-time source is invariant, that the whole exact forward-existence
domain is onto, or that the raw selected map is already measurable.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory Set
open scoped NNReal

/-- Genuine almost-everywhere right inversion of the actual original
time map. Both forward paths needed by reverse comparison are supplied by
proved null-pullback and existence theorems, not by a reverse-flow premise. -/
theorem alexanderOriginalFlow_reverseCandidate_ae
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (T : ℝ≥0) :
    ∀ᵐ Y : Boltzmann.Configuration d N ∂volume.restrict (Boltzmann.nonoverlapSet d N ε),
      alexanderOriginalFlow ε T (alexanderOriginalReverseCandidate ε T Y) = Y := by
  filter_upwards [alexanderOriginalReverseCandidate_data_ae (N := N) hd hε T]
    with Y data
  rcases data with ⟨_, _, initialFree, terminalFree, backward, forward⟩
  exact OriginalHardSphereTrajectory.eq_at_horizon_of_reversed_initial T forward backward hε
    (fun i j _ contact => initialFree ⟨i, j, contact⟩)
    (fun i j _ contact => terminalFree ⟨i, j, contact⟩)

/-- Almost every physical target has its explicit actual preimage inside
the fixed-time regular source. The incoming observation is contact-free
by a proved null-set exclusion, and no all-time invariance is inferred. -/
theorem alexanderOriginalReverseCandidate_mem_fixedTimeRegularSet_ae
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (T : ℝ≥0) :
    ∀ᵐ Y : Boltzmann.Configuration d N ∂volume.restrict (Boltzmann.nonoverlapSet d N ε),
      alexanderOriginalReverseCandidate ε T Y ∈ alexanderOriginalFixedTimeRegularSet d N ε T := by
  filter_upwards [alexanderOriginalReverseCandidate_data_ae (N := N) hd hε T,
    alexanderOriginalFlow_reverseCandidate_ae (N := N) hd hε T] with Y data inverse
  rcases data with ⟨_, regular, noContact, _, _, forward⟩
  apply mem_alexanderOriginalFixedTimeRegularSet_iff.mpr
  refine ⟨?_, regular, ?_⟩
  · simpa only [forward.initial] using forward.remainsNonoverlapping 0
  · simpa only [inverse] using noContact

/-- The image of the actual fixed-time regular source stays in the literal
nonoverlap carrier. Its source existence is proved from the explicit
exceptional-set exclusion and is not a carrier assumption in this lemma. -/
theorem alexanderOriginalFlow_image_fixedTimeRegularSet_subset_nonoverlap
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (T : ℝ≥0) :
    alexanderOriginalFlow ε T '' alexanderOriginalFixedTimeRegularSet d N ε T ⊆
      Boltzmann.nonoverlapSet d N ε := by
  rintro Y ⟨Z, hZ, rfl⟩
  obtain ⟨initial, regular, _⟩ := mem_alexanderOriginalFixedTimeRegularSet_iff.mp hZ
  have existsZ : OriginalDynamicsExistsAt ε Z :=
    (originalHardSphereTrajectory_existsUnique_of_notMem_exceptional hd hε Z regular initial).exists
  exact (alexanderOriginalTrajectory_spec existsZ).remainsNonoverlapping T

/-- The actual fixed-time regular source and its actual image both agree
with the nonoverlap domain almost everywhere. Here the image equality is
proved by genuine reversed trajectories, not inferred from injectivity,
cardinality, or an algebraic semigroup. This is the ambient-volume target
identity needed by the null-measurable Jacobian theorem. -/
theorem alexanderOriginalFlow_image_fixedTimeRegularSet_ae_eq_nonoverlap
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (T : ℝ≥0) :
    alexanderOriginalFlow ε T '' alexanderOriginalFixedTimeRegularSet d N ε T =ᵐ[volume]
      Boltzmann.nonoverlapSet d N ε := by
  have targets : ∀ᵐ Y : Boltzmann.Configuration d N
      ∂volume.restrict (Boltzmann.nonoverlapSet d N ε),
      Y ∈ alexanderOriginalFlow ε T '' alexanderOriginalFixedTimeRegularSet d N ε T := by
    filter_upwards [alexanderOriginalReverseCandidate_mem_fixedTimeRegularSet_ae (N := N) hd hε T,
      alexanderOriginalFlow_reverseCandidate_ae (N := N) hd hε T] with Y member inverse
    exact ⟨alexanderOriginalReverseCandidate ε T Y, member, inverse⟩
  have ambient : ∀ᵐ Y : Boltzmann.Configuration d N ∂volume,
      Y ∈ Boltzmann.nonoverlapSet d N ε →
      Y ∈ alexanderOriginalFlow ε T '' alexanderOriginalFixedTimeRegularSet d N ε T :=
    (ae_restrict_iff' (Boltzmann.measurableSet_nonoverlapSet d N ε)).mp targets
  filter_upwards [ambient] with Y reached
  apply propext
  exact ⟨fun member =>
    alexanderOriginalFlow_image_fixedTimeRegularSet_subset_nonoverlap hd hε T member, reached⟩

end Boltzmann.HardSphere
