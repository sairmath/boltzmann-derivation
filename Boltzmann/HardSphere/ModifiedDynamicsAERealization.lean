module

public import Boltzmann.HardSphere.ModifiedDynamics

/-!
# Certified modified dynamics only outside an initial null set

Locked source: arXiv:2408.07818v3, Definition 3.15, Remark 3.16 and
Proposition 4.5(1), printed pages 29--30 and 35--36. A supplied AE
realization selects certificates ONLY outside its single exceptional
initial set. No certificate is demanded on that set.

The selection interface is equivalent to AE certificate existence.
AE well-definedness supplies it by choice, without proving existence
from nothing. A raw map may be totalized with an arbitrary fallback;
all fallbacks agree on ONE initial full-volume set before ALL times.
No fallback is certified. Measurability, null images, fiber transport,
semigroup laws and integral identities are NOT part of this interface.
The legacy total realization is neither changed nor declared equivalent.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Set
open scoped NNReal

noncomputable section

/-- A choice of genuine certificates on one full-volume initial domain,
with no certified value required on its exceptional set. -/
structure ModifiedDynamicsAERealization {d N : ℕ} (epsilon : ℝ)
    (Pro : ModifiedGoverningProperty d N epsilon) where
  exceptional : Set (Configuration d N)
  exceptional_null : volume exceptional = 0
  certificate : ∀ initial : Configuration d N, initial ∉ exceptional →
    ModifiedDynamicsCertificate epsilon Pro initial

namespace ModifiedDynamicsAERealization

variable {d N : ℕ} {epsilon : ℝ} {Pro : ModifiedGoverningProperty d N epsilon}

/-- The supplied partial certificate choice gives exactly AE existence. -/
theorem existsAE (realization : ModifiedDynamicsAERealization epsilon Pro) :
    ∀ᵐ initial : Configuration d N ∂volume,
      Nonempty (ModifiedDynamicsCertificate epsilon Pro initial) := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp realization.exceptional_null]
    with initial outside
  exact ⟨realization.certificate initial outside⟩

/-- Select only where a certificate exists; AE existence makes the literal
nonexistence set null. No arbitrary bad-state certificate is selected. -/
def ofExistsAE
    (existsAE : ∀ᵐ initial : Configuration d N ∂volume,
      Nonempty (ModifiedDynamicsCertificate epsilon Pro initial)) :
    ModifiedDynamicsAERealization epsilon Pro where
  exceptional := {initial | ¬ Nonempty (ModifiedDynamicsCertificate epsilon Pro initial)}
  exceptional_null := measure_eq_zero_iff_ae_notMem.mpr (by simpa using existsAE)
  certificate initial outside := Classical.choice (by simpa using outside)

/-- Exact existence equivalence, not an assertion of uniqueness or of a
total certified realization. -/
theorem nonempty_iff_existsAE :
    Nonempty (ModifiedDynamicsAERealization epsilon Pro) ↔
      ∀ᵐ initial : Configuration d N ∂volume,
        Nonempty (ModifiedDynamicsCertificate epsilon Pro initial) := by
  exact ⟨fun ⟨realization⟩ => realization.existsAE, fun existsAE => ⟨ofExistsAE existsAE⟩⟩

/-- The source's AE well-definedness is sufficient to construct a selected
AE realization; the well-definedness premise is not itself proved here. -/
def ofWellDefinedAE (wellDefined : ModifiedDynamicsWellDefinedAE epsilon Pro) :
    ModifiedDynamicsAERealization epsilon Pro :=
  ofExistsAE (wellDefined.mono fun _ initialGood => ⟨initialGood.choose⟩)

/-- Total RAW map, with a supplied unverified fallback on bad initial states.
Only the good-domain branch is a certified physical trajectory. -/
def flowMapWithFallback (realization : ModifiedDynamicsAERealization epsilon Pro)
    (fallback : ℝ≥0 → Configuration d N → Configuration d N)
    (time : ℝ≥0) (initial : Configuration d N) : Configuration d N :=
  if outside : initial ∉ realization.exceptional then
    (realization.certificate initial outside).trajectory time
  else fallback time initial

/-- The raw totalization agrees literally with its certificate on the good
domain. Proof irrelevance preserves the same initial state and time. -/
theorem flowMapWithFallback_apply_of_not_mem
    (realization : ModifiedDynamicsAERealization epsilon Pro)
    (fallback : ℝ≥0 → Configuration d N → Configuration d N)
    (time : ℝ≥0) (initial : Configuration d N) (outside : initial ∉ realization.exceptional) :
    realization.flowMapWithFallback fallback time initial =
      (realization.certificate initial outside).trajectory time := by
  simp only [flowMapWithFallback, dite_eq_left outside]

/-- ONE initial AE set works before ALL times and ALL fallback choices.
No time-indexed exceptional-set union is used. -/
theorem ae_allTimes_allFallbacks_eq
    (realization : ModifiedDynamicsAERealization epsilon Pro) :
    ∀ᵐ initial : Configuration d N ∂volume,
      ∀ (first second : ℝ≥0 → Configuration d N → Configuration d N) (time : ℝ≥0),
        realization.flowMapWithFallback first time initial =
          realization.flowMapWithFallback second time initial := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp realization.exceptional_null]
    with initial outside
  intro first second time
  rw [realization.flowMapWithFallback_apply_of_not_mem first time initial outside,
    realization.flowMapWithFallback_apply_of_not_mem second time initial outside]

/-- Identity is a convenient RAW fallback, never a certified bad-state
trajectory. This does not postulate a measurable flow. -/
def flowMap (realization : ModifiedDynamicsAERealization epsilon Pro)
    (time : ℝ≥0) (initial : Configuration d N) : Configuration d N :=
  realization.flowMapWithFallback (fun _ state => state) time initial

/-- The identity fallback preserves the initial value everywhere, including
the exceptional set, solely as a raw-map identity. -/
theorem flowMap_zero (realization : ModifiedDynamicsAERealization epsilon Pro)
    (initial : Configuration d N) : realization.flowMap 0 initial = initial := by
  by_cases outside : initial ∉ realization.exceptional
  · exact (realization.flowMapWithFallback_apply_of_not_mem
      (fun _ state => state) 0 initial outside).trans
        (realization.certificate initial outside).initial
  · simp only [flowMap, flowMapWithFallback, dite_eq_right outside]

/-- Source AE uniqueness identifies the selected map with EVERY supplied
certificate, uniformly before all nonnegative queries. -/
theorem ae_allCertificates_allTimes_eq_of_wellDefinedAE
    (realization : ModifiedDynamicsAERealization epsilon Pro)
    (wellDefined : ModifiedDynamicsWellDefinedAE epsilon Pro) :
    ∀ᵐ initial : Configuration d N ∂volume,
      ∀ (certificate : ModifiedDynamicsCertificate epsilon Pro initial) (time : ℝ≥0),
        realization.flowMap time initial = certificate.trajectory time := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp realization.exceptional_null, wellDefined]
    with initial outside initialGood
  intro certificate time
  obtain ⟨selected, unique⟩ := initialGood
  change realization.flowMapWithFallback (fun _ state => state) time initial = _
  rw [realization.flowMapWithFallback_apply_of_not_mem _ time initial outside]
  exact congrFun ((unique (realization.certificate initial outside)).trans
    (unique certificate).symm) time

end ModifiedDynamicsAERealization

end

end Boltzmann.HardSphere
