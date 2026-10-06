module

public import Boltzmann.HardSphere.AlexanderExtendedChronologyWord

/-!
# Actual finite E chronology Jacobians and restricted volume laws

The geometric word endpoint has its proved derivative and is injective
on the recursively tested source. The chain rule gives unit absolute
Jacobian for this SAME map; no generic local-volume certificate is an
input. Physical recognition transfers the exact image measure to the
invariant raw E representative, up to its already proved null exceptions.

This works for each fixed finite word, including an empty word and
zero-duration free blocks. It does not assert that these domains form a
countable conull partition, nor the global signed integral theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory Set
open scoped NNReal

/-- Every actual finite E word has an ambient derivative at each point
of its open recursive source. -/
theorem differentiableAt_extendedChronologyWordEndpoint
    {d N : ℕ} {ε : ℝ} (word : List (ExtendedChronologyBlock N))
    {Z : Boltzmann.Configuration d N} (domain : Z ∈ extendedChronologyWordDomain ε word) :
    DifferentiableAt ℝ (extendedChronologyWordEndpoint ε word) Z := by
  induction word generalizing Z with
  | nil => exact differentiableAt_id
  | cons block word ih =>
      exact (ih domain.2).comp Z (block.differentiableAt_endpoint domain.1)

/-- Genuine chain-rule composition preserves the unit absolute
Jacobian of the actual E word endpoint. -/
theorem abs_det_fderiv_extendedChronologyWordEndpoint
    {d N : ℕ} {ε : ℝ} (word : List (ExtendedChronologyBlock N))
    {Z : Boltzmann.Configuration d N} (domain : Z ∈ extendedChronologyWordDomain ε word) :
    |(fderiv ℝ (extendedChronologyWordEndpoint ε word) Z).det| = 1 := by
  induction word generalizing Z with
  | nil =>
      change |(fderiv ℝ id Z).det| = 1
      rw [fderiv_id]
      change |LinearMap.det (LinearMap.id : Boltzmann.Configuration d N →ₗ[ℝ]
        Boltzmann.Configuration d N)| = 1
      simp
  | cons block word ih =>
      change |(fderiv ℝ ((extendedChronologyWordEndpoint ε word) ∘ block.endpoint ε) Z).det| = 1
      rw [fderiv_comp Z (differentiableAt_extendedChronologyWordEndpoint word domain.2)
        (block.differentiableAt_endpoint domain.1)]
      change |LinearMap.det
        ((fderiv ℝ (extendedChronologyWordEndpoint ε word) (block.endpoint ε Z)).toLinearMap.comp
          (fderiv ℝ (block.endpoint ε) Z).toLinearMap)| = 1
      rw [LinearMap.det_comp, abs_mul]
      change |(fderiv ℝ (extendedChronologyWordEndpoint ε word) (block.endpoint ε Z)).det| *
        |(fderiv ℝ (block.endpoint ε) Z).det| = 1
      rw [ih domain.2, block.abs_det_fderiv_endpoint domain.1, mul_one]

/-- A fixed chronological branch is injective on its actual recursive
source. This is not global injectivity of the many-to-one E flow. -/
theorem injOn_extendedChronologyWordEndpoint
    {d N : ℕ} (ε : ℝ) (word : List (ExtendedChronologyBlock N)) :
    InjOn (extendedChronologyWordEndpoint (d := d) ε word)
      (extendedChronologyWordDomain ε word) := by
  induction word with
  | nil => exact Function.injective_id.injOn
  | cons block word ih =>
      intro Z domain W other same
      exact block.injOn_endpoint ε domain.1 other.1 (ih domain.2 other.2 same)

/-- The finite geometric E word sends restricted volume on its open
source to the exact image measure, with its actual differential. -/
theorem aemeasurable_map_extendedChronologyWordEndpoint
    {d N : ℕ} (ε : ℝ) (word : List (ExtendedChronologyBlock N)) :
    AEMeasurable (extendedChronologyWordEndpoint (d := d) ε word)
      (volume.restrict (extendedChronologyWordDomain ε word)) ∧
      Measure.map (extendedChronologyWordEndpoint (d := d) ε word)
        (volume.restrict (extendedChronologyWordDomain ε word)) =
        volume.restrict (extendedChronologyWordEndpoint ε word ''
          extendedChronologyWordDomain ε word) := by
  letI := configurationVolume_isAddHaarMeasure d N
  exact aemeasurable_map_restrict_eq_image_of_unitJacobian volume
    (isOpen_extendedChronologyWordDomain ε word).measurableSet.nullMeasurableSet
    (fun _ domain => (differentiableAt_extendedChronologyWordEndpoint word domain).hasFDerivAt.hasFDerivWithinAt)
    (injOn_extendedChronologyWordEndpoint ε word)
    (fun _ domain => abs_det_fderiv_extendedChronologyWordEndpoint word domain)

/-- The SAME invariant E representative agrees almost everywhere
with the actual geometric finite word on its full open source. -/
theorem ae_alexanderExtendedInvariantFlowMap_eq_chronologyWord_on_domain
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε)
    (word : List (ExtendedChronologyBlock N)) :
    (alexanderExtendedInvariantRegularRealization (N := N) hd hε).flowMap
      (extendedChronologyWordDuration word) =ᵐ[volume.restrict (extendedChronologyWordDomain ε word)]
        extendedChronologyWordEndpoint ε word := by
  let realization := alexanderExtendedInvariantRegularRealization (N := N) hd hε
  have regular : ∀ᵐ Z : Boltzmann.Configuration d N
      ∂volume.restrict (extendedChronologyWordDomain ε word), Z ∉ realization.exceptional :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp realization.exceptional_null)
  filter_upwards [regular, ae_restrict_mem (isOpen_extendedChronologyWordDomain ε word).measurableSet]
    with Z good domain
  let certificate : ExtendedDynamicsCertificate ε Z := realization.certificate Z good
  change realization.extendTrajectory (fun initial _ => initial) Z _ = _
  rw [realization.extendTrajectory_eq_certificate _ good]
  exact (extendedChronologyWordEndpoint_eq_trajectory word certificate domain).symm

/-- Every fixed finite E chronology has its actual restricted volume
law for the invariant raw flow. The target is the full geometric word
image, not an unproved identification with a null-modified raw image. -/
theorem aemeasurable_map_alexanderExtendedInvariantFlowMap_chronologyWordDomain
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε)
    (word : List (ExtendedChronologyBlock N)) :
    AEMeasurable ((alexanderExtendedInvariantRegularRealization (N := N) hd hε).flowMap
      (extendedChronologyWordDuration word))
      (volume.restrict (extendedChronologyWordDomain ε word)) ∧
      Measure.map ((alexanderExtendedInvariantRegularRealization (N := N) hd hε).flowMap
        (extendedChronologyWordDuration word)) (volume.restrict (extendedChronologyWordDomain ε word)) =
        volume.restrict (extendedChronologyWordEndpoint ε word '' extendedChronologyWordDomain ε word) := by
  have geometric := aemeasurable_map_extendedChronologyWordEndpoint (d := d) ε word
  have same := ae_alexanderExtendedInvariantFlowMap_eq_chronologyWord_on_domain hd hε word
  exact ⟨geometric.1.congr same.symm, (Measure.map_congr same).trans geometric.2⟩

end Boltzmann.HardSphere
