module

public import Boltzmann.Estimates.MaxwellianDensity
public import Boltzmann.HardSphere.SphereMeasure

/-!
# Integrating the actual partner Gaussian and full collision sphere

Source: locked arXiv:2408.07818v3, complete Appendix A, printed pages
188--189, the partner Gaussian integration in (A.7)--(A.10).
The coefficient keeps the unnormalized full-sphere surface measure and the
actual Gaussian velocity mass. The exact integral identity allows infinite
localization sums; no finite Bol-norm premise is introduced.

A nested AE majorant is integrated with the finite Maxwellian weight kept
outside the actual iterated collision integral. No ordinary pointwise
supremum is taken, and no pointwise phase bound is inferred.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The exact partner-velocity and full-sphere mass in collision localization. -/
def collisionLocalizationMass (b : ℝ) (d : ℕ) : ℝ≥0∞ :=
  gaussianMass b d * Boltzmann.HardSphere.collisionSphereMeasure d Set.univ

/-- This actual coefficient is finite for positive Gaussian decay in every
finite dimension, with no normalization of the collision sphere. -/
theorem collisionLocalizationMass_ne_top {b : ℝ} (hb : 0 < b) :
    collisionLocalizationMass b d ≠ ⊤ :=
  ENNReal.mul_ne_top (gaussianMass_ne_top hb d) (measure_ne_top _ _)

/-- Exact integration of a Gaussian times an arbitrary extended localization
sum. Measurability of the Gaussian permits an infinite constant on the right. -/
theorem lintegral_partnerSphere_gaussian_mul (b : ℝ) (D : ℝ≥0∞) :
    (∫⁻ v₁ : Boltzmann.Velocity d,
      ∫⁻ _ω : Boltzmann.HardSphere.CollisionNormal d,
        ENNReal.ofReal (Real.exp (-b * ‖v₁‖ ^ 2)) * D
        ∂Boltzmann.HardSphere.collisionSphereMeasure d ∂volume) =
      collisionLocalizationMass b d * D := by
  have hg : Measurable (fun v₁ : Boltzmann.Velocity d ↦
      ENNReal.ofReal (Real.exp (-b * ‖v₁‖ ^ 2))) := by fun_prop
  simp_rw [lintegral_const]
  calc
    (∫⁻ v₁ : Boltzmann.Velocity d,
      (ENNReal.ofReal (Real.exp (-b * ‖v₁‖ ^ 2)) * D) *
        Boltzmann.HardSphere.collisionSphereMeasure d Set.univ ∂volume) =
        ∫⁻ v₁ : Boltzmann.Velocity d,
          ENNReal.ofReal (Real.exp (-b * ‖v₁‖ ^ 2)) *
            (Boltzmann.HardSphere.collisionSphereMeasure d Set.univ * D) ∂volume := by
      apply lintegral_congr
      intro v₁
      ring
    _ = gaussianMass b d *
        (Boltzmann.HardSphere.collisionSphereMeasure d Set.univ * D) :=
      lintegral_mul_const _ hg
    _ = collisionLocalizationMass b d * D := by
      unfold collisionLocalizationMass
      ring

/-- Integrate a genuine AE partner/full-sphere bound without changing its
scope. The finite outer weight may multiply an infinite collision integral. -/
theorem weighted_lintegral_partnerSphere_le_of_ae_gaussian
    (b : ℝ) (G : Boltzmann.Velocity d →
      Boltzmann.HardSphere.CollisionNormal d → ℝ≥0∞)
    (w D : ℝ≥0∞) (hw : w ≠ ⊤)
    (hbound : ∀ᵐ v₁ : Boltzmann.Velocity d ∂volume,
      ∀ᵐ ω : Boltzmann.HardSphere.CollisionNormal d
          ∂Boltzmann.HardSphere.collisionSphereMeasure d,
        w * G v₁ ω ≤ ENNReal.ofReal (Real.exp (-b * ‖v₁‖ ^ 2)) * D) :
    w * (∫⁻ v₁ : Boltzmann.Velocity d,
      ∫⁻ ω : Boltzmann.HardSphere.CollisionNormal d,
        G v₁ ω ∂Boltzmann.HardSphere.collisionSphereMeasure d ∂volume) ≤
      collisionLocalizationMass b d * D := by
  calc
    w * (∫⁻ v₁ : Boltzmann.Velocity d,
      ∫⁻ ω : Boltzmann.HardSphere.CollisionNormal d,
        G v₁ ω ∂Boltzmann.HardSphere.collisionSphereMeasure d ∂volume) =
        ∫⁻ v₁ : Boltzmann.Velocity d,
          ∫⁻ ω : Boltzmann.HardSphere.CollisionNormal d,
            w * G v₁ ω ∂Boltzmann.HardSphere.collisionSphereMeasure d ∂volume := by
      simp_rw [lintegral_const_mul' w _ hw]
    _ ≤ ∫⁻ v₁ : Boltzmann.Velocity d,
        ∫⁻ _ω : Boltzmann.HardSphere.CollisionNormal d,
          ENNReal.ofReal (Real.exp (-b * ‖v₁‖ ^ 2)) * D
          ∂Boltzmann.HardSphere.collisionSphereMeasure d ∂volume := by
      apply lintegral_mono_ae
      filter_upwards [hbound] with v₁ hv₁
      exact lintegral_mono_ae hv₁
    _ = _ := lintegral_partnerSphere_gaussian_mul b D

end

end Boltzmann.Estimates
