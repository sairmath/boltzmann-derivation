module

public import Boltzmann.HardSphere.FixedIncomingSecondOutgoingNullPullback
public import Boltzmann.Estimates.GaussianCollisionMajorant

/-!
# Common-position Gaussian gain and loss-frequency bounds

Source: the collision rule (1.14), essential Maxwellian bound (1.16), and
complete Appendix A, printed pages 188--189 of locked arXiv:2408.07818v3.
The source dimension restriction is `2 ≤ d`, as in Theorem 1 on pages 5--7.

At a position with an almost-everywhere Gaussian velocity bound, BOTH
actual fixed-incoming outgoing null-set pullbacks control the separate
gain factors. Exact energy conservation and the actual full-sphere
Gaussian collision moment give the existing gain majorant for EVERY
incoming velocity. The same original position event therefore works for
all incoming velocities; no uncountable intersection of AE events is used.

The loss frequency contains only the partner density and is independently
Gaussian dominated. The loss itself retains its actual incoming density
factor; no incoming pointwise Gaussian cap is inferred from the source
essential bound. Its exact factorization below requires only that this
incoming value is finite, so constant extraction does not require density
measurability. No characteristic-time integrability, pointwise equation,
spatial regularity, cover, or ordinary Bol-norm conclusion is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The actual loss frequency, with the incoming density factor omitted
and the original partner-then-full-sphere integration order retained. -/
def collisionLossFrequency (f : NonnegativePhaseDensity d)
    (x : Boltzmann.Position d) (v : Boltzmann.Velocity d) : ℝ≥0∞ :=
  ∫⁻ v₁ : Boltzmann.Velocity d,
    ∫⁻ ω : Boltzmann.HardSphere.CollisionNormal d,
      collisionKernelENNReal v v₁ ω * f (x, v₁)
      ∂Boltzmann.HardSphere.collisionSphereMeasure d ∂volume

/-- The genuine Gaussian partner-frequency majorant with one source
amplitude and the actual positive-part kernel and full sphere measure. -/
def gaussianCollisionFrequencyMajorant (A b : ℝ) (v : Boltzmann.Velocity d) : ℝ≥0∞ :=
  ENNReal.ofReal A *
    ∫⁻ v₁ : Boltzmann.Velocity d,
      ∫⁻ ω : Boltzmann.HardSphere.CollisionNormal d,
        collisionKernelENNReal v v₁ ω * ENNReal.ofReal (Real.exp (-b * ‖v₁‖ ^ 2))
        ∂Boltzmann.HardSphere.collisionSphereMeasure d ∂volume

/-- Positive Gaussian weight gives a finite frequency majorant at every
incoming velocity, without a density or collision-integrability premise. -/
theorem gaussianCollisionFrequencyMajorant_ne_top (A : ℝ) {b : ℝ} (hb : 0 < b)
    (v : Boltzmann.Velocity d) : gaussianCollisionFrequencyMajorant A b v ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (lintegral_collisionKernel_mul_gaussian_ne_top hb v)

/-- An AE velocity Gaussian bound at one position controls actual gain
at every incoming velocity in every source dimension. The incoming value
of the density is not bounded or sampled as a premise. -/
theorem collisionGain_le_gaussianMajorant_of_ae_velocity_gaussian
    (hd : 2 ≤ d) {A b : ℝ} {f : NonnegativePhaseDensity d}
    (x : Boltzmann.Position d)
    (bound : ∀ᵐ u : Boltzmann.Velocity d ∂volume,
      f (x, u) ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖u‖ ^ 2)))
    (v : Boltzmann.Velocity d) :
    collisionGain f x v ≤ gaussianCollisionMajorant A b v := by
  have hfirst := Boltzmann.HardSphere.ae_ae_postVelocity_fixedIncoming_of_ae v bound
  have hsecond := Boltzmann.HardSphere.ae_ae_postPartnerVelocity_fixedIncoming_of_ae hd v bound
  have hmajor : ∀ᵐ v₁ : Boltzmann.Velocity d ∂volume,
      ∀ᵐ ω : Boltzmann.HardSphere.CollisionNormal d
          ∂Boltzmann.HardSphere.collisionSphereMeasure d,
        collisionGainIntegrand f x v v₁ ω ≤
          (ENNReal.ofReal A ^ 2 * ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2))) *
            (collisionKernelENNReal v v₁ ω * ENNReal.ofReal (Real.exp (-b * ‖v₁‖ ^ 2))) := by
    filter_upwards [hfirst, hsecond] with v₁ hv₁first hv₁second
    filter_upwards [hv₁first, hv₁second] with ω hωfirst hωsecond
    calc
      collisionGainIntegrand f x v v₁ ω ≤
          collisionKernelENNReal v v₁ ω *
            (ENNReal.ofReal A * ENNReal.ofReal
              (Real.exp (-b * ‖Boltzmann.HardSphere.postVelocity v v₁ ω‖ ^ 2))) *
            (ENNReal.ofReal A * ENNReal.ofReal
              (Real.exp (-b * ‖Boltzmann.HardSphere.postPartnerVelocity v v₁ ω‖ ^ 2))) :=
        mul_le_mul' (mul_le_mul_right hωfirst _) hωsecond
      _ = (ENNReal.ofReal A ^ 2 *
          (ENNReal.ofReal (Real.exp (-b * ‖Boltzmann.HardSphere.postVelocity v v₁ ω‖ ^ 2)) *
            ENNReal.ofReal (Real.exp (-b * ‖Boltzmann.HardSphere.postPartnerVelocity v v₁ ω‖ ^ 2)))) *
            collisionKernelENNReal v v₁ ω := by ring
      _ = _ := by rw [gaussian_postCollision_product]; ring
  unfold collisionGain gaussianCollisionMajorant
  calc
    _ ≤ ∫⁻ v₁ : Boltzmann.Velocity d,
        ∫⁻ ω : Boltzmann.HardSphere.CollisionNormal d,
          (ENNReal.ofReal A ^ 2 * ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2))) *
            (collisionKernelENNReal v v₁ ω * ENNReal.ofReal (Real.exp (-b * ‖v₁‖ ^ 2)))
          ∂Boltzmann.HardSphere.collisionSphereMeasure d ∂volume :=
      lintegral_mono_ae (hmajor.mono fun _ h => lintegral_mono_ae h)
    _ = _ := by
      simp_rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)]

/-- The same AE velocity slice controls the actual partner loss frequency
in every dimension, without controlling the incoming density factor. -/
theorem collisionLossFrequency_le_gaussianMajorant_of_ae_velocity_gaussian
    {A b : ℝ} {f : NonnegativePhaseDensity d} (x : Boltzmann.Position d)
    (bound : ∀ᵐ u : Boltzmann.Velocity d ∂volume,
      f (x, u) ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖u‖ ^ 2)))
    (v : Boltzmann.Velocity d) :
    collisionLossFrequency f x v ≤ gaussianCollisionFrequencyMajorant A b v := by
  unfold collisionLossFrequency gaussianCollisionFrequencyMajorant
  calc
    _ ≤ ∫⁻ v₁ : Boltzmann.Velocity d,
        ∫⁻ ω : Boltzmann.HardSphere.CollisionNormal d,
          ENNReal.ofReal A *
            (collisionKernelENNReal v v₁ ω * ENNReal.ofReal (Real.exp (-b * ‖v₁‖ ^ 2)))
          ∂Boltzmann.HardSphere.collisionSphereMeasure d ∂volume := by
      apply lintegral_mono_ae
      filter_upwards [bound] with v₁ hv₁
      apply lintegral_mono
      intro ω
      simpa only [mul_left_comm] using mul_le_mul_right hv₁ (collisionKernelENNReal v v₁ ω)
    _ = _ := by simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Actual loss is the incoming density times its partner frequency.
Only finiteness of that single incoming value is needed for extraction;
neither a Gaussian bound on it nor density measurability is required. -/
theorem collisionLoss_eq_density_mul_frequency {f : NonnegativePhaseDensity d}
    (x : Boltzmann.Position d) (v : Boltzmann.Velocity d) (hfinite : f (x, v) ≠ ⊤) :
    collisionLoss f x v = f (x, v) * collisionLossFrequency f x v := by
  unfold collisionLoss collisionLossIntegrand collisionLossFrequency
  simp_rw [show ∀ v₁ : Boltzmann.Velocity d, ∀ ω : Boltzmann.HardSphere.CollisionNormal d,
    collisionKernelENNReal v v₁ ω * f (x, v) * f (x, v₁) =
      f (x, v) * (collisionKernelENNReal v v₁ ω * f (x, v₁)) by
        intros; ring]
  simp_rw [lintegral_const_mul' _ _ hfinite]

/-- The actual phase essential bound supplies ONE position-full-measure
event on which the Gaussian gain and partner-frequency bounds hold for
EVERY incoming velocity. This is stronger than separate position events
chosen for each velocity and does not use an uncountable intersection. -/
theorem ae_position_forall_velocity_collisionGain_and_lossFrequency_le_gaussianMajorants_of_essSup
    (hd : 2 ≤ d) {A b : ℝ} {f : NonnegativePhaseDensity d}
    (bound : essSup (fun z : Boltzmann.PhasePoint d =>
      maxwellianWeight b z * f z) volume ≤ ENNReal.ofReal A) :
    ∀ᵐ x : Boltzmann.Position d ∂volume, ∀ v : Boltzmann.Velocity d,
      collisionGain f x v ≤ gaussianCollisionMajorant A b v ∧
        collisionLossFrequency f x v ≤ gaussianCollisionFrequencyMajorant A b v := by
  have hphase := Boltzmann.Estimates.ae_le_gaussian_of_essSup bound
  rw [Boltzmann.phasePoint_volume_eq_prod] at hphase
  filter_upwards [Measure.ae_ae_of_ae_prod hphase] with x hx
  intro v
  exact ⟨collisionGain_le_gaussianMajorant_of_ae_velocity_gaussian hd x hx v,
    collisionLossFrequency_le_gaussianMajorant_of_ae_velocity_gaussian x hx v⟩

/-- Positive Gaussian weight makes gain and partner frequency finite
for every incoming velocity on the same source-AE position event. This
does not assert loss finiteness without a finite incoming density value. -/
theorem ae_position_forall_velocity_collisionGain_and_lossFrequency_ne_top_of_essSup
    (hd : 2 ≤ d) {A b : ℝ} (hb : 0 < b) {f : NonnegativePhaseDensity d}
    (bound : essSup (fun z : Boltzmann.PhasePoint d =>
      maxwellianWeight b z * f z) volume ≤ ENNReal.ofReal A) :
    ∀ᵐ x : Boltzmann.Position d ∂volume, ∀ v : Boltzmann.Velocity d,
      collisionGain f x v ≠ ⊤ ∧ collisionLossFrequency f x v ≠ ⊤ := by
  filter_upwards
    [ae_position_forall_velocity_collisionGain_and_lossFrequency_le_gaussianMajorants_of_essSup
      hd bound] with x hx
  intro v
  exact ⟨ne_top_of_le_ne_top (gaussianCollisionMajorant_ne_top A hb v) (hx v).1,
    ne_top_of_le_ne_top (gaussianCollisionFrequencyMajorant_ne_top A hb v) (hx v).2⟩

end

end Boltzmann.Kinetic
