module

public import Boltzmann.Estimates.GaussianCollisionMoment
public import Boltzmann.HardSphere.CollisionMeasure

/-!
# Same-position almost-everywhere Gaussian bounds for velocity pairs

Source: locked paper 2408.07818v3, complete Definition 1.4 and Theorem 1,
pages 5--7, and Proposition A.1 with its complete proof, pages 188--189.
The essential Maxwellian bound is first disintegrated into good positions
and almost-everywhere velocity bounds. Both velocity factors then use that
same position; no two-position almost-everywhere event is restricted to a
spatial diagonal.

At each good position, the ordered incoming velocity-pair event is pulled
back through the exact fixed-unit-normal measure-preserving collision map.
The existing energy identity preserves the entire Gaussian product. The
good-position set is chosen before the normal, so the final theorem permits
every normal at each such position, with an almost-everywhere velocity-pair
conclusion for each normal. No uncountable intersection of full-measure sets
is used. No density measurability or positivity assumption is needed for
these almost-everywhere implications; no integral finiteness is concluded.
-/

@[expose] public section

namespace Boltzmann.Kinetic

open MeasureTheory
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option warningAsError true

variable {d : ℕ} {f : NonnegativePhaseDensity d} {A b : ℝ}

/-- At one fixed good position, a velocity-almost-everywhere Gaussian bound
controls the product for almost every ordered incoming velocity pair. -/
theorem ae_velocityPair_product_le_gaussian_of_ae_slice
    (x : Boltzmann.Position d)
    (bound : ∀ᵐ v : Boltzmann.Velocity d ∂volume,
      f (x, v) ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2))) :
    ∀ᵐ p : Boltzmann.Velocity d × Boltzmann.Velocity d ∂volume,
      f (x, p.1) * f (x, p.2) ≤
        ENNReal.ofReal A ^ 2 *
          (ENNReal.ofReal (Real.exp (-b * ‖p.1‖ ^ 2)) *
            ENNReal.ofReal (Real.exp (-b * ‖p.2‖ ^ 2))) := by
  rw [Measure.volume_eq_prod]
  have first := (Measure.quasiMeasurePreserving_fst
    (μ := (volume : Measure (Boltzmann.Velocity d)))
    (ν := (volume : Measure (Boltzmann.Velocity d)))).ae bound
  have second := (Measure.quasiMeasurePreserving_snd
    (μ := (volume : Measure (Boltzmann.Velocity d)))
    (ν := (volume : Measure (Boltzmann.Velocity d)))).ae bound
  filter_upwards [first, second] with p hp₁ hp₂
  calc
    f (x, p.1) * f (x, p.2) ≤
        (ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖p.1‖ ^ 2))) *
          (ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖p.2‖ ^ 2))) :=
      mul_le_mul' hp₁ hp₂
    _ = _ := by ring

/-- At that same good position, measure preservation acts on the entire
ordered velocity pair. The outgoing Gaussian product is identified exactly
with the incoming product, for the chosen actual unit normal. -/
theorem ae_postCollision_velocityPair_product_le_gaussian_of_ae_slice
    (x : Boltzmann.Position d)
    (bound : ∀ᵐ v : Boltzmann.Velocity d ∂volume,
      f (x, v) ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2)))
    (ω : Boltzmann.HardSphere.CollisionNormal d) :
    ∀ᵐ p : Boltzmann.Velocity d × Boltzmann.Velocity d ∂volume,
      f (x, Boltzmann.HardSphere.postVelocity p.1 p.2 ω) *
          f (x, Boltzmann.HardSphere.postPartnerVelocity p.1 p.2 ω) ≤
        ENNReal.ofReal A ^ 2 *
          (ENNReal.ofReal (Real.exp (-b * ‖p.1‖ ^ 2)) *
            ENNReal.ofReal (Real.exp (-b * ‖p.2‖ ^ 2))) := by
  have incoming := ae_velocityPair_product_le_gaussian_of_ae_slice x bound
  have preserving := Boltzmann.HardSphere.measurePreserving_collisionMap_fixedNormal
    (ω : Boltzmann.Velocity d) (Boltzmann.HardSphere.CollisionNormal.norm_coe ω)
  have outgoing := preserving.quasiMeasurePreserving.ae incoming
  filter_upwards [outgoing] with p hp
  change f (x, Boltzmann.HardSphere.postVelocity p.1 p.2 ω) *
      f (x, Boltzmann.HardSphere.postPartnerVelocity p.1 p.2 ω) ≤
    ENNReal.ofReal A ^ 2 *
      (ENNReal.ofReal
        (Real.exp (-b * ‖Boltzmann.HardSphere.postVelocity p.1 p.2 ω‖ ^ 2)) *
      ENNReal.ofReal
        (Real.exp (-b * ‖Boltzmann.HardSphere.postPartnerVelocity p.1 p.2 ω‖ ^ 2))) at hp
  rwa [gaussian_postCollision_product] at hp

/-- The actual essential Maxwellian bound gives the same-position incoming
pair bound for almost every position and almost every velocity pair. Only
the product-to-iterated almost-everywhere implication is used in Fubini. -/
theorem ae_ae_velocityPair_product_le_gaussian_of_essSup
    (bound : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight b z * f z) volume ≤ ENNReal.ofReal A) :
    ∀ᵐ x : Boltzmann.Position d ∂volume,
      ∀ᵐ p : Boltzmann.Velocity d × Boltzmann.Velocity d ∂volume,
        f (x, p.1) * f (x, p.2) ≤
          ENNReal.ofReal A ^ 2 *
            (ENNReal.ofReal (Real.exp (-b * ‖p.1‖ ^ 2)) *
              ENNReal.ofReal (Real.exp (-b * ‖p.2‖ ^ 2))) := by
  have phase := Boltzmann.Estimates.ae_le_gaussian_of_essSup bound
  rw [Boltzmann.phasePoint_volume_eq_prod] at phase
  filter_upwards [Measure.ae_ae_of_ae_prod phase] with x hx
  exact ae_velocityPair_product_le_gaussian_of_ae_slice x hx

/-- One good-position set suffices for every fixed normal: the outer
position-almost-everywhere quantifier precedes the universal normal
quantifier. The velocity-pair exceptional set may depend on that normal. -/
theorem ae_allNormal_ae_postCollision_velocityPair_product_le_gaussian_of_essSup
    (bound : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight b z * f z) volume ≤ ENNReal.ofReal A) :
    ∀ᵐ x : Boltzmann.Position d ∂volume,
      ∀ ω : Boltzmann.HardSphere.CollisionNormal d,
        ∀ᵐ p : Boltzmann.Velocity d × Boltzmann.Velocity d ∂volume,
          f (x, Boltzmann.HardSphere.postVelocity p.1 p.2 ω) *
              f (x, Boltzmann.HardSphere.postPartnerVelocity p.1 p.2 ω) ≤
            ENNReal.ofReal A ^ 2 *
              (ENNReal.ofReal (Real.exp (-b * ‖p.1‖ ^ 2)) *
                ENNReal.ofReal (Real.exp (-b * ‖p.2‖ ^ 2))) := by
  have phase := Boltzmann.Estimates.ae_le_gaussian_of_essSup bound
  rw [Boltzmann.phasePoint_volume_eq_prod] at phase
  filter_upwards [Measure.ae_ae_of_ae_prod phase] with x hx
  exact fun ω ↦ ae_postCollision_velocityPair_product_le_gaussian_of_ae_slice x hx ω

end

end Boltzmann.Kinetic
