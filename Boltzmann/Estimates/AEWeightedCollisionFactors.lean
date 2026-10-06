module

public import Boltzmann.Estimates.AEPairedGaussian

/-!
# Individual weighted collision-factor bounds at the exact AE scope

Source context: complete locked arXiv:2408.07818v3 Appendix A, printed
pages 188--189, especially the individual weighted factors in (A.7)--(A.10).
The weighted phase bound is disintegrated at one common position. Both
incoming coordinate events are retained as a conjunction and pulled back
through the entire fixed-normal measure-preserving collision map.
No individual-factor bound is inferred from a bound on their product.

The good-position set is chosen before every fixed actual normal. With
measurable density, a measurable conjunction set permits exchanging normal
and velocity-pair AE quantifiers into the actual integration order. There
is no all-position or all-velocity upgrade, no spatial-diagonal restriction,
and no positivity, finite-density, integrability, or mass assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ} {f : NonnegativePhaseDensity d} {A b : ℝ}

private theorem ae_velocityPair_weightedFactors_le_of_ae_slice
    (x : Boltzmann.Position d)
    (bound : ∀ᵐ v : Boltzmann.Velocity d ∂volume,
      bolIntegrand b f (x, v) ≤ ENNReal.ofReal A) :
    ∀ᵐ p : Boltzmann.Velocity d × Boltzmann.Velocity d ∂volume,
      bolIntegrand b f (x, p.1) ≤ ENNReal.ofReal A ∧
        bolIntegrand b f (x, p.2) ≤ ENNReal.ofReal A := by
  rw [Measure.volume_eq_prod]
  have first := (Measure.quasiMeasurePreserving_fst
    (μ := (volume : Measure (Boltzmann.Velocity d)))
    (ν := (volume : Measure (Boltzmann.Velocity d)))).ae bound
  have second := (Measure.quasiMeasurePreserving_snd
    (μ := (volume : Measure (Boltzmann.Velocity d)))
    (ν := (volume : Measure (Boltzmann.Velocity d)))).ae bound
  filter_upwards [first, second] with p hp₁ hp₂
  exact ⟨hp₁, hp₂⟩

/-- The two incoming weighted factors are individually bounded at the same
AE position and for an AE incoming pair. No density measurability is needed. -/
theorem ae_ae_velocityPair_weightedFactors_le_of_essSup
    (bound : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight b z * f z) volume ≤ ENNReal.ofReal A) :
    ∀ᵐ x : Boltzmann.Position d ∂volume,
      ∀ᵐ p : Boltzmann.Velocity d × Boltzmann.Velocity d ∂volume,
        bolIntegrand b f (x, p.1) ≤ ENNReal.ofReal A ∧
          bolIntegrand b f (x, p.2) ≤ ENNReal.ofReal A := by
  have phase : ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
      bolIntegrand b f z ≤ ENNReal.ofReal A :=
    (ENNReal.ae_le_essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f z)).mono
      (fun _ hz ↦ hz.trans bound)
  rw [Boltzmann.phasePoint_volume_eq_prod] at phase
  filter_upwards [Measure.ae_ae_of_ae_prod phase] with x hx
  exact ae_velocityPair_weightedFactors_le_of_ae_slice x hx

/-- The same good-position set works for every fixed actual unit normal.
The velocity-pair exceptional set may depend on the chosen normal. Both
individual outgoing bounds survive the full collision-map pullback. -/
theorem ae_allNormal_ae_postCollision_velocityPair_weightedFactors_le_of_essSup
    (bound : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight b z * f z) volume ≤ ENNReal.ofReal A) :
    ∀ᵐ x : Boltzmann.Position d ∂volume,
      ∀ ω : Boltzmann.HardSphere.CollisionNormal d,
        ∀ᵐ p : Boltzmann.Velocity d × Boltzmann.Velocity d ∂volume,
          bolIntegrand b f (x, Boltzmann.HardSphere.postVelocity p.1 p.2 ω) ≤ ENNReal.ofReal A ∧
            bolIntegrand b f (x, Boltzmann.HardSphere.postPartnerVelocity p.1 p.2 ω) ≤
              ENNReal.ofReal A := by
  filter_upwards [ae_ae_velocityPair_weightedFactors_le_of_essSup bound] with x hx
  intro ω
  have preserving := Boltzmann.HardSphere.measurePreserving_collisionMap_fixedNormal
    (ω : Boltzmann.Velocity d) (Boltzmann.HardSphere.CollisionNormal.norm_coe ω)
  exact preserving.quasiMeasurePreserving.ae hx

/-- Joint measurability exchanges the normal and incoming-pair AE
quantifiers, giving both individual outgoing bounds in the actual full-sphere
integration order. No intersection over all normals is taken. -/
theorem ae_ae_ae_ae_postCollision_weightedFactors_le_of_essSup
    (hf : Measurable f)
    (bound : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight b z * f z) volume ≤ ENNReal.ofReal A) :
    ∀ᵐ x : Boltzmann.Position d ∂volume,
      ∀ᵐ v : Boltzmann.Velocity d ∂volume,
        ∀ᵐ v₁ : Boltzmann.Velocity d ∂volume,
          ∀ᵐ ω : Boltzmann.HardSphere.CollisionNormal d
              ∂Boltzmann.HardSphere.collisionSphereMeasure d,
            bolIntegrand b f (x, Boltzmann.HardSphere.postVelocity v v₁ ω) ≤ ENNReal.ofReal A ∧
              bolIntegrand b f (x, Boltzmann.HardSphere.postPartnerVelocity v v₁ ω) ≤
                ENNReal.ofReal A := by
  filter_upwards [ae_allNormal_ae_postCollision_velocityPair_weightedFactors_le_of_essSup bound]
    with x hx
  have hweighted : Measurable (bolIntegrand b f) := by
    have hweight : Measurable (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z) := by
      unfold maxwellianWeight
      fun_prop
    exact hweight.mul hf
  have hfirst : Measurable (fun p : Boltzmann.HardSphere.CollisionNormal d ×
      (Boltzmann.Velocity d × Boltzmann.Velocity d) ↦
      (x, Boltzmann.HardSphere.postVelocity p.2.1 p.2.2 p.1)) := by
    unfold Boltzmann.HardSphere.postVelocity Boltzmann.HardSphere.collisionCoefficient
    fun_prop
  have hsecond : Measurable (fun p : Boltzmann.HardSphere.CollisionNormal d ×
      (Boltzmann.Velocity d × Boltzmann.Velocity d) ↦
      (x, Boltzmann.HardSphere.postPartnerVelocity p.2.1 p.2.2 p.1)) := by
    unfold Boltzmann.HardSphere.postPartnerVelocity Boltzmann.HardSphere.collisionCoefficient
    fun_prop
  have hset : MeasurableSet {p : Boltzmann.HardSphere.CollisionNormal d ×
      (Boltzmann.Velocity d × Boltzmann.Velocity d) |
      bolIntegrand b f (x, Boltzmann.HardSphere.postVelocity p.2.1 p.2.2 p.1) ≤ ENNReal.ofReal A ∧
        bolIntegrand b f (x, Boltzmann.HardSphere.postPartnerVelocity p.2.1 p.2.2 p.1) ≤
          ENNReal.ofReal A} :=
    (measurableSet_le (hweighted.comp hfirst) measurable_const).inter
      (measurableSet_le (hweighted.comp hsecond) measurable_const)
  have reversed := (Measure.ae_ae_comm
    (μ := Boltzmann.HardSphere.collisionSphereMeasure d)
    (ν := (volume : Measure (Boltzmann.Velocity d × Boltzmann.Velocity d)))
    hset).mp (Filter.Eventually.of_forall hx)
  rw [Measure.volume_eq_prod] at reversed
  exact Measure.ae_ae_of_ae_prod reversed

/-- The incoming individual-factor conjunction is already available in
the integration order, uniformly in every actual normal, without an extra
measurability premise or collision change of variables. -/
theorem ae_ae_ae_all_incoming_weightedFactors_le_of_essSup
    (bound : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight b z * f z) volume ≤ ENNReal.ofReal A) :
    ∀ᵐ x : Boltzmann.Position d ∂volume,
      ∀ᵐ v : Boltzmann.Velocity d ∂volume,
        ∀ᵐ v₁ : Boltzmann.Velocity d ∂volume,
          ∀ _ω : Boltzmann.HardSphere.CollisionNormal d,
            bolIntegrand b f (x, v) ≤ ENNReal.ofReal A ∧
              bolIntegrand b f (x, v₁) ≤ ENNReal.ofReal A := by
  filter_upwards [ae_ae_velocityPair_weightedFactors_le_of_essSup bound] with x hx
  rw [Measure.volume_eq_prod] at hx
  filter_upwards [Measure.ae_ae_of_ae_prod hx] with v hv
  filter_upwards [hv] with v₁ hv₁
  exact fun _ω ↦ hv₁

end

end Boltzmann.Kinetic
