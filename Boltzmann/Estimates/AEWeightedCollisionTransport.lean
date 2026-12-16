module

public import Boltzmann.Estimates.AEWeightedCollisionFactors
public import Boltzmann.Kinetic.FreeTransport

/-!
# Individual weighted-factor AE bounds on the actual characteristic

Source context: complete locked arXiv:2408.07818v3 Appendix A, printed
pages 188--189, the characteristic position in (A.7)--(A.10). A measurable
predicate first reconstructs the actual product AE event, then the exact
product-association map regroups position and incoming velocity into phase
space. Only after this regrouping is the measure-preserving free-transport
shear applied to the outer phase event.

The partner and full-sphere normal stay in their actual integration order.
Both individual bounds remain a conjunction, with no spatial-diagonal
restriction or pointwise substitution into an AE-position event. The time
shift is any real number. No positivity, mass, finite-density, or additional
regularity assumption is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ} {f : NonnegativePhaseDensity d} {A b : ℝ}

private theorem ae_phase_ae_partner_ae_normal_of_iterated
    (P : Boltzmann.PhasePoint d → Boltzmann.Velocity d →
      Boltzmann.HardSphere.CollisionNormal d → Prop)
    (hP : MeasurableSet {p : Boltzmann.PhasePoint d ×
        (Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d) |
      P p.1 p.2.1 p.2.2})
    (hiter : ∀ᵐ x : Boltzmann.Position d ∂volume,
      ∀ᵐ v : Boltzmann.Velocity d ∂volume,
        ∀ᵐ v₁ : Boltzmann.Velocity d ∂volume,
          ∀ᵐ ω : Boltzmann.HardSphere.CollisionNormal d
              ∂Boltzmann.HardSphere.collisionSphereMeasure d, P (x, v) v₁ ω) :
    ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
      ∀ᵐ v₁ : Boltzmann.Velocity d ∂volume,
        ∀ᵐ ω : Boltzmann.HardSphere.CollisionNormal d
            ∂Boltzmann.HardSphere.collisionSphereMeasure d, P z v₁ ω := by
  letI : SFinite ((volume : Measure (Boltzmann.Velocity d)).prod
      (Boltzmann.HardSphere.collisionSphereMeasure d)) := Measure.prod.instSFinite
  letI : SFinite ((volume : Measure (Boltzmann.Velocity d)).prod
      ((volume : Measure (Boltzmann.Velocity d)).prod
        (Boltzmann.HardSphere.collisionSphereMeasure d))) := Measure.prod.instSFinite
  have hfullSet : MeasurableSet {p : Boltzmann.Position d ×
      (Boltzmann.Velocity d × (Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d)) |
      P (p.1, p.2.1) p.2.2.1 p.2.2.2} :=
    hP.preimage (show Measurable (fun p : Boltzmann.Position d ×
      (Boltzmann.Velocity d × (Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d)) ↦
        ((p.1, p.2.1), p.2.2)) from by fun_prop)
  have hfull : ∀ᵐ p : Boltzmann.Position d ×
      (Boltzmann.Velocity d × (Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d))
      ∂(volume : Measure (Boltzmann.Position d)).prod
        ((volume : Measure (Boltzmann.Velocity d)).prod
          ((volume : Measure (Boltzmann.Velocity d)).prod
            (Boltzmann.HardSphere.collisionSphereMeasure d))),
      P (p.1, p.2.1) p.2.2.1 p.2.2.2 := by
    apply (Measure.ae_prod_iff_ae_ae
      (μ := (volume : Measure (Boltzmann.Position d)))
      (ν := (volume : Measure (Boltzmann.Velocity d)).prod
        ((volume : Measure (Boltzmann.Velocity d)).prod
          (Boltzmann.HardSphere.collisionSphereMeasure d))) hfullSet).mpr
    filter_upwards [hiter] with x hx
    have hxSet : MeasurableSet {p : Boltzmann.Velocity d ×
        (Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d) |
        P (x, p.1) p.2.1 p.2.2} := hP.preimage
      (show Measurable (fun p : Boltzmann.Velocity d ×
        (Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d) ↦
        ((x, p.1), p.2)) from by fun_prop)
    apply (Measure.ae_prod_iff_ae_ae hxSet).mpr
    filter_upwards [hx] with v hv
    have hvSet : MeasurableSet {p : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d |
        P (x, v) p.1 p.2} := hP.preimage
      (show Measurable (fun p : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d ↦
        ((x, v), p)) from by fun_prop)
    exact (Measure.ae_prod_iff_ae_ae hvSet).mpr hv
  have hregrouped : ∀ᵐ p : Boltzmann.PhasePoint d ×
      (Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d)
      ∂(volume : Measure (Boltzmann.PhasePoint d)).prod
        ((volume : Measure (Boltzmann.Velocity d)).prod
          (Boltzmann.HardSphere.collisionSphereMeasure d)),
      P p.1 p.2.1 p.2.2 := by
    rw [Boltzmann.phasePoint_volume_eq_prod]
    exact (measurePreserving_prodAssoc
      (volume : Measure (Boltzmann.Position d))
      (volume : Measure (Boltzmann.Velocity d))
      ((volume : Measure (Boltzmann.Velocity d)).prod
        (Boltzmann.HardSphere.collisionSphereMeasure d))).quasiMeasurePreserving.ae hfull
  filter_upwards [Measure.ae_ae_of_ae_prod hregrouped] with z hz
  exact Measure.ae_ae_of_ae_prod hz

/-- Both actual outgoing weighted factors are bounded along the genuine
characteristic at AE phase point, partner velocity, and full-sphere normal. -/
theorem ae_phase_ae_ae_postCollision_weightedFactors_characteristic_le_of_essSup
    (hf : Measurable f)
    (bound : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight b z * f z) volume ≤ ENNReal.ofReal A) (r : ℝ) :
    ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
      ∀ᵐ v₁ : Boltzmann.Velocity d ∂volume,
        ∀ᵐ ω : Boltzmann.HardSphere.CollisionNormal d
            ∂Boltzmann.HardSphere.collisionSphereMeasure d,
          bolIntegrand b f (z.1 - r • z.2, Boltzmann.HardSphere.postVelocity z.2 v₁ ω) ≤
              ENNReal.ofReal A ∧
            bolIntegrand b f (z.1 - r • z.2, Boltzmann.HardSphere.postPartnerVelocity z.2 v₁ ω) ≤
              ENNReal.ofReal A := by
  let P : Boltzmann.PhasePoint d → Boltzmann.Velocity d →
      Boltzmann.HardSphere.CollisionNormal d → Prop := fun z v₁ ω ↦
    bolIntegrand b f (z.1, Boltzmann.HardSphere.postVelocity z.2 v₁ ω) ≤ ENNReal.ofReal A ∧
      bolIntegrand b f (z.1, Boltzmann.HardSphere.postPartnerVelocity z.2 v₁ ω) ≤ ENNReal.ofReal A
  have hweighted : Measurable (bolIntegrand b f) := by
    have hweight : Measurable (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z) := by
      unfold maxwellianWeight
      fun_prop
    exact hweight.mul hf
  have hfirst : Measurable (fun p : Boltzmann.PhasePoint d ×
      (Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d) ↦
      (p.1.1, Boltzmann.HardSphere.postVelocity p.1.2 p.2.1 p.2.2)) := by
    unfold Boltzmann.HardSphere.postVelocity Boltzmann.HardSphere.collisionCoefficient
    fun_prop
  have hsecond : Measurable (fun p : Boltzmann.PhasePoint d ×
      (Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d) ↦
      (p.1.1, Boltzmann.HardSphere.postPartnerVelocity p.1.2 p.2.1 p.2.2)) := by
    unfold Boltzmann.HardSphere.postPartnerVelocity Boltzmann.HardSphere.collisionCoefficient
    fun_prop
  have hP : MeasurableSet {p : Boltzmann.PhasePoint d ×
      (Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d) | P p.1 p.2.1 p.2.2} :=
    (measurableSet_le (hweighted.comp hfirst) measurable_const).inter
      (measurableSet_le (hweighted.comp hsecond) measurable_const)
  have hphase := ae_phase_ae_partner_ae_normal_of_iterated P hP
    (ae_ae_ae_ae_postCollision_weightedFactors_le_of_essSup hf bound)
  have hshift := (measurePreserving_freeTransport (d := d) (-r)).quasiMeasurePreserving.ae hphase
  simpa only [P, freeTransport, neg_smul, ← sub_eq_add_neg] using hshift

/-- The same exact phase shear gives the two individual incoming weighted
factor bounds, with the partner and normal in their unchanged AE order. -/
theorem ae_phase_ae_ae_incoming_weightedFactors_characteristic_le_of_essSup
    (hf : Measurable f)
    (bound : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight b z * f z) volume ≤ ENNReal.ofReal A) (r : ℝ) :
    ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
      ∀ᵐ v₁ : Boltzmann.Velocity d ∂volume,
        ∀ᵐ _ω : Boltzmann.HardSphere.CollisionNormal d
            ∂Boltzmann.HardSphere.collisionSphereMeasure d,
          bolIntegrand b f (z.1 - r • z.2, z.2) ≤ ENNReal.ofReal A ∧
            bolIntegrand b f (z.1 - r • z.2, v₁) ≤ ENNReal.ofReal A := by
  let P : Boltzmann.PhasePoint d → Boltzmann.Velocity d →
      Boltzmann.HardSphere.CollisionNormal d → Prop := fun z v₁ _ω ↦
    bolIntegrand b f z ≤ ENNReal.ofReal A ∧
      bolIntegrand b f (z.1, v₁) ≤ ENNReal.ofReal A
  have hweighted : Measurable (bolIntegrand b f) := by
    have hweight : Measurable (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z) := by
      unfold maxwellianWeight
      fun_prop
    exact hweight.mul hf
  have hsecond : Measurable (fun p : Boltzmann.PhasePoint d ×
      (Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d) ↦
      (p.1.1, p.2.1)) := by fun_prop
  have hP : MeasurableSet {p : Boltzmann.PhasePoint d ×
      (Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d) | P p.1 p.2.1 p.2.2} :=
    (measurableSet_le (hweighted.comp measurable_fst) measurable_const).inter
      (measurableSet_le (hweighted.comp hsecond) measurable_const)
  have hiter : ∀ᵐ x : Boltzmann.Position d ∂volume,
      ∀ᵐ v : Boltzmann.Velocity d ∂volume,
        ∀ᵐ v₁ : Boltzmann.Velocity d ∂volume,
          ∀ᵐ ω : Boltzmann.HardSphere.CollisionNormal d
              ∂Boltzmann.HardSphere.collisionSphereMeasure d, P (x, v) v₁ ω := by
    filter_upwards [ae_ae_ae_all_incoming_weightedFactors_le_of_essSup bound] with x hx
    filter_upwards [hx] with v hv
    filter_upwards [hv] with v₁ hv₁
    exact Filter.Eventually.of_forall hv₁
  have hphase := ae_phase_ae_partner_ae_normal_of_iterated P hP hiter
  have hshift := (measurePreserving_freeTransport (d := d) (-r)).quasiMeasurePreserving.ae hphase
  simpa only [P, freeTransport, neg_smul, ← sub_eq_add_neg] using hshift

end

end Boltzmann.Kinetic
