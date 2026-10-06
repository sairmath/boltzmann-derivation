module

public import Boltzmann.Kinetic.CollisionSpatialIncrement
public import Boltzmann.Estimates.AEWeightedCollisionTransport
public import Boltzmann.Estimates.CollisionLocalizationIntegral
public import Boltzmann.Estimates.CollisionIncrementGaussianIntegral

/-!
# Weighted actual collision spatial increments at phase-essential scope

Source: locked arXiv:2408.07818v3, complete printed Appendix A pages
188--189. Four actual polarized terms each contain one density increment
and one background density. Separate individual weighted factor bounds
are transported through the whole fixed-normal collision map, never
obtained from a product bound or restricted to a fixed incoming fiber.

This is a spatial-translation collision estimate, not a propagation or
representative-regularity theorem. No ordinary Bol norm, lattice cover,
spatial continuity or velocity continuity enters the estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ}

private theorem weighted_real_pair_le
    {betaBase betaTime betaEarlier : ℝ} (hbase : betaBase ≤ betaTime)
    (x : Boltzmann.Position d) (v v₁ u u₁ : Boltzmann.Velocity d)
    (henergy : ‖u‖ ^ 2 + ‖u₁‖ ^ 2 = ‖v‖ ^ 2 + ‖v₁‖ ^ 2)
    {p q : ℝ} (hp : 0 ≤ p) (P Q : ℝ≥0∞)
    (hP : maxwellianWeight betaEarlier (x, u) * ENNReal.ofReal p ≤ P)
    (hQ : maxwellianWeight betaEarlier (x, u₁) * ENNReal.ofReal q ≤ Q) :
    maxwellianWeight betaTime (x, v) * ENNReal.ofReal (p * q) ≤
      ENNReal.ofReal (Real.exp (-betaBase * ‖v₁‖ ^ 2)) *
        ENNReal.ofReal (Real.exp ((betaTime - betaEarlier) *
          (‖v‖ ^ 2 + ‖v₁‖ ^ 2))) * (P * Q) := by
  have hexp : Real.exp (betaTime * ‖v‖ ^ 2) =
      Real.exp (-betaTime * ‖v₁‖ ^ 2) *
        (Real.exp ((betaTime - betaEarlier) * (‖v‖ ^ 2 + ‖v₁‖ ^ 2)) *
          (Real.exp (betaEarlier * ‖u‖ ^ 2) *
            Real.exp (betaEarlier * ‖u₁‖ ^ 2))) := by
    simp only [← Real.exp_add]
    congr 1
    nlinarith [congrArg (fun z : ℝ ↦ betaEarlier * z) henergy]
  have hweight : maxwellianWeight betaTime (x, v) =
      ENNReal.ofReal (Real.exp (-betaTime * ‖v₁‖ ^ 2)) *
        (ENNReal.ofReal (Real.exp ((betaTime - betaEarlier) *
          (‖v‖ ^ 2 + ‖v₁‖ ^ 2))) *
          (maxwellianWeight betaEarlier (x, u) *
            maxwellianWeight betaEarlier (x, u₁))) := by
    simpa only [maxwellianWeight, ENNReal.ofReal_mul (Real.exp_nonneg _)] using
      congrArg ENNReal.ofReal hexp
  have hgaussian : ENNReal.ofReal (Real.exp (-betaTime * ‖v₁‖ ^ 2)) ≤
      ENNReal.ofReal (Real.exp (-betaBase * ‖v₁‖ ^ 2)) := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hbase (sq_nonneg ‖v₁‖)]
  rw [hweight, ENNReal.ofReal_mul hp]
  calc
    _ = ENNReal.ofReal (Real.exp (-betaTime * ‖v₁‖ ^ 2)) *
        ENNReal.ofReal (Real.exp ((betaTime - betaEarlier) *
          (‖v‖ ^ 2 + ‖v₁‖ ^ 2))) *
        ((maxwellianWeight betaEarlier (x, u) * ENNReal.ofReal p) *
          (maxwellianWeight betaEarlier (x, u₁) * ENNReal.ofReal q)) := by ring
    _ ≤ _ := mul_le_mul' (mul_le_mul' hgaussian le_rfl) (mul_le_mul' hP hQ)

/-- A pointwise four-term bound from separate actual background and increment
factor bounds. No integrability or finite increment coefficient is assumed. -/
theorem maxwellianWeight_mul_collisionSpatialIncrementMajorant_le
    {betaBase betaTime betaEarlier : ℝ} (hbase : betaBase ≤ betaTime)
    (f : NonnegativePhaseDensity d) (h x : Boltzmann.Position d)
    (v v₁ : Boltzmann.Velocity d) (ω : Boltzmann.HardSphere.CollisionNormal d)
    (A D : ℝ≥0∞)
    (hfactors : ∀ u ∈ ({v, v₁, Boltzmann.HardSphere.postVelocity v v₁ ω,
        Boltzmann.HardSphere.postPartnerVelocity v v₁ ω} : Set (Boltzmann.Velocity d)),
      maxwellianWeight betaEarlier (x, u) * f (x, u) ≤ A ∧
        maxwellianWeight betaEarlier (x, u) * f (x + h, u) ≤ A ∧
          maxwellianWeight betaEarlier (x, u) *
            ENNReal.ofReal |spatialDensityIncrement f h x u| ≤ D) :
    maxwellianWeight betaTime (x, v) *
        ENNReal.ofReal (collisionSpatialIncrementMajorant f h x v v₁ ω) ≤
      (ENNReal.ofReal (Real.exp (-betaBase * ‖v₁‖ ^ 2)) *
        ENNReal.ofReal (collisionKernel v v₁ ω *
          Real.exp ((betaTime - betaEarlier) * (‖v‖ ^ 2 + ‖v₁‖ ^ 2)))) * (4 * A * D) := by
  have hvin := hfactors v (by simp)
  have hpartner := hfactors v₁ (by simp)
  have hvout := hfactors (Boltzmann.HardSphere.postVelocity v v₁ ω) (by simp)
  have hpout := hfactors (Boltzmann.HardSphere.postPartnerVelocity v v₁ ω) (by simp)
  have hreal (u : Boltzmann.Velocity d) (y : Boltzmann.Position d) :
      maxwellianWeight betaEarlier (x, u) * ENNReal.ofReal (f (y, u)).toReal ≤
        maxwellianWeight betaEarlier (x, u) * f (y, u) :=
    mul_le_mul' le_rfl ENNReal.ofReal_toReal_le
  have he := Boltzmann.HardSphere.postCollision_energy v v₁ ω
    (Boltzmann.HardSphere.CollisionNormal.norm_coe ω)
  have h₁ := weighted_real_pair_le hbase x v v₁ _ _ he
    (abs_nonneg _) D A hvout.2.2 ((hreal _ _).trans hpout.2.1)
  have h₂ := weighted_real_pair_le hbase x v v₁ _ _ he
    ENNReal.toReal_nonneg A D ((hreal _ _).trans hvout.1) hpout.2.2
  have h₃ := weighted_real_pair_le hbase x v v₁ v v₁ rfl
    (abs_nonneg _) D A hvin.2.2 ((hreal _ _).trans hpartner.2.1)
  have h₄ := weighted_real_pair_le hbase x v v₁ v v₁ rfl
    ENNReal.toReal_nonneg A D ((hreal _ _).trans hvin.1) hpartner.2.2
  unfold collisionSpatialIncrementMajorant
  rw [ENNReal.ofReal_mul (collisionKernel_nonneg v v₁ ω)]
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  calc
    _ = ENNReal.ofReal (collisionKernel v v₁ ω) *
        ((maxwellianWeight betaTime (x, v) * ENNReal.ofReal
            (|spatialDensityIncrement f h x (Boltzmann.HardSphere.postVelocity v v₁ ω)| *
              (f (x + h, Boltzmann.HardSphere.postPartnerVelocity v v₁ ω)).toReal)) +
          (maxwellianWeight betaTime (x, v) * ENNReal.ofReal
            ((f (x, Boltzmann.HardSphere.postVelocity v v₁ ω)).toReal *
              |spatialDensityIncrement f h x (Boltzmann.HardSphere.postPartnerVelocity v v₁ ω)|)) +
          (maxwellianWeight betaTime (x, v) * ENNReal.ofReal
            (|spatialDensityIncrement f h x v| * (f (x + h, v₁)).toReal)) +
          (maxwellianWeight betaTime (x, v) * ENNReal.ofReal
            ((f (x, v)).toReal * |spatialDensityIncrement f h x v₁|))) := by ring
    _ ≤ _ := by
      have hs := mul_le_mul' (le_refl (ENNReal.ofReal (collisionKernel v v₁ ω)))
        (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄)
      rw [ENNReal.ofReal_mul (collisionKernel_nonneg v v₁ ω)]
      convert hs using 1 <;> first | rfl | ring

private theorem ae_phase_ae_ae_four_weightedFactors_le
    {b : ℝ} {g : NonnegativePhaseDensity d} {C : ℝ≥0∞} (hg : Measurable g)
    (bound : essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * g z)
      volume ≤ C) :
    ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
      ∀ᵐ v₁ : Boltzmann.Velocity d ∂volume,
        ∀ᵐ ω : Boltzmann.HardSphere.CollisionNormal d
            ∂Boltzmann.HardSphere.collisionSphereMeasure d,
          ∀ u ∈ ({z.2, v₁, Boltzmann.HardSphere.postVelocity z.2 v₁ ω,
              Boltzmann.HardSphere.postPartnerVelocity z.2 v₁ ω} : Set (Boltzmann.Velocity d)),
            bolIntegrand b g (z.1, u) ≤ C := by
  by_cases hC : C = ⊤
  · subst C
    exact Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun _ ↦
      Filter.Eventually.of_forall fun _ ↦ fun _ _ ↦ le_top
  have hbound : essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * g z)
      volume ≤ ENNReal.ofReal C.toReal := by rwa [ENNReal.ofReal_toReal hC]
  have hin := ae_phase_ae_ae_incoming_weightedFactors_characteristic_le_of_essSup hg hbound 0
  have hout := ae_phase_ae_ae_postCollision_weightedFactors_characteristic_le_of_essSup hg hbound 0
  simp only [zero_smul, sub_zero, ENNReal.ofReal_toReal hC] at hin hout
  filter_upwards [hin, hout] with z hz hz'
  filter_upwards [hz, hz'] with v₁ hv hv'
  filter_upwards [hv, hv'] with ω hω hω'
  intro u hu
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · exact hω.1
  · exact hω.2
  · exact hω'.1
  · exact hω'.2

private theorem measurable_spatialDensityIncrement
    {f : NonnegativePhaseDensity d} (hf : Measurable f) (h : Boltzmann.Position d) :
    Measurable (fun z : Boltzmann.PhasePoint d ↦ spatialDensityIncrement f h z.1 z.2) := by
  have hshift : Measurable (fun z : Boltzmann.PhasePoint d ↦ f (z.1 + h, z.2)) :=
    hf.comp ((measurable_fst.add_const h).prodMk measurable_snd)
  exact hshift.ennreal_toReal.sub hf.ennreal_toReal

private theorem ae_phase_ae_ae_spatialIncrement_factor_bounds
    {f : NonnegativePhaseDensity d} {b A : ℝ} {D : ℝ≥0∞}
    (hf : Measurable f)
    (source : essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f z)
      volume ≤ ENNReal.ofReal A) (h : Boltzmann.Position d)
    (increment : essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z *
      ENNReal.ofReal |spatialDensityIncrement f h z.1 z.2|) volume ≤ D) :
    ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
      ∀ᵐ v₁ : Boltzmann.Velocity d ∂volume,
        ∀ᵐ ω : Boltzmann.HardSphere.CollisionNormal d
            ∂Boltzmann.HardSphere.collisionSphereMeasure d,
          ∀ u ∈ ({z.2, v₁, Boltzmann.HardSphere.postVelocity z.2 v₁ ω,
              Boltzmann.HardSphere.postPartnerVelocity z.2 v₁ ω} : Set (Boltzmann.Velocity d)),
            maxwellianWeight b (z.1, u) * f (z.1, u) ≤ ENNReal.ofReal A ∧
              maxwellianWeight b (z.1, u) * f (z.1 + h, u) ≤ ENNReal.ofReal A ∧
                maxwellianWeight b (z.1, u) *
                  ENNReal.ofReal |spatialDensityIncrement f h z.1 u| ≤ D := by
  let shifted : NonnegativePhaseDensity d := fun z ↦ f (z.1 + h, z.2)
  let delta : NonnegativePhaseDensity d := fun z ↦
    ENNReal.ofReal |spatialDensityIncrement f h z.1 z.2|
  have hshiftMeas : Measurable shifted :=
    hf.comp ((measurable_fst.add_const h).prodMk measurable_snd)
  have hdeltaMeas : Measurable delta :=
    (measurable_spatialDensityIncrement hf h).abs.ennreal_ofReal
  have hsource : ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
      maxwellianWeight b z * f z ≤ ENNReal.ofReal A :=
    (ENNReal.ae_le_essSup _).mono (fun _ hz ↦ hz.trans source)
  have hshift : ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
      maxwellianWeight b z * shifted z ≤ ENNReal.ofReal A := by
    rw [Boltzmann.phasePoint_volume_eq_prod] at hsource ⊢
    have transported := (MeasureTheory.QuasiMeasurePreserving.prodMap
      (measurePreserving_add_right
        (volume : Measure (Boltzmann.Position d)) h).quasiMeasurePreserving
      (Measure.QuasiMeasurePreserving.id (volume : Measure (Boltzmann.Velocity d)))).ae hsource
    simpa only [shifted, Prod.map, id_eq, maxwellianWeight] using transported
  have hshiftBound := essSup_le_of_ae_le _ hshift
  have hdeltaBound : essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * delta z)
      volume ≤ D := increment
  filter_upwards [ae_phase_ae_ae_four_weightedFactors_le hf source,
    ae_phase_ae_ae_four_weightedFactors_le hshiftMeas hshiftBound,
    ae_phase_ae_ae_four_weightedFactors_le hdeltaMeas hdeltaBound] with z hz hs hd
  filter_upwards [hz, hs, hd] with v₁ hz hs hd
  filter_upwards [hz, hs, hd] with ω hz hs hd
  exact fun u hu ↦ ⟨hz u hu, hs u hu, hd u hu⟩

private theorem measurable_collision_integration_maps (v : Boltzmann.Velocity d) :
    Measurable (fun p : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d ↦
      Boltzmann.HardSphere.postVelocity v p.1 p.2) ∧
    Measurable (fun p : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d ↦
      Boltzmann.HardSphere.postPartnerVelocity v p.1 p.2) ∧
    Measurable (fun p : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d ↦
      collisionKernel v p.1 p.2) := by
  have hcoefficient : Continuous (fun p : Boltzmann.Velocity d ×
      Boltzmann.HardSphere.CollisionNormal d ↦
        Boltzmann.HardSphere.collisionCoefficient v p.1 p.2) := by
    unfold Boltzmann.HardSphere.collisionCoefficient
    fun_prop
  have hnormal : Continuous (fun p : Boltzmann.Velocity d ×
      Boltzmann.HardSphere.CollisionNormal d ↦ (p.2 : Boltzmann.Velocity d)) :=
    continuous_subtype_val.comp continuous_snd
  exact ⟨(continuous_const.sub (hcoefficient.smul hnormal)).measurable,
    (continuous_fst.add (hcoefficient.smul hnormal)).measurable,
    (hcoefficient.max continuous_const).measurable⟩

private theorem measurable_collisionSpatialIncrementMajorant
    {f : NonnegativePhaseDensity d} (hf : Measurable f)
    (h x : Boltzmann.Position d) (v : Boltzmann.Velocity d) :
    Measurable (fun p : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d ↦
      ENNReal.ofReal (collisionSpatialIncrementMajorant f h x v p.1 p.2)) := by
  have hval (y : Boltzmann.Position d)
      (u : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d → Boltzmann.Velocity d)
      (hu : Measurable u) : Measurable (fun p ↦ (f (y, u p)).toReal) :=
    (hf.comp (measurable_const.prodMk hu)).ennreal_toReal
  have hinc (u : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d →
      Boltzmann.Velocity d) (hu : Measurable u) :
      Measurable (fun p ↦ spatialDensityIncrement f h x (u p)) :=
    (hval (x + h) u hu).sub (hval x u hu)
  obtain ⟨hvout, hpout, hkernel⟩ := measurable_collision_integration_maps v
  exact (hkernel.mul
    (((((hinc _ hvout).abs.mul (hval (x + h) _ hpout)).add
      ((hval x _ hvout).mul (hinc _ hpout).abs)).add
      ((hinc (fun _ ↦ v) measurable_const).abs.mul (hval (x + h) _ measurable_fst))).add
      ((hval x (fun _ ↦ v) measurable_const).mul (hinc _ measurable_fst).abs))).ennreal_ofReal

/-- The actual real collision translation difference has a Gaussian,
linear-in-increment bound at AE phase points. Both actual physical
finiteness certificates remain local to each good phase point. -/
theorem ae_maxwellianWeight_mul_abs_collisionOperator_spatial_sub_le_of_essSup
    {f : NonnegativePhaseDensity d} {betaBase betaTime betaEarlier c r A : ℝ} {D : ℝ≥0∞}
    (hbase : betaBase ≤ betaTime) (hc : 0 < c) (hr : 0 < r)
    (hdecay : betaTime - betaEarlier ≤ -(c * r)) (hf : Measurable f)
    (source : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight betaEarlier z * f z) volume ≤ ENNReal.ofReal A)
    (h : Boltzmann.Position d)
    (increment : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight betaEarlier z * ENNReal.ofReal |spatialDensityIncrement f h z.1 z.2|)
        volume ≤ D) :
    ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
      ∀ finiteBase : CollisionIntegralsFinite f z.1 z.2,
        ∀ finiteShift : CollisionIntegralsFinite f (z.1 + h) z.2,
          maxwellianWeight betaTime z *
            ENNReal.ofReal |collisionOperator f (z.1 + h) z.2 finiteShift -
              collisionOperator f z.1 z.2 finiteBase| ≤
            Boltzmann.Estimates.collisionLocalizationMass betaBase d *
              ENNReal.ofReal (2 / Real.sqrt (c * r)) * (4 * ENNReal.ofReal A * D) := by
  filter_upwards [ae_phase_ae_ae_spatialIncrement_factor_bounds hf source h increment]
    with z hz
  intro finiteBase finiteShift
  have hmeas := measurable_collisionSpatialIncrementMajorant hf h z.1 z.2
  have hprod := lintegral_prod
    (μ := (volume : Measure (Boltzmann.Velocity d)))
    (ν := Boltzmann.HardSphere.collisionSphereMeasure d)
    (fun p : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d ↦
      ENNReal.ofReal (collisionSpatialIncrementMajorant f h z.1 z.2 p.1 p.2))
    hmeas.aemeasurable
  calc
    _ ≤ maxwellianWeight betaTime z *
        (∫⁻ p : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d,
          ENNReal.ofReal (collisionSpatialIncrementMajorant f h z.1 z.2 p.1 p.2)
            ∂((volume : Measure (Boltzmann.Velocity d)).prod
              (Boltzmann.HardSphere.collisionSphereMeasure d))) :=
      mul_le_mul' le_rfl
        (ofReal_abs_collisionOperator_spatial_sub_le_lintegral hf h z.1 z.2 finiteBase finiteShift)
    _ = ∫⁻ v₁ : Boltzmann.Velocity d,
        ∫⁻ ω : Boltzmann.HardSphere.CollisionNormal d,
          maxwellianWeight betaTime z *
            ENNReal.ofReal (collisionSpatialIncrementMajorant f h z.1 z.2 v₁ ω)
              ∂Boltzmann.HardSphere.collisionSphereMeasure d ∂volume := by
      rw [hprod]
      simp_rw [lintegral_const_mul' (maxwellianWeight betaTime z) _ ENNReal.ofReal_ne_top]
    _ ≤ ∫⁻ v₁ : Boltzmann.Velocity d,
        ∫⁻ ω : Boltzmann.HardSphere.CollisionNormal d,
          (ENNReal.ofReal (Real.exp (-betaBase * ‖v₁‖ ^ 2)) *
            ENNReal.ofReal (collisionKernel z.2 v₁ ω *
              Real.exp ((betaTime - betaEarlier) * (‖z.2‖ ^ 2 + ‖v₁‖ ^ 2)))) *
                (4 * ENNReal.ofReal A * D)
                  ∂Boltzmann.HardSphere.collisionSphereMeasure d ∂volume := by
      apply lintegral_mono_ae
      filter_upwards [hz] with v₁ hv₁
      apply lintegral_mono_ae
      filter_upwards [hv₁] with ω hω
      exact maxwellianWeight_mul_collisionSpatialIncrementMajorant_le hbase f h z.1 z.2 v₁ ω
        (ENNReal.ofReal A) D hω
    _ ≤ _ := Boltzmann.Estimates.lintegral_partnerSphere_gaussian_weightDifference_mul_le
      betaBase hc hr hdecay z.2 (4 * ENNReal.ofReal A * D)

/-- The same actual collision difference is bounded in phase essential
supremum. The certificates merely name the original physical operator;
no finite ordinary norm, finite increment bound or evolved regularity is added. -/
theorem essSup_maxwellianWeight_mul_abs_collisionOperator_spatial_sub_le_of_essSup
    {f : NonnegativePhaseDensity d} {betaBase betaTime betaEarlier c r A : ℝ} {D : ℝ≥0∞}
    (hbase : betaBase ≤ betaTime) (hc : 0 < c) (hr : 0 < r)
    (hdecay : betaTime - betaEarlier ≤ -(c * r)) (hf : Measurable f)
    (finite : ∀ z : Boltzmann.PhasePoint d, CollisionIntegralsFinite f z.1 z.2)
    (source : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight betaEarlier z * f z) volume ≤ ENNReal.ofReal A)
    (h : Boltzmann.Position d)
    (increment : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight betaEarlier z * ENNReal.ofReal |spatialDensityIncrement f h z.1 z.2|)
        volume ≤ D) :
    essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight betaTime z *
      ENNReal.ofReal |collisionOperator f (z.1 + h) z.2 (finite (z.1 + h, z.2)) -
        collisionOperator f z.1 z.2 (finite z)|) volume ≤
      Boltzmann.Estimates.collisionLocalizationMass betaBase d *
        ENNReal.ofReal (2 / Real.sqrt (c * r)) * (4 * ENNReal.ofReal A * D) := by
  exact essSup_le_of_ae_le _
    ((ae_maxwellianWeight_mul_abs_collisionOperator_spatial_sub_le_of_essSup
      hbase hc hr hdecay hf source h increment).mono
        (fun z hz ↦ hz (finite z) (finite (z.1 + h, z.2))))

end

end Boltzmann.Kinetic
