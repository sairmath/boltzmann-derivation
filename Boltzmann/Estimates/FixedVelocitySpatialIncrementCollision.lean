module

public import Boltzmann.Estimates.CollisionSpatialIncrementWeightedBound

/-!
# Actual collision increments at all-velocity spatial-essential scope

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the actual collision rule and the spatial-translation comparison
underlying Appendix A. The four genuine polarized terms retain one
background density and one actual spatial increment in each term.

The background amplitude here bounds the original density at every fixed
velocity and almost every position. It is not silently identified with
the original phase-essential amplitude: the fourth polarized term contains
the incoming density at an arbitrary fixed velocity, which the phase
essential bound alone cannot control. The source-derived all-velocity
Gaussian preliminary estimate supplies the present amplitude after a
positive velocity-weight reserve. This is no ordinary Bol-norm premise.

For each fixed collision parameter, the spatial-AE bound is evaluated at
its actual outgoing velocity before measurable parameter-position Fubini
is reversed. No uncountable intersection over velocities is used. This
generic analytic transfer needs no dimension restriction or additional
outgoing null-pullback premise; the restriction to source dimensions
belongs to the separate derivation of the all-velocity preliminary bound.

The increment size is literally the every-velocity supremum outside the
spatial essential supremum. Both actual physical collision-finiteness
certificates are retained and supply the genuine real-integral subtraction
before absolute majorization. The extended estimate keeps arbitrary
infinite increment size, exact four-term factor, Gaussian partner mass,
positive kernel, and full unnormalized sphere. No time evolution,
regularity, finite ordinary norm, or all-phase pointwise cap is inferred.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ}

private theorem ae_position_ae_parameter_of_spatial_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    {g : NonnegativePhaseDensity d} {C : ℝ≥0∞} (hg : Measurable g)
    (bound : ∀ u : Boltzmann.Velocity d, ∀ᵐ x : Boltzmann.Position d ∂volume, g (x, u) ≤ C)
    (u : Ω → Boltzmann.Velocity d) (hu : Measurable u) :
    ∀ᵐ x : Boltzmann.Position d ∂volume, ∀ᵐ p : Ω ∂μ, g (x, u p) ≤ C := by
  have hm : Measurable (fun p : Ω × Boltzmann.Position d => g (p.2, u p.1)) :=
    hg.comp (measurable_snd.prodMk (hu.comp measurable_fst))
  exact (Measure.ae_ae_comm (μ := μ) (ν := (volume : Measure (Boltzmann.Position d)))
    (measurableSet_le hm measurable_const)).mp
      (Filter.Eventually.of_forall fun p => bound (u p))

private theorem forall_velocity_ae_position_ae_ae_four_values_le
    {g : NonnegativePhaseDensity d} {C : ℝ≥0∞} (hg : Measurable g)
    (bound : ∀ u : Boltzmann.Velocity d, ∀ᵐ x : Boltzmann.Position d ∂volume, g (x, u) ≤ C)
    (v : Boltzmann.Velocity d) :
    ∀ᵐ x : Boltzmann.Position d ∂volume,
      ∀ᵐ v₁ : Boltzmann.Velocity d ∂volume,
        ∀ᵐ ω : Boltzmann.HardSphere.CollisionNormal d
            ∂Boltzmann.HardSphere.collisionSphereMeasure d,
          ∀ u ∈ ({v, v₁, Boltzmann.HardSphere.postVelocity v v₁ ω,
              Boltzmann.HardSphere.postPartnerVelocity v v₁ ω} : Set (Boltzmann.Velocity d)),
            g (x, u) ≤ C := by
  let μ := (volume : Measure (Boltzmann.Velocity d)).prod
    (Boltzmann.HardSphere.collisionSphereMeasure d)
  have hvout : Measurable
      (fun p : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d =>
        Boltzmann.HardSphere.postVelocity v p.1 p.2) := by
    unfold Boltzmann.HardSphere.postVelocity Boltzmann.HardSphere.collisionCoefficient
    fun_prop
  have hpout : Measurable
      (fun p : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d =>
        Boltzmann.HardSphere.postPartnerVelocity v p.1 p.2) := by
    unfold Boltzmann.HardSphere.postPartnerVelocity Boltzmann.HardSphere.collisionCoefficient
    fun_prop
  filter_upwards
    [ae_position_ae_parameter_of_spatial_bound μ hg bound (fun _ => v) measurable_const,
      ae_position_ae_parameter_of_spatial_bound μ hg bound Prod.fst measurable_fst,
      ae_position_ae_parameter_of_spatial_bound μ hg bound _ hvout,
      ae_position_ae_parameter_of_spatial_bound μ hg bound _ hpout] with x hin hp ho hpo
  have hall := Measure.ae_ae_of_ae_prod (hin.and (hp.and (ho.and hpo)))
  filter_upwards [hall] with v₁ hv₁
  filter_upwards [hv₁] with ω hω
  intro u hu
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · exact hω.1
  · exact hω.2.1
  · exact hω.2.2.1
  · exact hω.2.2.2

private theorem forall_velocity_ae_position_ae_ae_spatialIncrement_factor_bounds
    {f : NonnegativePhaseDensity d} {b : ℝ} {Astar D : ℝ≥0∞}
    (hf : Measurable f)
    (source : ∀ u : Boltzmann.Velocity d, ∀ᵐ x : Boltzmann.Position d ∂volume,
      maxwellianWeight b (x, u) * f (x, u) ≤ Astar)
    (h : Boltzmann.Position d)
    (increment : ∀ u : Boltzmann.Velocity d,
      essSup (fun x : Boltzmann.Position d => maxwellianWeight b (x, u) *
        ENNReal.ofReal |spatialDensityIncrement f h x u|) volume ≤ D)
    (v : Boltzmann.Velocity d) :
    ∀ᵐ x : Boltzmann.Position d ∂volume,
      ∀ᵐ v₁ : Boltzmann.Velocity d ∂volume,
        ∀ᵐ ω : Boltzmann.HardSphere.CollisionNormal d
            ∂Boltzmann.HardSphere.collisionSphereMeasure d,
          ∀ u ∈ ({v, v₁, Boltzmann.HardSphere.postVelocity v v₁ ω,
              Boltzmann.HardSphere.postPartnerVelocity v v₁ ω} : Set (Boltzmann.Velocity d)),
            maxwellianWeight b (x, u) * f (x, u) ≤ Astar ∧
              maxwellianWeight b (x, u) * f (x + h, u) ≤ Astar ∧
                maxwellianWeight b (x, u) *
                  ENNReal.ofReal |spatialDensityIncrement f h x u| ≤ D := by
  let base : NonnegativePhaseDensity d := fun z => maxwellianWeight b z * f z
  let shifted : NonnegativePhaseDensity d := fun z => maxwellianWeight b z * f (z.1 + h, z.2)
  let delta : NonnegativePhaseDensity d := fun z => maxwellianWeight b z *
    ENNReal.ofReal |spatialDensityIncrement f h z.1 z.2|
  have hw : Measurable (maxwellianWeight (d := d) b) := by
    unfold maxwellianWeight
    fun_prop
  have hshift : Measurable (fun z : Boltzmann.PhasePoint d => f (z.1 + h, z.2)) :=
    hf.comp ((measurable_fst.add_const h).prodMk measurable_snd)
  have hbase : Measurable base := hw.mul hf
  have hshifted : Measurable shifted := hw.mul hshift
  have hdelta : Measurable delta := hw.mul
    ((hshift.ennreal_toReal.sub hf.ennreal_toReal).abs.ennreal_ofReal)
  have shiftedBound (u : Boltzmann.Velocity d) :
      ∀ᵐ x : Boltzmann.Position d ∂volume, shifted (x, u) ≤ Astar := by
    have ht := (measurePreserving_add_right
      (volume : Measure (Boltzmann.Position d)) h).quasiMeasurePreserving.ae (source u)
    simpa only [shifted, maxwellianWeight] using ht
  have deltaBound (u : Boltzmann.Velocity d) :
      ∀ᵐ x : Boltzmann.Position d ∂volume, delta (x, u) ≤ D :=
    (ENNReal.ae_le_essSup _).mono (fun _ hx => hx.trans (increment u))
  filter_upwards [forall_velocity_ae_position_ae_ae_four_values_le hbase source v,
    forall_velocity_ae_position_ae_ae_four_values_le hshifted shiftedBound v,
    forall_velocity_ae_position_ae_ae_four_values_le hdelta deltaBound v] with x hx hs hd
  filter_upwards [hx, hs, hd] with v₁ hx hs hd
  filter_upwards [hx, hs, hd] with ω hx hs hd
  exact fun u hu => ⟨hx u hu, hs u hu, hd u hu⟩

private theorem measurable_fixedVelocity_collisionSpatialIncrementMajorant
    {f : NonnegativePhaseDensity d} (hf : Measurable f)
    (h x : Boltzmann.Position d) (v : Boltzmann.Velocity d) :
    Measurable (fun p : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d =>
      ENNReal.ofReal (collisionSpatialIncrementMajorant f h x v p.1 p.2)) := by
  have hval (y : Boltzmann.Position d)
      (u : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d → Boltzmann.Velocity d)
      (hu : Measurable u) : Measurable (fun p => (f (y, u p)).toReal) :=
    (hf.comp (measurable_const.prodMk hu)).ennreal_toReal
  have hinc (u : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d →
      Boltzmann.Velocity d) (hu : Measurable u) :
      Measurable (fun p => spatialDensityIncrement f h x (u p)) :=
    (hval (x + h) u hu).sub (hval x u hu)
  have hvout : Measurable
      (fun p : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d =>
        Boltzmann.HardSphere.postVelocity v p.1 p.2) := by
    unfold Boltzmann.HardSphere.postVelocity Boltzmann.HardSphere.collisionCoefficient
    fun_prop
  have hpout : Measurable
      (fun p : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d =>
        Boltzmann.HardSphere.postPartnerVelocity v p.1 p.2) := by
    unfold Boltzmann.HardSphere.postPartnerVelocity Boltzmann.HardSphere.collisionCoefficient
    fun_prop
  have hkernel : Measurable
      (fun p : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d =>
        collisionKernel v p.1 p.2) := by
    unfold collisionKernel Boltzmann.HardSphere.collisionCoefficient
    fun_prop
  exact (hkernel.mul
    (((((hinc _ hvout).abs.mul (hval (x + h) _ hpout)).add
      ((hval x _ hvout).mul (hinc _ hpout).abs)).add
      ((hinc (fun _ => v) measurable_const).abs.mul (hval (x + h) _ measurable_fst))).add
      ((hval x (fun _ => v) measurable_const).mul (hinc _ measurable_fst).abs))).ennreal_ofReal

/-- Actual fixed-velocity collision increments are bounded at spatial-AE
positions by four times the explicit all-velocity background amplitude and
the literal every-velocity/spatial-essential increment size. Both physical
certificates remain local; no finite increment size is required. -/
theorem forall_velocity_ae_position_maxwellianWeight_mul_abs_collisionOperator_spatial_sub_le
    {f : NonnegativePhaseDensity d} {betaBase betaTime betaEarlier c r : ℝ} {Astar : ℝ≥0∞}
    (hbase : betaBase ≤ betaTime) (hc : 0 < c) (hr : 0 < r)
    (hdecay : betaTime - betaEarlier ≤ -(c * r)) (hf : Measurable f)
    (source : ∀ u : Boltzmann.Velocity d, ∀ᵐ x : Boltzmann.Position d ∂volume,
      maxwellianWeight betaEarlier (x, u) * f (x, u) ≤ Astar)
    (h : Boltzmann.Position d) (v : Boltzmann.Velocity d) :
    ∀ᵐ x : Boltzmann.Position d ∂volume,
      ∀ finiteBase : CollisionIntegralsFinite f x v,
        ∀ finiteShift : CollisionIntegralsFinite f (x + h) v,
          maxwellianWeight betaTime (x, v) *
            ENNReal.ofReal |collisionOperator f (x + h) v finiteShift -
              collisionOperator f x v finiteBase| ≤
            Boltzmann.Estimates.collisionLocalizationMass betaBase d *
              ENNReal.ofReal (2 / Real.sqrt (c * r)) *
                (4 * Astar * ⨆ u : Boltzmann.Velocity d,
                  essSup (fun y : Boltzmann.Position d => maxwellianWeight betaEarlier (y, u) *
                    ENNReal.ofReal |spatialDensityIncrement f h y u|) volume) := by
  let D := ⨆ u : Boltzmann.Velocity d,
    essSup (fun y : Boltzmann.Position d => maxwellianWeight betaEarlier (y, u) *
      ENNReal.ofReal |spatialDensityIncrement f h y u|) volume
  filter_upwards [forall_velocity_ae_position_ae_ae_spatialIncrement_factor_bounds
    hf source h (fun u => le_iSup (fun u : Boltzmann.Velocity d =>
      essSup (fun y : Boltzmann.Position d => maxwellianWeight betaEarlier (y, u) *
        ENNReal.ofReal |spatialDensityIncrement f h y u|) volume) u) v] with x hx
  intro finiteBase finiteShift
  have hm := measurable_fixedVelocity_collisionSpatialIncrementMajorant hf h x v
  have hprod := lintegral_prod
    (μ := (volume : Measure (Boltzmann.Velocity d)))
    (ν := Boltzmann.HardSphere.collisionSphereMeasure d)
    (fun p : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d =>
      ENNReal.ofReal (collisionSpatialIncrementMajorant f h x v p.1 p.2)) hm.aemeasurable
  calc
    _ ≤ maxwellianWeight betaTime (x, v) *
        (∫⁻ p : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d,
          ENNReal.ofReal (collisionSpatialIncrementMajorant f h x v p.1 p.2)
            ∂((volume : Measure (Boltzmann.Velocity d)).prod
              (Boltzmann.HardSphere.collisionSphereMeasure d))) :=
      mul_le_mul' le_rfl
        (ofReal_abs_collisionOperator_spatial_sub_le_lintegral hf h x v finiteBase finiteShift)
    _ = ∫⁻ v₁ : Boltzmann.Velocity d,
        ∫⁻ ω : Boltzmann.HardSphere.CollisionNormal d,
          maxwellianWeight betaTime (x, v) *
            ENNReal.ofReal (collisionSpatialIncrementMajorant f h x v v₁ ω)
              ∂Boltzmann.HardSphere.collisionSphereMeasure d ∂volume := by
      rw [hprod]
      simp_rw [lintegral_const_mul' (maxwellianWeight betaTime (x, v)) _ ENNReal.ofReal_ne_top]
    _ ≤ ∫⁻ v₁ : Boltzmann.Velocity d,
        ∫⁻ ω : Boltzmann.HardSphere.CollisionNormal d,
          (ENNReal.ofReal (Real.exp (-betaBase * ‖v₁‖ ^ 2)) *
            ENNReal.ofReal (collisionKernel v v₁ ω *
              Real.exp ((betaTime - betaEarlier) * (‖v‖ ^ 2 + ‖v₁‖ ^ 2)))) *
                (4 * Astar * D)
                  ∂Boltzmann.HardSphere.collisionSphereMeasure d ∂volume := by
      apply lintegral_mono_ae
      filter_upwards [hx] with v₁ hv₁
      apply lintegral_mono_ae
      filter_upwards [hv₁] with ω hω
      exact maxwellianWeight_mul_collisionSpatialIncrementMajorant_le hbase f h x v v₁ ω Astar D hω
    _ ≤ _ := Boltzmann.Estimates.lintegral_partnerSphere_gaussian_weightDifference_mul_le
      betaBase hc hr hdecay v (4 * Astar * D)

/-- Taking the actual spatial essential supremum for each fixed incoming
velocity, and only then its unrestricted supremum, preserves the same
four-term coefficient and literal increment size, including infinity. -/
theorem iSup_essSup_position_maxwellianWeight_mul_abs_collisionOperator_spatial_sub_le
    {f : NonnegativePhaseDensity d} {betaBase betaTime betaEarlier c r : ℝ} {Astar : ℝ≥0∞}
    (hbase : betaBase ≤ betaTime) (hc : 0 < c) (hr : 0 < r)
    (hdecay : betaTime - betaEarlier ≤ -(c * r)) (hf : Measurable f)
    (finite : ∀ z : Boltzmann.PhasePoint d, CollisionIntegralsFinite f z.1 z.2)
    (source : ∀ u : Boltzmann.Velocity d, ∀ᵐ x : Boltzmann.Position d ∂volume,
      maxwellianWeight betaEarlier (x, u) * f (x, u) ≤ Astar)
    (h : Boltzmann.Position d) :
    (⨆ v : Boltzmann.Velocity d, essSup (fun x : Boltzmann.Position d =>
      maxwellianWeight betaTime (x, v) *
        ENNReal.ofReal |collisionOperator f (x + h) v (finite (x + h, v)) -
          collisionOperator f x v (finite (x, v))|) volume) ≤
      Boltzmann.Estimates.collisionLocalizationMass betaBase d *
        ENNReal.ofReal (2 / Real.sqrt (c * r)) *
          (4 * Astar * ⨆ u : Boltzmann.Velocity d,
            essSup (fun y : Boltzmann.Position d => maxwellianWeight betaEarlier (y, u) *
              ENNReal.ofReal |spatialDensityIncrement f h y u|) volume) := by
  apply iSup_le
  intro v
  exact essSup_le_of_ae_le _
    ((forall_velocity_ae_position_maxwellianWeight_mul_abs_collisionOperator_spatial_sub_le
      hbase hc hr hdecay hf source h v).mono
        (fun x hx => hx (finite (x, v)) (finite (x + h, v))))

end

end Boltzmann.Kinetic
