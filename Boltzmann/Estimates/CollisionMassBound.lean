module

public import Boltzmann.Estimates.CollisionVelocityCancellation
public import Boltzmann.Kinetic.Mass

/-!
# Whole-phase collision bounds linear in the total mass

Source: locked arXiv:2408.07818v3, complete Definition 1.4 and Theorem 1,
printed pages 5--7, and Proposition A.1 with its proof, pages 188--189.
The actual positive-part collision kernel and unnormalized full-sphere
surface measure of (1.13) are unchanged.

The source essential Gaussian bound controls the first velocity moment
at almost every position. Symmetry of the incoming pair then bounds the
loss integral by a finite constant times the spatial density. Exact
gain/loss exchange supplies the gain bound. Position integration retains
the actual total phase mass as an extended value, without assuming it is
finite. Under finite total mass, the real collision operator is integrable.

No lattice cover or global velocity moment is required. No space-time
integrability, propagation of spatial mass, full (A.5), or Theorem 1 is
asserted. No exceptional position is upgraded to pointwise Gaussian control.
-/

@[expose] public section

namespace Boltzmann.Kinetic

open MeasureTheory
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option warningAsError true

variable {d : ℕ} {f : NonnegativePhaseDensity d} {A b : ℝ}

/-- The literal Gaussian first velocity moment, with ordinary Lebesgue volume. -/
def gaussianFirstMoment (b : ℝ) (d : ℕ) : ℝ≥0∞ :=
  ∫⁻ v : Boltzmann.Velocity d,
    ENNReal.ofReal ‖v‖ * ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2)) ∂volume

/-- Positive Gaussian weight makes the first moment finite in every dimension. -/
theorem gaussianFirstMoment_ne_top (hb : 0 < b) : gaussianFirstMoment b d ≠ ⊤ := by
  have h := (hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun v : Boltzmann.Velocity d ↦
      mul_nonneg (norm_nonneg v) (Real.exp_nonneg (-b * ‖v‖ ^ 2)))).mp
    (Boltzmann.Estimates.integrable_norm_mul_gaussian hb).hasFiniteIntegral
  simpa only [gaussianFirstMoment, ENNReal.ofReal_mul (norm_nonneg _)] using h.ne

/-- The phase-essential Maxwellian bound yields a first-moment bound at
almost every position, without a pointwise-in-position upgrade. -/
theorem ae_velocityFirstMoment_le_of_essSup
    (bound : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight b z * f z) volume ≤ ENNReal.ofReal A) :
    ∀ᵐ x : Boltzmann.Position d ∂volume,
      (∫⁻ v : Boltzmann.Velocity d, ENNReal.ofReal ‖v‖ * f (x, v) ∂volume) ≤
        ENNReal.ofReal A * gaussianFirstMoment b d := by
  have hbound := Boltzmann.Estimates.ae_le_gaussian_of_essSup bound
  rw [Boltzmann.phasePoint_volume_eq_prod] at hbound
  filter_upwards [Measure.ae_ae_of_ae_prod hbound] with x hx
  calc
    (∫⁻ v : Boltzmann.Velocity d, ENNReal.ofReal ‖v‖ * f (x, v) ∂volume) ≤
        ∫⁻ v : Boltzmann.Velocity d, ENNReal.ofReal ‖v‖ *
          (ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2))) ∂volume := by
      apply lintegral_mono_ae
      filter_upwards [hx] with v hv
      exact mul_le_mul_right hv _
    _ = ENNReal.ofReal A * gaussianFirstMoment b d := by
      simp_rw [mul_left_comm (ENNReal.ofReal ‖_‖) (ENNReal.ofReal A)]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private theorem lintegral_collisionLoss_velocity_le_density_firstMoment
    (hf : Measurable f) (x : Boltzmann.Position d) :
    (∫⁻ v : Boltzmann.Velocity d, collisionLoss f x v ∂volume) ≤
      2 * Boltzmann.HardSphere.collisionSphereMeasure d Set.univ *
        (∫⁻ v : Boltzmann.Velocity d, f (x, v) ∂volume) *
        (∫⁻ v : Boltzmann.Velocity d, ENNReal.ofReal ‖v‖ * f (x, v) ∂volume) := by
  let sigma := Boltzmann.HardSphere.collisionSphereMeasure d Set.univ
  let F : Boltzmann.Velocity d → ℝ≥0∞ := fun v ↦ f (x, v)
  let M : Boltzmann.Velocity d → ℝ≥0∞ := fun v ↦ ENNReal.ofReal ‖v‖ * f (x, v)
  have hF : Measurable F := hf.comp measurable_prodMk_left
  have hM : Measurable M := (by fun_prop : Measurable (fun v : Boltzmann.Velocity d ↦
    ENNReal.ofReal ‖v‖)).mul hF
  have hsigma : sigma ≠ ⊤ := measure_ne_top _ _
  calc
    (∫⁻ v : Boltzmann.Velocity d, collisionLoss f x v ∂volume) ≤
        ∫⁻ v : Boltzmann.Velocity d, ∫⁻ v₁ : Boltzmann.Velocity d,
          sigma * (M v * F v₁ + F v * M v₁) ∂volume ∂volume := by
      apply lintegral_mono
      intro v
      apply lintegral_mono
      intro v₁
      calc
        (∫⁻ ω : Boltzmann.HardSphere.CollisionNormal d,
            collisionLossIntegrand f x v v₁ ω
            ∂Boltzmann.HardSphere.collisionSphereMeasure d) ≤
            ∫⁻ _ω : Boltzmann.HardSphere.CollisionNormal d,
              M v * F v₁ + F v * M v₁
              ∂Boltzmann.HardSphere.collisionSphereMeasure d := by
          apply lintegral_mono
          intro ω
          have hk : collisionKernelENNReal v v₁ ω ≤
              ENNReal.ofReal ‖v‖ + ENNReal.ofReal ‖v₁‖ := by
            simpa only [collisionKernelENNReal, ENNReal.ofReal_add (norm_nonneg _)
              (norm_nonneg _)] using ENNReal.ofReal_le_ofReal (collisionKernel_le_norm_add v v₁ ω)
          calc
            collisionLossIntegrand f x v v₁ ω ≤
                (ENNReal.ofReal ‖v‖ + ENNReal.ofReal ‖v₁‖) * f (x, v) * f (x, v₁) :=
              mul_le_mul' (mul_le_mul' hk le_rfl) le_rfl
            _ = M v * F v₁ + F v * M v₁ := by dsimp [F, M]; ring
        _ = sigma * (M v * F v₁ + F v * M v₁) := by
          rw [lintegral_const]
          exact mul_comm _ _
    _ = sigma * ∫⁻ v : Boltzmann.Velocity d,
        (M v * (∫⁻ v₁, F v₁ ∂volume) + F v * (∫⁻ v₁, M v₁ ∂volume)) ∂volume := by
      simp_rw [lintegral_const_mul' sigma _ hsigma,
        lintegral_add_left (hF.const_mul _) _, lintegral_const_mul _ hF,
        lintegral_const_mul _ hM]
    _ = 2 * Boltzmann.HardSphere.collisionSphereMeasure d Set.univ *
        (∫⁻ v : Boltzmann.Velocity d, f (x, v) ∂volume) *
        (∫⁻ v : Boltzmann.Velocity d, ENNReal.ofReal ‖v‖ * f (x, v) ∂volume) := by
      rw [lintegral_add_left (hM.mul_const _) _, lintegral_mul_const _ hM,
        lintegral_mul_const _ hF]
      dsimp [F, M, sigma]
      ring

private theorem measurable_collisionLoss_phase (hf : Measurable f) :
    Measurable (fun z : Boltzmann.PhasePoint d ↦ collisionLoss f z.1 z.2) := by
  have hfamily : Measurable (fun p : Unit × Boltzmann.PhasePoint d ↦ f p.2) :=
    hf.comp measurable_snd
  exact (measurable_collisionLoss_with_parameter
    (α := Unit) (d := d) (F := fun _ : Unit ↦ f) hfamily).of_uncurry_left
    (f := fun _ : Unit ↦ fun z : Boltzmann.PhasePoint d ↦ collisionLoss f z.1 z.2) (x := ())

private theorem measurable_collisionGain_phase (hf : Measurable f) :
    Measurable (fun z : Boltzmann.PhasePoint d ↦ collisionGain f z.1 z.2) := by
  have hfamily : Measurable (fun p : Unit × Boltzmann.PhasePoint d ↦ f p.2) :=
    hf.comp measurable_snd
  exact (measurable_collisionGain_with_parameter
    (α := Unit) (d := d) (F := fun _ : Unit ↦ f) hfamily).of_uncurry_left
    (f := fun _ : Unit ↦ fun z : Boltzmann.PhasePoint d ↦ collisionGain f z.1 z.2) (x := ())

/-- The actual loss integral is bounded by a finite coefficient times the
total phase mass. No finiteness of that mass is assumed by this extended bound. -/
theorem lintegral_collisionLoss_phase_le_mass_of_essSup
    (hf : Measurable f) (hb : 0 < b)
    (bound : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight b z * f z) volume ≤ ENNReal.ofReal A) :
    (∫⁻ z : Boltzmann.PhasePoint d, collisionLoss f z.1 z.2 ∂volume) ≤
      2 * Boltzmann.HardSphere.collisionSphereMeasure d Set.univ *
        ENNReal.ofReal A * gaussianFirstMoment b d * totalMass f := by
  let C : ℝ≥0∞ := 2 * Boltzmann.HardSphere.collisionSphereMeasure d Set.univ *
    ENNReal.ofReal A * gaussianFirstMoment b d
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _))
      ENNReal.ofReal_ne_top) (gaussianFirstMoment_ne_top hb)
  calc
    (∫⁻ z : Boltzmann.PhasePoint d, collisionLoss f z.1 z.2 ∂volume) =
        ∫⁻ x : Boltzmann.Position d, ∫⁻ v : Boltzmann.Velocity d,
          collisionLoss f x v ∂volume ∂volume := by
      rw [Boltzmann.phasePoint_volume_eq_prod,
        lintegral_prod _ (measurable_collisionLoss_phase hf).aemeasurable]
    _ ≤ ∫⁻ x : Boltzmann.Position d,
        C * (∫⁻ v : Boltzmann.Velocity d, f (x, v) ∂volume) ∂volume := by
      apply lintegral_mono_ae
      filter_upwards [ae_velocityFirstMoment_le_of_essSup bound] with x hx
      calc
        (∫⁻ v : Boltzmann.Velocity d, collisionLoss f x v ∂volume) ≤
            2 * Boltzmann.HardSphere.collisionSphereMeasure d Set.univ *
              (∫⁻ v : Boltzmann.Velocity d, f (x, v) ∂volume) *
              (∫⁻ v : Boltzmann.Velocity d,
                ENNReal.ofReal ‖v‖ * f (x, v) ∂volume) :=
          lintegral_collisionLoss_velocity_le_density_firstMoment hf x
        _ ≤ 2 * Boltzmann.HardSphere.collisionSphereMeasure d Set.univ *
              (∫⁻ v : Boltzmann.Velocity d, f (x, v) ∂volume) *
              (ENNReal.ofReal A * gaussianFirstMoment b d) := mul_le_mul' le_rfl hx
        _ = C * (∫⁻ v : Boltzmann.Velocity d, f (x, v) ∂volume) := by dsimp [C]; ring
    _ = 2 * Boltzmann.HardSphere.collisionSphereMeasure d Set.univ *
        ENNReal.ofReal A * gaussianFirstMoment b d * totalMass f := by
      rw [lintegral_const_mul' C _ hC]
      congr 1
      rw [totalMass, Boltzmann.phasePoint_volume_eq_prod,
        lintegral_prod f hf.aemeasurable]

/-- Exact gain/loss exchange gives the same whole-phase bound for the
actual gain integral, with no prior global integrability assumption. -/
theorem lintegral_collisionGain_phase_le_mass_of_essSup
    (hf : Measurable f) (hb : 0 < b)
    (bound : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight b z * f z) volume ≤ ENNReal.ofReal A) :
    (∫⁻ z : Boltzmann.PhasePoint d, collisionGain f z.1 z.2 ∂volume) ≤
      2 * Boltzmann.HardSphere.collisionSphereMeasure d Set.univ *
        ENNReal.ofReal A * gaussianFirstMoment b d * totalMass f := by
  calc
    (∫⁻ z : Boltzmann.PhasePoint d, collisionGain f z.1 z.2 ∂volume) =
        ∫⁻ z : Boltzmann.PhasePoint d, collisionLoss f z.1 z.2 ∂volume := by
      rw [Boltzmann.phasePoint_volume_eq_prod,
        lintegral_prod _ (measurable_collisionGain_phase hf).aemeasurable,
        lintegral_prod _ (measurable_collisionLoss_phase hf).aemeasurable]
      exact lintegral_congr (Boltzmann.HardSphere.lintegral_collisionGain_eq_collisionLoss hf)
    _ ≤ _ := lintegral_collisionLoss_phase_le_mass_of_essSup hf hb bound

/-- The coefficient in the absolute collision bound is finite; the sphere
is the existing unnormalized full sphere, not a probability measure. -/
theorem collisionMassBound_coefficient_ne_top (A : ℝ) (hb : 0 < b) :
    4 * Boltzmann.HardSphere.collisionSphereMeasure d Set.univ *
      ENNReal.ofReal A * gaussianFirstMoment b d ≠ ⊤ :=
  ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _))
      ENNReal.ofReal_ne_top) (gaussianFirstMoment_ne_top hb)

/-- The actual signed collision operator satisfies a whole-phase absolute
lower-integral bound linear in the total mass, with no global mass-finiteness
hypothesis. The existing certificates are needed only to name that operator. -/
theorem lintegral_ofReal_abs_collisionOperator_le_mass_of_essSup
    (hf : Measurable f) (hb : 0 < b)
    (finite : ∀ z : Boltzmann.PhasePoint d, CollisionIntegralsFinite f z.1 z.2)
    (bound : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight b z * f z) volume ≤ ENNReal.ofReal A) :
    (∫⁻ z : Boltzmann.PhasePoint d,
      ENNReal.ofReal |collisionOperator f z.1 z.2 (finite z)| ∂volume) ≤
      4 * Boltzmann.HardSphere.collisionSphereMeasure d Set.univ *
        ENNReal.ofReal A * gaussianFirstMoment b d * totalMass f := by
  calc
    (∫⁻ z : Boltzmann.PhasePoint d,
        ENNReal.ofReal |collisionOperator f z.1 z.2 (finite z)| ∂volume) ≤
        ∫⁻ z : Boltzmann.PhasePoint d,
          (collisionGain f z.1 z.2 + collisionLoss f z.1 z.2) ∂volume := by
      apply lintegral_mono
      intro z
      have hgain : 0 ≤ (collisionGain f z.1 z.2).toReal := ENNReal.toReal_nonneg
      have hloss : 0 ≤ (collisionLoss f z.1 z.2).toReal := ENNReal.toReal_nonneg
      calc
        ENNReal.ofReal |collisionOperator f z.1 z.2 (finite z)| ≤
            ENNReal.ofReal ((collisionGain f z.1 z.2).toReal +
              (collisionLoss f z.1 z.2).toReal) := by
          apply ENNReal.ofReal_le_ofReal
          change |(collisionGain f z.1 z.2).toReal - (collisionLoss f z.1 z.2).toReal| ≤ _
          apply abs_le.mpr
          constructor <;> linarith
        _ = collisionGain f z.1 z.2 + collisionLoss f z.1 z.2 := by
          rw [ENNReal.ofReal_add hgain hloss,
            ENNReal.ofReal_toReal (finite z).gain_ne_top,
            ENNReal.ofReal_toReal (finite z).loss_ne_top]
    _ = (∫⁻ z : Boltzmann.PhasePoint d, collisionGain f z.1 z.2 ∂volume) +
        (∫⁻ z : Boltzmann.PhasePoint d, collisionLoss f z.1 z.2 ∂volume) :=
      lintegral_add_left (measurable_collisionGain_phase hf) _
    _ ≤ (2 * Boltzmann.HardSphere.collisionSphereMeasure d Set.univ *
          ENNReal.ofReal A * gaussianFirstMoment b d * totalMass f) +
        (2 * Boltzmann.HardSphere.collisionSphereMeasure d Set.univ *
          ENNReal.ofReal A * gaussianFirstMoment b d * totalMass f) :=
      add_le_add (lintegral_collisionGain_phase_le_mass_of_essSup hf hb bound)
        (lintegral_collisionLoss_phase_le_mass_of_essSup hf hb bound)
    _ = _ := by ring

/-- Finite total mass now yields genuine whole-phase real collision
integrability, without a global velocity-moment or lattice-cover premise. -/
theorem integrable_collisionOperator_phase_of_essSup_of_mass_ne_top
    (hf : Measurable f) (hb : 0 < b)
    (finite : ∀ z : Boltzmann.PhasePoint d, CollisionIntegralsFinite f z.1 z.2)
    (bound : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight b z * f z) volume ≤ ENNReal.ofReal A)
    (hmass : totalMass f ≠ ⊤) :
    Integrable (fun z : Boltzmann.PhasePoint d ↦
      collisionOperator f z.1 z.2 (finite z)) volume := by
  have hmeasurable : Measurable (fun z : Boltzmann.PhasePoint d ↦
      collisionOperator f z.1 z.2 (finite z)) :=
    (measurable_collisionGain_phase hf).ennreal_toReal.sub
      (measurable_collisionLoss_phase hf).ennreal_toReal
  refine ⟨hmeasurable.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_eq_abs]
  exact lt_of_le_of_lt (lintegral_ofReal_abs_collisionOperator_le_mass_of_essSup
    hf hb finite bound) (ENNReal.mul_ne_top (collisionMassBound_coefficient_ne_top A hb) hmass).lt_top

end

end Boltzmann.Kinetic
