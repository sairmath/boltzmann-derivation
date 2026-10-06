module

public import Boltzmann.Main.SpatialLipschitzRepresentative

/-!
# Spatial Lipschitz representatives at every velocity

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189. These are representation statements for the actual spatial
translation modulus, not a propagation theorem or an identification of
exceptional original values.

For EACH fixed velocity, measurable shift-position Fubini turns the
per-shift spatial-AE estimate into an AE pairwise estimate. The genuine
McShane representative theorem then supplies a unique spatial Lipschitz
representative at that velocity. No velocity measure, bad-velocity hull,
uncountable intersection of AE events, or velocity regularity is used.

The weighted-density consumer retains equality separately at every
velocity and derives its every-point real Gaussian cap from continuity
and full spatial support. Selection of the spatial functions is not
asserted to be jointly measurable here; normalized ball averages can
address that separate implication. No ordinary Bol-norm claim is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic MeasureTheory Set
open scoped NNReal ENNReal

noncomputable section

/-- Measurable spatial slices and a spatial-AE estimate for every shift
give a unique spatial Lipschitz representative at EVERY velocity. -/
theorem forall_velocity_existsUnique_lipschitzRepresentative_of_translation_bound
    {d : ℕ} {F : Boltzmann.PhasePoint d → ℝ} {K : ℝ≥0}
    (hF : ∀ v : Boltzmann.Velocity d,
      Measurable (fun x : Boltzmann.Position d ↦ F (x, v)))
    (bound : ∀ h : Boltzmann.Position d, ∀ v : Boltzmann.Velocity d,
      ∀ᵐ x : Boltzmann.Position d ∂volume,
        dist (F (x + h, v)) (F (x, v)) ≤ (K : ℝ) * ‖h‖) :
    ∀ v : Boltzmann.Velocity d, ∃! G : Boltzmann.Position d → ℝ,
      LipschitzWith K G ∧
        G =ᵐ[volume] (fun x : Boltzmann.Position d ↦ F (x, v)) := by
  intro v
  have hset : MeasurableSet {p : Boltzmann.Position d × Boltzmann.Position d |
      dist (F (p.2 + p.1, v)) (F (p.2, v)) ≤ (K : ℝ) * ‖p.1‖} :=
    measurableSet_le (((hF v).comp (measurable_snd.add measurable_fst)).dist
      ((hF v).comp measurable_snd)) (measurable_const.mul measurable_fst.norm)
  have hposition := (Measure.ae_ae_comm
    (μ := (volume : Measure (Boltzmann.Position d)))
    (ν := (volume : Measure (Boltzmann.Position d))) hset).mp
      (Filter.Eventually.of_forall fun h ↦ bound h v)
  apply existsUnique_lipschitzRepresentative_of_ae_pair volume
  filter_upwards [hposition] with x hx
  have translated := (measurePreserving_add_right
    (volume : Measure (Boltzmann.Position d)) (-x)).quasiMeasurePreserving.ae hx
  filter_upwards [translated] with y hy
  have hshift : x + (y + -x) = y := by abel
  change dist (F (x + (y + -x), v)) (F (x, v)) ≤ (K : ℝ) * ‖y + -x‖ at hy
  rw [hshift, ← sub_eq_add_neg] at hy
  calc
    _ = dist (F (y, v)) (F (x, v)) := dist_comm _ _
    _ ≤ (K : ℝ) * ‖y - x‖ := hy
    _ = _ := by rw [dist_eq_norm, norm_sub_rev]

/-- Explicit all-velocity spatial-AE Gaussian and translation bounds give
a weighted real representative that is spatially Lipschitz and bounded
everywhere, and is AE-equal on EACH original velocity slice. No joint
measurability or equality at original exceptional points is asserted. -/
theorem exists_forall_velocity_bounded_weighted_spatialLipschitz_representative
    {d : ℕ} {f : NonnegativePhaseDensity d} {b A : ℝ} {K : ℝ≥0}
    (hf : ∀ v : Boltzmann.Velocity d,
      Measurable (fun x : Boltzmann.Position d ↦ f (x, v)))
    (source : ∀ v : Boltzmann.Velocity d, ∀ᵐ x : Boltzmann.Position d ∂volume,
      maxwellianWeight b (x, v) * f (x, v) ≤ ENNReal.ofReal A)
    (increment : ∀ h : Boltzmann.Position d, ∀ v : Boltzmann.Velocity d,
      ∀ᵐ x : Boltzmann.Position d ∂volume,
        maxwellianWeight b (x, v) * ENNReal.ofReal |spatialDensityIncrement f h x v| ≤
          ENNReal.ofReal (K : ℝ) * ENNReal.ofReal ‖h‖) :
    ∃ G : Boltzmann.PhasePoint d → ℝ,
      (∀ v : Boltzmann.Velocity d,
        LipschitzWith K (fun x : Boltzmann.Position d ↦ G (x, v))) ∧
      (∀ v : Boltzmann.Velocity d,
        (fun x : Boltzmann.Position d ↦ G (x, v)) =ᵐ[volume]
          (fun x : Boltzmann.Position d ↦ Real.exp (b * ‖v‖ ^ 2) * (f (x, v)).toReal)) ∧
      ∀ z : Boltzmann.PhasePoint d, 0 ≤ G z ∧ G z ≤ max A 0 := by
  classical
  let F : Boltzmann.PhasePoint d → ℝ := fun z ↦
    Real.exp (b * ‖z.2‖ ^ 2) * (f z).toReal
  have hF (v : Boltzmann.Velocity d) :
      Measurable (fun x : Boltzmann.Position d ↦ F (x, v)) := by
    exact (measurable_const (a := Real.exp (b * ‖v‖ ^ 2))).mul (hf v).ennreal_toReal
  have hbound : ∀ h : Boltzmann.Position d, ∀ v : Boltzmann.Velocity d,
      ∀ᵐ x : Boltzmann.Position d ∂volume,
        dist (F (x + h, v)) (F (x, v)) ≤ (K : ℝ) * ‖h‖ := by
    intro h v
    filter_upwards [increment h v] with x hx
    have hr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hx
    have hdist : dist (F (x + h, v)) (F (x, v)) =
        Real.exp (b * ‖v‖ ^ 2) * |spatialDensityIncrement f h x v| := by
      change |Real.exp _ * (f (x + h, v)).toReal -
        Real.exp _ * (f (x, v)).toReal| = _
      rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
      rfl
    rw [hdist]
    simpa only [ENNReal.toReal_mul, maxwellianWeight,
      ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_ofReal (abs_nonneg _),
      ENNReal.toReal_ofReal K.coe_nonneg, ENNReal.toReal_ofReal (norm_nonneg _)] using hr
  have hexists := forall_velocity_existsUnique_lipschitzRepresentative_of_translation_bound hF hbound
  choose R hR using fun v ↦ (hexists v).exists
  refine ⟨fun z ↦ R z.2 z.1, fun v ↦ (hR v).1, fun v ↦ (hR v).2, ?_⟩
  intro z
  have hclosed : IsClosed {x : Boltzmann.Position d |
      0 ≤ R z.2 x ∧ R z.2 x ≤ max A 0} :=
    (isClosed_le continuous_const (hR z.2).1.continuous).inter
      (isClosed_le (hR z.2).1.continuous continuous_const)
  have hae : ∀ᵐ x : Boltzmann.Position d ∂volume,
      0 ≤ R z.2 x ∧ R z.2 x ≤ max A 0 := by
    filter_upwards [(hR z.2).2, source z.2] with x hx hsource
    rw [hx]
    refine ⟨mul_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg, ?_⟩
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsource
    simpa only [F, ENNReal.toReal_mul, maxwellianWeight,
      ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_ofReal'] using hr
  have hall : {x : Boltzmann.Position d | 0 ≤ R z.2 x ∧ R z.2 x ≤ max A 0} = univ :=
    (hclosed.ae_eq_univ_iff_eq (μ := volume)).mp (ae_eq_univ.mpr hae)
  have hz : z.1 ∈ {x : Boltzmann.Position d | 0 ≤ R z.2 x ∧ R z.2 x ≤ max A 0} := by
    rw [hall]
    exact mem_univ z.1
  exact hz

end

end Boltzmann.Estimates
