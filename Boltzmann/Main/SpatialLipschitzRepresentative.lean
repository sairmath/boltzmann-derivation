module

public import Boltzmann.Kinetic.BolNorm
public import Boltzmann.Main.SpatialTranslationPropagation
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Honest spatial Lipschitz representatives from essential translation bounds

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189. This addresses a representation prerequisite after the proved
phase-essential spatial translation modulus. It does not alter the original
solution or identify its exceptional point values with a continuous function.

An almost-everywhere pairwise Lipschitz estimate gives a full-measure set
on which the original function is genuinely Lipschitz. Common good partners
are dense because every nonempty open set has positive measure. The actual
McShane extension then supplies a unique Lipschitz representative, equal
almost everywhere to the original function.

Velocity remains only a measurable parameter. Slice representatives below
are asserted for almost every velocity; no velocity continuity, uniform
exceptional set over all velocities, or measurable global selection of
representatives is asserted. Ordinary Bol-norm propagation and (A.5) remain
separate from these representation statements.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open MeasureTheory Set
open scoped NNReal ENNReal

noncomputable section

/-- An AE pairwise Lipschitz estimate determines a unique globally Lipschitz
real representative. No regularity of the original exceptional values is assumed. -/
theorem existsUnique_lipschitzRepresentative_of_ae_pair
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) [Measure.IsOpenPosMeasure μ] {F : X → ℝ} {K : ℝ≥0}
    (bound : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, dist (F x) (F y) ≤ (K : ℝ) * dist x y) :
    ∃! G : X → ℝ, LipschitzWith K G ∧ G =ᵐ[μ] F := by
  let S : Set X := {x | ∀ᵐ y ∂μ, dist (F x) (F y) ≤ (K : ℝ) * dist x y}
  have hS : ∀ᵐ x ∂μ, x ∈ S := bound
  have hLip : LipschitzOnWith K F S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have common : ∀ᵐ z ∂μ,
        dist (F x) (F y) ≤ (K : ℝ) * (dist x z + dist y z) := by
      filter_upwards [hx, hy] with z hzx hzy
      calc
        _ ≤ dist (F x) (F z) + dist (F z) (F y) := dist_triangle _ _ _
        _ ≤ (K : ℝ) * dist x z + (K : ℝ) * dist y z := by
          rw [dist_comm (F z) (F y)]
          exact add_le_add hzx hzy
        _ = _ := by ring
    have hclosed : IsClosed {z : X |
        dist (F x) (F y) ≤ (K : ℝ) * (dist x z + dist y z)} :=
      isClosed_le continuous_const
        (continuous_const.mul ((continuous_const.dist continuous_id).add
          (continuous_const.dist continuous_id)))
    have hfull : {z : X | dist (F x) (F y) ≤ (K : ℝ) * (dist x z + dist y z)} = univ := by
      exact (hclosed.ae_eq_univ_iff_eq (μ := μ)).mp (ae_eq_univ.mpr common)
    have hybound : y ∈ {z : X |
        dist (F x) (F y) ≤ (K : ℝ) * (dist x z + dist y z)} := by
      rw [hfull]
      exact mem_univ y
    simpa only [mem_ofPred_eq, dist_self, add_zero] using hybound
  obtain ⟨G, hG, heq⟩ := hLip.extend_real
  have hGF : G =ᵐ[μ] F := hS.mono fun x hx ↦ (heq hx).symm
  refine ⟨G, ⟨hG, hGF⟩, ?_⟩
  intro G' hG'
  exact Measure.eq_of_ae_eq (hG'.2.trans hGF.symm) hG'.1.continuous hG.continuous

/-- Genuine Fubini and spatial translation turn per-shift phase-AE bounds
into pairwise spatial bounds for almost every velocity. No exceptional
velocity fiber is selected from a phase-AE statement. -/
theorem ae_velocity_ae_pair_dist_le_of_translation_bound
    {d : ℕ} {F : Boltzmann.PhasePoint d → ℝ} {K : ℝ≥0}
    (hF : Measurable F)
    (bound : ∀ h : Boltzmann.Position d,
      ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
        dist (F (z.1 + h, z.2)) (F z) ≤ (K : ℝ) * ‖h‖) :
    ∀ᵐ v : Boltzmann.Velocity d ∂volume,
      ∀ᵐ x : Boltzmann.Position d ∂volume,
        ∀ᵐ y : Boltzmann.Position d ∂volume,
          dist (F (x, v)) (F (y, v)) ≤ (K : ℝ) * dist x y := by
  have hshift : Measurable (fun p : Boltzmann.Position d × Boltzmann.PhasePoint d ↦
      (p.2.1 + p.1, p.2.2)) := by fun_prop
  have hset : MeasurableSet {p : Boltzmann.Position d × Boltzmann.PhasePoint d |
      dist (F (p.2.1 + p.1, p.2.2)) (F p.2) ≤ (K : ℝ) * ‖p.1‖} :=
    measurableSet_le ((hF.comp hshift).dist (hF.comp measurable_snd))
      (measurable_const.mul measurable_fst.norm)
  have phaseFirst := (Measure.ae_ae_comm
    (μ := (volume : Measure (Boltzmann.Position d)))
    (ν := (volume : Measure (Boltzmann.PhasePoint d))) hset).mp
      (Filter.Eventually.of_forall bound)
  rw [Boltzmann.phasePoint_volume_eq_prod] at phaseFirst
  have velocityFirst := (Measure.measurePreserving_swap
    (μ := (volume : Measure (Boltzmann.Velocity d)))
    (ν := (volume : Measure (Boltzmann.Position d)))).quasiMeasurePreserving.ae phaseFirst
  filter_upwards [Measure.ae_ae_of_ae_prod velocityFirst] with v hv
  filter_upwards [hv] with x hx
  have translated := (measurePreserving_add_right
    (volume : Measure (Boltzmann.Position d)) (-x)).quasiMeasurePreserving.ae hx
  filter_upwards [translated] with y hy
  have hposition : x + (y + -x) = y := by abel
  change dist (F (x + (y + -x), v)) (F (x, v)) ≤ (K : ℝ) * ‖y + -x‖ at hy
  rw [hposition, ← sub_eq_add_neg] at hy
  calc
    _ = dist (F (y, v)) (F (x, v)) := dist_comm _ _
    _ ≤ (K : ℝ) * ‖y - x‖ := hy
    _ = _ := by rw [dist_eq_norm, norm_sub_rev]

/-- For almost every velocity, the measurable original spatial slice has a
unique Lipschitz representative equal to it almost everywhere. Velocity is
only a parameter; this theorem does not assert joint measurable selection. -/
theorem ae_velocity_existsUnique_lipschitzRepresentative_of_translation_bound
    {d : ℕ} {F : Boltzmann.PhasePoint d → ℝ} {K : ℝ≥0}
    (hF : Measurable F)
    (bound : ∀ h : Boltzmann.Position d,
      ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
        dist (F (z.1 + h, z.2)) (F z) ≤ (K : ℝ) * ‖h‖) :
    ∀ᵐ v : Boltzmann.Velocity d ∂volume,
      ∃! G : Boltzmann.Position d → ℝ,
        LipschitzWith K G ∧ G =ᵐ[volume] (fun x : Boltzmann.Position d ↦ F (x, v)) := by
  filter_upwards [ae_velocity_ae_pair_dist_le_of_translation_bound hF bound] with v hv
  exact existsUnique_lipschitzRepresentative_of_ae_pair volume hv

end

end Boltzmann.Estimates

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Estimates MeasureTheory Set
open scoped NNReal ENNReal

noncomputable section

/-- The original source assumptions give a unique spatial Lipschitz
representative of the actual weighted real density for almost every
velocity at each admitted time. Exceptional original point values are not
identified, and no velocity regularity or joint representative is claimed. -/
theorem theoremOneClassical_ae_velocity_existsUnique_weighted_spatial_lipschitzRepresentative
    {d : ℕ} {beta T A B₀ : ℝ} {f : TimeDependentDensity d}
    (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hcover : LatticeBallsCover d) (hbeta : 0 < beta) (hT : 0 ≤ T)
    (bound : maxwellianEssSupBound beta A f T)
    (regularity : Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B₀ f₀)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ᵐ v : Boltzmann.Velocity d ∂volume,
      ∃! G : Boltzmann.Position d → ℝ,
        LipschitzWith (Real.toNNReal (2 * max B₀ 0 *
          Real.exp ((1 + 2 *
            (collisionIncrementGaussianCoefficient beta A (beta / (T + 1)) d).toReal *
              Real.sqrt Real.pi) ^ 2 * t))) G ∧
          G =ᵐ[volume] (fun x : Boltzmann.Position d ↦
            Real.exp (theoremOneDecreasingWeight beta T t * ‖v‖ ^ 2) * (f t (x, v)).toReal) := by
  let L : ℝ := 2 * max B₀ 0 * Real.exp ((1 + 2 *
    (collisionIncrementGaussianCoefficient beta A (beta / (T + 1)) d).toReal *
      Real.sqrt Real.pi) ^ 2 * t)
  let F : Boltzmann.PhasePoint d → ℝ := fun z ↦
    Real.exp (theoremOneDecreasingWeight beta T t * ‖z.2‖ ^ 2) * (f t z).toReal
  have hweight : Measurable (fun z : Boltzmann.PhasePoint d ↦
      Real.exp (theoremOneDecreasingWeight beta T t * ‖z.2‖ ^ 2)) := by fun_prop
  have hF : Measurable F := hweight.mul (solution.measurable_toReal t ht)
  apply ae_velocity_existsUnique_lipschitzRepresentative_of_translation_bound
    (F := F) (K := Real.toNNReal L) hF
  intro h
  have hbound := theoremOneClassical_spatialDensityIncrement_essSup_le_exp_mul_norm
    f₀ solution hcover hbeta hT bound regularity h ht
  filter_upwards [ENNReal.ae_le_essSup (fun z : Boltzmann.PhasePoint d ↦
    maxwellianWeight (theoremOneDecreasingWeight beta T t) z *
      ENNReal.ofReal |spatialDensityIncrement (f t) h z.1 z.2|)] with z hz
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (hz.trans hbound)
  have hdist : dist (F (z.1 + h, z.2)) (F z) =
      Real.exp (theoremOneDecreasingWeight beta T t * ‖z.2‖ ^ 2) *
        |spatialDensityIncrement (f t) h z.1 z.2| := by
    change |Real.exp _ * (f t (z.1 + h, z.2)).toReal -
      Real.exp _ * (f t z).toReal| = _
    rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    rfl
  rw [hdist]
  simpa only [ENNReal.toReal_mul, maxwellianWeight,
    ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_ofReal (abs_nonneg _),
    ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_ofReal', Real.coe_toNNReal', L] using hr

end

end Boltzmann.Main
