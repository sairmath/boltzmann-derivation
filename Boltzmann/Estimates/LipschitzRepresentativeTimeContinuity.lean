module

public import Boltzmann.Basic.PhaseSpace

/-!
# Every-position continuity of uniformly spatial-Lipschitz representatives

A common spatial Lipschitz constant extends almost-everywhere sequential
convergence to every Euclidean position. Consequently, spatial representatives
of a family with almost-everywhere continuous parameter sections have
continuous parameter sections at every position, on a sequential parameter
space. No parameter measure or joint measurability is assumed, and no
almost-everywhere velocity statement is upgraded to every velocity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Filter Topology
open scoped NNReal

namespace Boltzmann.Estimates

/-- Uniform spatial Lipschitz control extends an almost-everywhere sequence
limit to every position. This includes dimension zero and zero Lipschitz
constant, without any measurability premise on the approximating functions. -/
theorem tendsto_everywhere_of_ae_tendsto_uniform_lipschitz
    {d : ℕ} {F : ℕ → Position d → ℝ} {G : Position d → ℝ} {K : ℝ≥0}
    (hF : ∀ n, LipschitzWith K (F n)) (hG : LipschitzWith K G)
    (hlim : ∀ᵐ y ∂volume, Tendsto (fun n ↦ F n y) atTop (𝓝 (G y)))
    (x : Position d) : Tendsto (fun n ↦ F n x) atTop (𝓝 (G x)) := by
  have hdense := (volume : Measure (Position d)).dense_of_ae hlim
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := hdense.exists_dist_lt x
    (by positivity : 0 < ε / (4 * ((K : ℝ) + 1)))
  have hsmall : (K : ℝ) * dist x y < ε / 4 := by
    have hmul := (lt_div_iff₀ (by positivity : 0 < 4 * ((K : ℝ) + 1))).mp hxy
    nlinarith [dist_nonneg (x := x) (y := y)]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hy (ε / 2) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have htri : dist (F n x) (G x) ≤
      dist (F n x) (F n y) + dist (F n y) (G y) + dist (G y) (G x) := by
    linarith [dist_triangle (F n x) (G y) (G x),
      dist_triangle (F n x) (F n y) (G y)]
  have hleft := (hF n).dist_le_mul x y
  have hright := hG.dist_le_mul y x
  rw [dist_comm y x] at hright
  have hmid := hN n hn
  nlinarith

/-- Each-parameter almost-everywhere equality to uniformly spatial-Lipschitz
representatives, together with a common almost-everywhere set of continuous
parameter sections, implies continuity of every representative section.
Only countably many equality events are used for each convergent sequence;
the parameter space carries no measure. -/
theorem continuous_parameter_of_ae_eq_uniform_spatial_lipschitz
    {d : ℕ} {ι : Type*} [TopologicalSpace ι] [SequentialSpace ι]
    {R F : ι → Position d → ℝ} {K : ℝ≥0}
    (hR : ∀ t, LipschitzWith K (R t))
    (heq : ∀ t, R t =ᵐ[volume] F t)
    (hF : ∀ᵐ x ∂volume, Continuous (fun t ↦ F t x))
    (x : Position d) : Continuous (fun t ↦ R t x) := by
  apply continuous_iff_seqContinuous.mpr
  intro u t hu
  apply tendsto_everywhere_of_ae_tendsto_uniform_lipschitz
    (fun n ↦ hR (u n)) (hR t) _ x
  filter_upwards [heq t, ae_all_iff.mpr (fun n ↦ heq (u n)), hF] with y htarget hseq hc
  have hconv := (hc.tendsto t).comp hu
  rw [htarget]
  exact hconv.congr' (Eventually.of_forall fun n ↦ (hseq n).symm)

end Boltzmann.Estimates
