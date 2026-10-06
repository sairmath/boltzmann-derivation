module

public import Boltzmann.Basic.Measure
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Boltzmann.Estimates.LipschitzBallAverage

/-!
# Jointly measurable spatial Lipschitz representatives

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189. This is an exact representation bridge, not an identification
of the original exceptional values or a modification of the solution class.

The parameter is an arbitrary measurable space with an s-finite measure.
An almost-everywhere family of spatial Lipschitz representatives is first
restricted to the complement of a measurable null hull of the bad-parameter
set. Its representatives are chosen there and set to zero on that hull.
Measurability is then PROVED: at each fixed spatial point, measurable
normalized shrinking-ball averages of the original function, with the same
null hull zeroed out, converge to the chosen value. Spatial continuity and
these measurable parameter sections give joint measurability by the actual
Caratheodory theorem. Only afterward does measurable Fubini prove joint
almost-everywhere equality to the original function.

No uncountable intersection of full-measure sets, measurable-choice axiom,
parameter continuity, original pointwise equality, or propagated ordinary
Bol norm is assumed. The parameter-space generality alone does not assert
that any new time-dependent representative solves the original equation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

noncomputable section

/-- A measurable function whose spatial slices have Lipschitz
representatives almost everywhere has a genuinely jointly measurable
representative, spatially Lipschitz for every parameter after zeroing a
measurable null set. The original function is unchanged only almost everywhere. -/
theorem exists_measurable_spatialLipschitz_representative
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [SFinite ν]
    {F : Boltzmann.Position d × Ω → ℝ} {K : ℝ≥0}
    (hF : Measurable F)
    (slices : ∀ᵐ v ∂ν, ∃ g : Boltzmann.Position d → ℝ,
      LipschitzWith K g ∧ g =ᵐ[volume] (fun x : Boltzmann.Position d ↦ F (x, v))) :
    ∃ G : Boltzmann.Position d × Ω → ℝ,
      Measurable G ∧ G =ᵐ[(volume : Measure (Boltzmann.Position d)).prod ν] F ∧
        (∀ v : Ω, LipschitzWith K (fun x : Boltzmann.Position d ↦ G (x, v))) ∧
          ∃ N : Set Ω, MeasurableSet N ∧ ν N = 0 ∧
            ∀ v ∈ N, ∀ x : Boltzmann.Position d, G (x, v) = 0 := by
  classical
  have hbad : ν {v : Ω | ¬∃ g : Boltzmann.Position d → ℝ,
      LipschitzWith K g ∧ g =ᵐ[volume] (fun x : Boltzmann.Position d ↦ F (x, v))} = 0 :=
    slices
  obtain ⟨N, hbadN, hNmeas, hNnull⟩ := exists_measurable_superset_of_null hbad
  have hexists (v : Ω) (hv : v ∉ N) : ∃ g : Boltzmann.Position d → ℝ,
      LipschitzWith K g ∧ g =ᵐ[volume] (fun x : Boltzmann.Position d ↦ F (x, v)) := by
    by_contra hnot
    exact hv (hbadN hnot)
  let R : Ω → Boltzmann.Position d → ℝ := fun v ↦
    if hv : v ∈ N then fun _ ↦ 0 else Classical.choose (hexists v hv)
  have hRlip (v : Ω) : LipschitzWith K (R v) := by
    by_cases hv : v ∈ N
    · simpa only [R, dite_eq_left hv] using (LipschitzWith.const (0 : ℝ)).weaken (show 0 ≤ K from bot_le)
    · simpa only [R, dite_eq_right hv] using (Classical.choose_spec (hexists v hv)).1
  have hReq (v : Ω) (hv : v ∉ N) :
      R v =ᵐ[volume] (fun x : Boltzmann.Position d ↦ F (x, v)) := by
    simpa only [R, dite_eq_right hv] using (Classical.choose_spec (hexists v hv)).2
  have hRsection (x : Boltzmann.Position d) : Measurable (fun v : Ω ↦ R v x) := by
    let a : ℕ → Ω → ℝ := fun n ↦ Nᶜ.indicator (fun v ↦
      ⨍ y in Metric.closedBall x (((n : ℝ) + 1)⁻¹), F (y, v) ∂volume)
    have ha (n : ℕ) : Measurable (a n) := by
      have hintegral : Measurable (fun v : Ω ↦
          ∫ y in Metric.closedBall x (((n : ℝ) + 1)⁻¹), F (y, v) ∂volume) :=
        (hF.stronglyMeasurable.integral_prod_left'
          (μ := (volume : Measure (Boltzmann.Position d)).restrict
            (Metric.closedBall x (((n : ℝ) + 1)⁻¹)))).measurable
      have havg : Measurable (fun v : Ω ↦
          ⨍ y in Metric.closedBall x (((n : ℝ) + 1)⁻¹), F (y, v) ∂volume) := by
        simp_rw [setAverage_eq, smul_eq_mul]
        exact measurable_const.mul hintegral
      exact havg.indicator hNmeas.compl
    have hlim (v : Ω) : Tendsto (fun n : ℕ ↦ a n v) atTop (𝓝 (R v x)) := by
      by_cases hv : v ∈ N
      · have hv' : v ∉ Nᶜ := by simpa only [mem_compl_iff, not_not] using hv
        simpa only [a, indicator_of_notMem hv', R, dite_eq_left hv]
          using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))
      · have havg := tendsto_setAverage_closedBall_of_ae_eq (hRlip v) (hReq v hv).symm x
        simpa only [a, indicator_of_mem (show v ∈ Nᶜ from hv)] using havg
    exact measurable_of_tendsto_metrizable ha (tendsto_pi_nhds.mpr hlim)
  let G : Boltzmann.Position d × Ω → ℝ := fun p ↦ R p.2 p.1
  have hG : Measurable G := measurable_uncurry_of_continuous_of_measurable
    (fun v : Ω ↦ (hRlip v).continuous) hRsection
  have hNae : ∀ᵐ v ∂ν, v ∉ N := measure_eq_zero_iff_ae_notMem.mp hNnull
  have heach : ∀ᵐ v ∂ν, ∀ᵐ x : Boltzmann.Position d ∂volume, G (x, v) = F (x, v) :=
    hNae.mono fun v hv ↦ hReq v hv
  have hset : MeasurableSet {p : Ω × Boltzmann.Position d | G (p.2, p.1) = F (p.2, p.1)} :=
    measurableSet_eq_fun (hG.comp measurable_swap) (hF.comp measurable_swap)
  have hproduct := (Measure.ae_prod_iff_ae_ae
    (μ := ν) (ν := (volume : Measure (Boltzmann.Position d))) hset).mpr heach
  have hGF : G =ᵐ[(volume : Measure (Boltzmann.Position d)).prod ν] F :=
    (Measure.measurePreserving_swap
      (μ := (volume : Measure (Boltzmann.Position d))) (ν := ν)).quasiMeasurePreserving.ae hproduct
  refine ⟨G, hG, hGF, hRlip, N, hNmeas, hNnull, ?_⟩
  intro v hv x
  simp only [G, R, dite_eq_left hv]

end

end Boltzmann.Estimates
