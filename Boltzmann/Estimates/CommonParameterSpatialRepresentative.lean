module

public import Boltzmann.Basic.Measure
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Boltzmann.Estimates.LipschitzBallAverage

/-!
# Joint selection preserving every outer parameter slice

Source context: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, and the spatial-representative prerequisite following (A.5).
The bad set is a measurable null hull in the measured parameter alone.
The outer parameter has no measure at all. Each good measured parameter
admits spatial Lipschitz representatives for EVERY outer parameter.

Masked shrinking-ball averages prove section measurability, and spatial
continuity proves joint measurability. Fubini is then applied separately
at each outer parameter. No outer-parameter slice is discarded, and no
measurability of arbitrary choice or uncountable AE intersection is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

noncomputable section

/-- Joint measurable selection with a common null set only in the measured
parameter, preserving AE equality at EVERY outer parameter. No measure or
topology on the outer parameter is required. -/
theorem exists_measurable_spatialLipschitz_representative_forall_parameter
    {d : ℕ} {ι Ω : Type*} [MeasurableSpace ι] [MeasurableSpace Ω]
    (ν : Measure Ω) [SFinite ν]
    {F : Boltzmann.Position d × (ι × Ω) → ℝ} {K : ℝ≥0}
    (hF : Measurable F)
    (slices : ∀ᵐ v ∂ν, ∀ t : ι, ∃ g : Boltzmann.Position d → ℝ,
      LipschitzWith K g ∧
        g =ᵐ[volume] (fun x : Boltzmann.Position d ↦ F (x, (t, v)))) :
    ∃ G : Boltzmann.Position d × (ι × Ω) → ℝ,
      Measurable G ∧
        (∀ t : ι,
          (fun z : Boltzmann.Position d × Ω ↦ G (z.1, (t, z.2)))
            =ᵐ[(volume : Measure (Boltzmann.Position d)).prod ν]
              (fun z : Boltzmann.Position d × Ω ↦ F (z.1, (t, z.2)))) ∧
        (∀ t : ι, ∀ v : Ω,
          LipschitzWith K (fun x : Boltzmann.Position d ↦ G (x, (t, v)))) ∧
        ∃ N : Set Ω, MeasurableSet N ∧ ν N = 0 ∧
          ∀ v ∈ N, ∀ t : ι, ∀ x : Boltzmann.Position d, G (x, (t, v)) = 0 := by
  classical
  have hbad : ν {v : Ω | ¬∀ t : ι, ∃ g : Boltzmann.Position d → ℝ,
      LipschitzWith K g ∧
        g =ᵐ[volume] (fun x : Boltzmann.Position d ↦ F (x, (t, v)))} = 0 := slices
  obtain ⟨N, hbadN, hNmeas, hNnull⟩ := exists_measurable_superset_of_null hbad
  have hexists (v : Ω) (hv : v ∉ N) : ∀ t : ι, ∃ g : Boltzmann.Position d → ℝ,
      LipschitzWith K g ∧
        g =ᵐ[volume] (fun x : Boltzmann.Position d ↦ F (x, (t, v))) := by
    by_contra hnot
    exact hv (hbadN hnot)
  let R : (ι × Ω) → Boltzmann.Position d → ℝ := fun p ↦
    if hv : p.2 ∈ N then fun _ ↦ 0 else Classical.choose (hexists p.2 hv p.1)
  have hRlip (p : ι × Ω) : LipschitzWith K (R p) := by
    by_cases hv : p.2 ∈ N
    · simpa only [R, dite_eq_left hv] using
        (LipschitzWith.const (0 : ℝ)).weaken (show 0 ≤ K from bot_le)
    · simpa only [R, dite_eq_right hv] using (Classical.choose_spec (hexists p.2 hv p.1)).1
  have hReq (p : ι × Ω) (hv : p.2 ∉ N) :
      R p =ᵐ[volume] (fun x : Boltzmann.Position d ↦ F (x, p)) := by
    simpa only [R, dite_eq_right hv] using (Classical.choose_spec (hexists p.2 hv p.1)).2
  have hRsection (x : Boltzmann.Position d) : Measurable (fun p : ι × Ω ↦ R p x) := by
    let E : Set (ι × Ω) := {p | p.2 ∉ N}
    have hE : MeasurableSet E := hNmeas.compl.preimage measurable_snd
    let a : ℕ → (ι × Ω) → ℝ := fun n ↦ E.indicator (fun p ↦
      ⨍ y in Metric.closedBall x (((n : ℝ) + 1)⁻¹), F (y, p) ∂volume)
    have ha (n : ℕ) : Measurable (a n) := by
      have hintegral : Measurable (fun p : ι × Ω ↦
          ∫ y in Metric.closedBall x (((n : ℝ) + 1)⁻¹), F (y, p) ∂volume) :=
        (hF.stronglyMeasurable.integral_prod_left'
          (μ := (volume : Measure (Boltzmann.Position d)).restrict
            (Metric.closedBall x (((n : ℝ) + 1)⁻¹)))).measurable
      have havg : Measurable (fun p : ι × Ω ↦
          ⨍ y in Metric.closedBall x (((n : ℝ) + 1)⁻¹), F (y, p) ∂volume) := by
        simp_rw [setAverage_eq, smul_eq_mul]
        exact measurable_const.mul hintegral
      exact havg.indicator hE
    have hlim (p : ι × Ω) : Tendsto (fun n : ℕ ↦ a n p) atTop (𝓝 (R p x)) := by
      by_cases hv : p.2 ∈ N
      · have hp : p ∉ E := fun hp ↦ hp hv
        simpa only [a, indicator_of_notMem hp, R, dite_eq_left hv] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))
      · have havg := tendsto_setAverage_closedBall_of_ae_eq (hRlip p) (hReq p hv).symm x
        simpa only [a, indicator_of_mem (show p ∈ E from hv)] using havg
    exact measurable_of_tendsto_metrizable ha (tendsto_pi_nhds.mpr hlim)
  let G : Boltzmann.Position d × (ι × Ω) → ℝ := fun p ↦ R p.2 p.1
  have hG : Measurable G := measurable_uncurry_of_continuous_of_measurable
    (fun p : ι × Ω ↦ (hRlip p).continuous) hRsection
  have hNae : ∀ᵐ v ∂ν, v ∉ N := measure_eq_zero_iff_ae_notMem.mp hNnull
  have hGF (t : ι) :
      (fun z : Boltzmann.Position d × Ω ↦ G (z.1, (t, z.2)))
        =ᵐ[(volume : Measure (Boltzmann.Position d)).prod ν]
          (fun z : Boltzmann.Position d × Ω ↦ F (z.1, (t, z.2))) := by
    have heach : ∀ᵐ v ∂ν, ∀ᵐ x : Boltzmann.Position d ∂volume,
        G (x, (t, v)) = F (x, (t, v)) := hNae.mono fun v hv ↦ hReq (t, v) hv
    have hm : Measurable (fun p : Ω × Boltzmann.Position d ↦ (p.2, (t, p.1))) :=
      measurable_snd.prodMk (measurable_const.prodMk measurable_fst)
    have hset : MeasurableSet {p : Ω × Boltzmann.Position d |
        G (p.2, (t, p.1)) = F (p.2, (t, p.1))} :=
      measurableSet_eq_fun (hG.comp hm) (hF.comp hm)
    have hproduct := (Measure.ae_prod_iff_ae_ae
      (μ := ν) (ν := (volume : Measure (Boltzmann.Position d))) hset).mpr heach
    exact (Measure.measurePreserving_swap
      (μ := (volume : Measure (Boltzmann.Position d))) (ν := ν)).quasiMeasurePreserving.ae hproduct
  refine ⟨G, hG, hGF, fun t v ↦ hRlip (t, v), N, hNmeas, hNnull, ?_⟩
  intro v hv t x
  simp only [G, R, dite_eq_left hv]

end

end Boltzmann.Estimates
