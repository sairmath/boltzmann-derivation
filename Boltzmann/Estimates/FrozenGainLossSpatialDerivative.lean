module

public import Boltzmann.Estimates.FrozenGainLossFlow
public import Boltzmann.Basic.PhaseSpace
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Genuine spatial derivative of one positive frozen gain--loss step

Source context: locked paper pages 5--7 and 188--189, equation (1.13),
the Duhamel formula (A.6), and the spatial differentiation step after
(A.10). This is a generic coefficient theorem, not an assertion that the
current density already has everywhere spatial derivatives.

The specified coefficient fields and their genuine spatial derivatives
are jointly measurable. Derivative continuity is NOT required. Four
integrable time envelopes hold uniformly on one open spatial neighborhood.
They supply all real and CLM time integrabilities before either parameter
integral is differentiated. Nonnegative frequency bounds each attenuation
factor by one. The conclusion differentiates the literal frozen formula,
without clipping, changing its coefficients, or taking an iteration limit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory Set Filter
open scoped Topology Interval
open intervalIntegral

noncomputable section

variable {d : ℕ}

private theorem integral_time_slice_of_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {F : Position d × ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (hF : Measurable F) {b : ℝ → ℝ} (hb : IntervalIntegrable b volume 0 t)
    (x : Position d) (hbound : ∀ s ∈ Icc 0 t, ‖F (x, s)‖ ≤ b s) :
    IntervalIntegrable (fun s => F (x, s)) volume 0 t := by
  apply hb.mono_fun' ((hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
  rw [uIoc_of_le ht]
  exact (ae_restrict_iff' measurableSet_Ioc).2
    (Eventually.of_forall fun s hs => hbound s ⟨hs.1.le, hs.2⟩)

private theorem integral_time_primitive_spec
    {F : Position d × ℝ → ℝ}
    {D : Position d × ℝ → Position d →L[ℝ] ℝ}
    {t : ℝ} (ht : 0 ≤ t) {U : Set (Position d)} (hU : IsOpen U)
    (hF : Measurable F) (hD : Measurable D)
    {b bD : ℝ → ℝ} (hb : IntervalIntegrable b volume 0 t)
    (hbD : IntervalIntegrable bD volume 0 t)
    (hbound : ∀ x ∈ U, ∀ s ∈ Icc 0 t, ‖F (x, s)‖ ≤ b s)
    (hboundD : ∀ x ∈ U, ∀ s ∈ Icc 0 t, ‖D (x, s)‖ ≤ bD s)
    (hder : ∀ x ∈ U, ∀ s ∈ Icc 0 t,
      HasFDerivAt (fun y => F (y, s)) (D (x, s)) x)
    {x : Position d} (hx : x ∈ U) {s : ℝ} (hs : s ∈ Icc 0 t) :
    IntervalIntegrable (fun r => F (x, r)) volume s t ∧
      IntervalIntegrable (fun r => D (x, r)) volume s t ∧
      HasFDerivAt (fun y => ∫ r in s..t, F (y, r))
        (∫ r in s..t, D (x, r)) x := by
  have hsub : uIcc s t ⊆ uIcc 0 t := by
    rw [uIcc_of_le hs.2, uIcc_of_le ht]
    exact Icc_subset_Icc hs.1 le_rfl
  have hfi := (integral_time_slice_of_bound ht hF hb x (hbound x hx)).mono_set hsub
  have hdi := (integral_time_slice_of_bound ht hD hbD x (hboundD x hx)).mono_set hsub
  refine ⟨hfi, hdi, ?_⟩
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (F := fun y r => F (y, r)) (F' := fun y r => D (y, r)) (hU.mem_nhds hx)
    (Eventually.of_forall fun y =>
      (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    hfi ((hD.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    ?_ (hbD.mono_set hsub) ?_
  · rw [uIoc_of_le hs.2]
    exact (ae_restrict_iff' measurableSet_Ioc).2
      (Eventually.of_forall fun r hr y hy => hboundD y hy r ⟨hs.1.trans hr.1.le, hr.2⟩)
  · rw [uIoc_of_le hs.2]
    exact (ae_restrict_iff' measurableSet_Ioc).2
      (Eventually.of_forall fun r hr y hy => hder y hy r ⟨hs.1.trans hr.1.le, hr.2⟩)

private theorem continuousOn_time_tail_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ → E} {t : ℝ} (ht : 0 ≤ t) (hF : IntervalIntegrable F volume 0 t) :
    ContinuousOn (fun s => ∫ r in s..t, F r) (Icc 0 t) := by
  have hc := (continuousOn_primitive_interval' hF (right_mem_uIcc : t ∈ uIcc 0 t)).neg
  change ContinuousOn (fun s => -(∫ r in t..s, F r)) (uIcc 0 t) at hc
  simpa only [uIcc_of_le ht, integral_symm t] using hc

/-- One literal frozen step has the genuine displayed spatial derivative.
Joint measurability and integrable neighborhood envelopes are explicit;
no continuity of either derivative field is assumed. All inner value and
derivative integrals, and both outer gain integrals, are proved integrable
as part of the conclusion before their derivatives are used. -/
theorem hasFDerivAt_frozenGainLossFlow_of_integrable_spatial_derivatives
    {t : ℝ} (ht : 0 ≤ t) {U : Set (Position d)} (hU : IsOpen U)
    {x : Position d} (hx : x ∈ U) {a : Position d → ℝ}
    {Da : Position d →L[ℝ] ℝ} (ha : HasFDerivAt a Da x)
    {nu G : Position d × ℝ → ℝ}
    {Dnu DG : Position d × ℝ → Position d →L[ℝ] ℝ}
    (hnu : Measurable nu) (hG : Measurable G)
    (hDnu : Measurable Dnu) (hDG : Measurable DG)
    {bnu bG bDnu bDG : ℝ → ℝ}
    (hbn : IntervalIntegrable bnu volume 0 t)
    (hbg : IntervalIntegrable bG volume 0 t)
    (hbdn : IntervalIntegrable bDnu volume 0 t)
    (hbdg : IntervalIntegrable bDG volume 0 t)
    (hnuBound : ∀ y ∈ U, ∀ s ∈ Icc 0 t, ‖nu (y, s)‖ ≤ bnu s)
    (hGBound : ∀ y ∈ U, ∀ s ∈ Icc 0 t, ‖G (y, s)‖ ≤ bG s)
    (hDnuBound : ∀ y ∈ U, ∀ s ∈ Icc 0 t, ‖Dnu (y, s)‖ ≤ bDnu s)
    (hDGBound : ∀ y ∈ U, ∀ s ∈ Icc 0 t, ‖DG (y, s)‖ ≤ bDG s)
    (hnuNonneg : ∀ y ∈ U, ∀ s ∈ Icc 0 t, 0 ≤ nu (y, s))
    (hnuDer : ∀ y ∈ U, ∀ s ∈ Icc 0 t,
      HasFDerivAt (fun z => nu (z, s)) (Dnu (y, s)) y)
    (hGDer : ∀ y ∈ U, ∀ s ∈ Icc 0 t,
      HasFDerivAt (fun z => G (z, s)) (DG (y, s)) y) :
    let E := fun y s => Real.exp (-(∫ r in s..t, nu (y, r)))
    let J := fun y s => ∫ r in s..t, Dnu (y, r)
    let H := fun y s => E y s * G (y, s)
    let DH := fun y s => E y s • DG (y, s) - (E y s * G (y, s)) • J y s
    (∀ s ∈ Icc 0 t, IntervalIntegrable (fun r => nu (x, r)) volume s t ∧
      IntervalIntegrable (fun r => Dnu (x, r)) volume s t) ∧
      IntervalIntegrable (H x) volume 0 t ∧
      IntervalIntegrable (DH x) volume 0 t ∧
      HasFDerivAt (fun y => frozenGainLossFlow (a y)
        (fun s => nu (y, s)) (fun s => G (y, s)) t)
        (E x 0 • Da - (E x 0 * a x) • J x 0 + ∫ s in (0 : ℝ)..t, DH x s) x := by
  dsimp only
  let E := fun y s => Real.exp (-(∫ r in s..t, nu (y, r)))
  let J := fun y s => ∫ r in s..t, Dnu (y, r)
  let H := fun y s => E y s * G (y, s)
  let DH := fun y s => E y s • DG (y, s) - (E y s * G (y, s)) • J y s
  let L : ℝ := ∫ s in (0 : ℝ)..t, bDnu s
  have hzero : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  have hspec (y : Position d) (hy : y ∈ U) (s : ℝ) (hs : s ∈ Icc 0 t) :=
    integral_time_primitive_spec ht hU hnu hDnu hbn hbdn hnuBound hDnuBound hnuDer hy hs
  have hnInt (y : Position d) (hy : y ∈ U) := (hspec y hy 0 hzero).1
  have hdnInt (y : Position d) (hy : y ∈ U) := (hspec y hy 0 hzero).2.1
  have hEcont (y : Position d) (hy : y ∈ U) : ContinuousOn (E y) (Icc 0 t) :=
    (continuousOn_time_tail_integral ht (hnInt y hy)).neg.rexp
  have hJcont (y : Position d) (hy : y ∈ U) : ContinuousOn (J y) (Icc 0 t) :=
    continuousOn_time_tail_integral ht (hdnInt y hy)
  have hEbound (y : Position d) (hy : y ∈ U) (s : ℝ) (hs : s ∈ Icc 0 t) :
      0 ≤ E y s ∧ E y s ≤ 1 := by
    refine ⟨Real.exp_nonneg _, ?_⟩
    apply Real.exp_le_one_iff.mpr
    exact neg_nonpos.mpr (integral_nonneg hs.2 (fun r hr =>
      hnuNonneg y hy r ⟨hs.1.trans hr.1, hr.2⟩))
  have hbnNonneg (s : ℝ) (hs : s ∈ Icc 0 t) : 0 ≤ bDnu s :=
    (norm_nonneg _).trans (hDnuBound x hx s hs)
  have hL : 0 ≤ L := integral_nonneg ht hbnNonneg
  have hJbound (y : Position d) (hy : y ∈ U) (s : ℝ) (hs : s ∈ Icc 0 t) :
      ‖J y s‖ ≤ L := by
    have hsub : uIcc s t ⊆ uIcc 0 t := by
      rw [uIcc_of_le hs.2, uIcc_of_le ht]
      exact Icc_subset_Icc hs.1 le_rfl
    calc
      _ ≤ ∫ r in s..t, bDnu r := intervalIntegral.norm_integral_le_of_norm_le hs.2
        (Eventually.of_forall fun r hr => hDnuBound y hy r ⟨hs.1.trans hr.1.le, hr.2⟩)
        (hbdn.mono_set hsub)
      _ ≤ L := integral_mono_interval hs.1 hs.2 le_rfl
        ((ae_restrict_iff' measurableSet_Ioc).2
          (Eventually.of_forall fun r hr => hbnNonneg r ⟨hr.1.le, hr.2⟩)) hbdn
  have hEmeas (y : Position d) (hy : y ∈ U) :
      AEStronglyMeasurable (E y) (volume.restrict (uIoc 0 t)) := by
    rw [uIoc_of_le ht]
    exact ((hEcont y hy).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hJmeas (y : Position d) (hy : y ∈ U) :
      AEStronglyMeasurable (J y) (volume.restrict (uIoc 0 t)) := by
    rw [uIoc_of_le ht]
    exact ((hJcont y hy).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hHmeas (y : Position d) (hy : y ∈ U) :
      AEStronglyMeasurable (H y) (volume.restrict (uIoc 0 t)) :=
    (hEmeas y hy).mul ((hG.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
  have hDHmeas (y : Position d) (hy : y ∈ U) :
      AEStronglyMeasurable (DH y) (volume.restrict (uIoc 0 t)) :=
    ((hEmeas y hy).smul ((hDG.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)).sub
      ((hHmeas y hy).smul (hJmeas y hy))
  have hHbound (y : Position d) (hy : y ∈ U) (s : ℝ) (hs : s ∈ Icc 0 t) :
      ‖H y s‖ ≤ bG s := by
    calc
      _ = E y s * ‖G (y, s)‖ := by
        dsimp only [H]
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hEbound y hy s hs).1]
      _ ≤ 1 * bG s := mul_le_mul (hEbound y hy s hs).2 (hGBound y hy s hs)
        (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hDHbound (y : Position d) (hy : y ∈ U) (s : ℝ) (hs : s ∈ Icc 0 t) :
      ‖DH y s‖ ≤ bDG s + bG s * L := by
    calc
      _ ≤ ‖E y s • DG (y, s)‖ + ‖H y s • J y s‖ := norm_sub_le _ _
      _ = E y s * ‖DG (y, s)‖ + ‖H y s‖ * ‖J y s‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hEbound y hy s hs).1]
      _ ≤ 1 * bDG s + bG s * L := add_le_add
        (mul_le_mul (hEbound y hy s hs).2 (hDGBound y hy s hs) (norm_nonneg _) zero_le_one)
        (mul_le_mul (hHbound y hy s hs) (hJbound y hy s hs) (norm_nonneg _)
          ((norm_nonneg _).trans (hGBound y hy s hs)))
      _ = _ := by rw [one_mul]
  have hHint (y : Position d) (hy : y ∈ U) : IntervalIntegrable (H y) volume 0 t := by
    apply hbg.mono_fun' (hHmeas y hy)
    rw [uIoc_of_le ht]
    exact (ae_restrict_iff' measurableSet_Ioc).2
      (Eventually.of_forall fun s hs => hHbound y hy s ⟨hs.1.le, hs.2⟩)
  have hDHenv : IntervalIntegrable (fun s => bDG s + bG s * L) volume 0 t :=
    hbdg.add (hbg.mul_const L)
  have hDHint : IntervalIntegrable (DH x) volume 0 t := by
    apply hDHenv.mono_fun' (hDHmeas x hx)
    rw [uIoc_of_le ht]
    exact (ae_restrict_iff' measurableSet_Ioc).2
      (Eventually.of_forall fun s hs => hDHbound x hx s ⟨hs.1.le, hs.2⟩)
  have hHder (y : Position d) (hy : y ∈ U) (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasFDerivAt (fun z => H z s) (DH y s) y := by
    have hh := ((hspec y hy s hs).2.2.neg.exp).mul (hGDer y hy s hs)
    apply hh.congr_fderiv
    dsimp only [E, J, DH]
    module
  have hOuter : HasFDerivAt (fun y => ∫ s in (0 : ℝ)..t, H y s)
      (∫ s in (0 : ℝ)..t, DH x s) x := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le'' (hU.mem_nhds hx)
      (Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => hHmeas y hy)
      (hHint x hx) (hDHmeas x hx) ?_ hDHenv ?_
    · rw [uIoc_of_le ht]
      exact (ae_restrict_iff' measurableSet_Ioc).2
        (Eventually.of_forall fun s hs y hy => hDHbound y hy s ⟨hs.1.le, hs.2⟩)
    · rw [uIoc_of_le ht]
      exact (ae_restrict_iff' measurableSet_Ioc).2
        (Eventually.of_forall fun s hs y hy => hHder y hy s ⟨hs.1.le, hs.2⟩)
  refine ⟨fun s hs => ⟨(hspec x hx s hs).1, (hspec x hx s hs).2.1⟩,
    hHint x hx, hDHint, ?_⟩
  have hFirst := ((hspec x hx 0 hzero).2.2.neg.exp).mul ha
  have hAll := hFirst.add hOuter
  apply hAll.congr_fderiv
  module

end

end Boltzmann.Kinetic
