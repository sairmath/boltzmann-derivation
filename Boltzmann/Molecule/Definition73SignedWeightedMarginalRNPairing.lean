module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Algebra.Order.Group.MinMax

/-!
# Exact signed pairing with absolutely continuous weighted marginals



For an integrable real source test, its positive and negative weighted
source measures and their measurable pushforwards are finite. If both
pushforwards are absolutely continuous with respect to a sigma-finite
boundary measure, their Radon--Nikodym difference represents pairing
against every bounded measurable real boundary test.

Finiteness and every L1 fact needed for subtraction are derived from source
integrability and boundedness of the boundary test. The source measure
itself need not be finite or sigma-finite. Absolute continuity is an explicit
input here: an application must prove it for its actual weighted marginals,
not merely bound their Radon--Nikodym parts or restrict an ambient AE law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.SignedWeightedMarginalRNPairing

open MeasureTheory Filter
open scoped ENNReal

noncomputable section

private theorem positive_weight_pairing
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite ν]
    (r : α → β) (hr : Measurable r)
    (f : α → ℝ) (hf : Measurable f) (integrableF : Integrable f μ)
    (absolutelyContinuous : (μ.withDensity (fun x => ENNReal.ofReal (f x))).map r ≪ ν)
    (W : β → ℝ) (hW : Measurable W) (C : ℝ) (boundW : ∀ b, |W b| ≤ C) :
    let target := (μ.withDensity (fun x => ENNReal.ofReal (f x))).map r
    Integrable (fun b => W b * (target.rnDeriv ν b).toReal) ν ∧
      Integrable (fun x => max (f x) 0 * W (r x)) μ ∧
      (∫ b, W b * (target.rnDeriv ν b).toReal ∂ν) =
        ∫ x, max (f x) 0 * W (r x) ∂μ := by
  let weighted := μ.withDensity (fun x => ENNReal.ofReal (f x))
  let target := weighted.map r
  letI : IsFiniteMeasure weighted :=
    isFiniteMeasure_withDensity_ofReal integrableF.hasFiniteIntegral
  letI : IsFiniteMeasure target := by
    dsimp only [target]
    infer_instance
  have targetL1 : Integrable W target :=
    (integrable_const C).mono' hW.aestronglyMeasurable
      (Filter.Eventually.of_forall fun b => by
        simpa only [Real.norm_eq_abs] using boundW b)
  have derivativeL1 : Integrable (fun b => (target.rnDeriv ν b).toReal * W b) ν :=
    (integrable_toReal_rnDeriv_mul_iff absolutelyContinuous).mpr targetL1
  have boundaryL1 : Integrable (fun b => W b * (target.rnDeriv ν b).toReal) ν := by
    simpa only [mul_comm] using derivativeL1
  have sourceL1 : Integrable (fun x => max (f x) 0 * W (r x)) μ :=
    integrableF.pos_part.mul_bdd (hW.comp hr).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs] using boundW (r x))
  refine ⟨boundaryL1, sourceL1, ?_⟩
  calc
    _ = ∫ b, (target.rnDeriv ν b).toReal * W b ∂ν := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun b => mul_comm (W b) (target.rnDeriv ν b).toReal
    _ = ∫ b, W b ∂target := integral_toReal_rnDeriv_mul absolutelyContinuous
    _ = ∫ x, W (r x) ∂weighted :=
      integral_map hr.aemeasurable hW.aestronglyMeasurable
    _ = ∫ x, max (f x) 0 * W (r x) ∂μ := by
      change (∫ x, W (r x) ∂μ.withDensity (fun x => ENNReal.ofReal (f x))) = _
      simpa only [ENNReal.toReal_ofReal', smul_eq_mul] using
        (integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
          (fun x => W (r x)))

/-- The two genuine weighted marginals give the exact signed source pairing.
Their finiteness and both sides' positive/negative L1 are derived, not assumed. -/
theorem integrable_and_integral_rnDeriv_difference_eq
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite ν]
    (r : α → β) (hr : Measurable r)
    (q : α → ℝ) (hq : Measurable q) (integrableQ : Integrable q μ)
    (plus_ac : (μ.withDensity (fun x => ENNReal.ofReal (q x))).map r ≪ ν)
    (minus_ac : (μ.withDensity (fun x => ENNReal.ofReal (-q x))).map r ≪ ν)
    (W : β → ℝ) (hW : Measurable W) (C : ℝ) (boundW : ∀ b, |W b| ≤ C) :
    let plus := (μ.withDensity (fun x => ENNReal.ofReal (q x))).map r
    let minus := (μ.withDensity (fun x => ENNReal.ofReal (-q x))).map r
    Integrable (fun b => W b *
      ((plus.rnDeriv ν b).toReal - (minus.rnDeriv ν b).toReal)) ν ∧
      (∫ b, W b * ((plus.rnDeriv ν b).toReal - (minus.rnDeriv ν b).toReal) ∂ν) =
        ∫ x, q x * W (r x) ∂μ := by
  let plus := (μ.withDensity (fun x => ENNReal.ofReal (q x))).map r
  let minus := (μ.withDensity (fun x => ENNReal.ofReal (-q x))).map r
  obtain ⟨positiveL1, sourcePositiveL1, positivePairing⟩ :=
    positive_weight_pairing μ ν r hr q hq integrableQ plus_ac W hW C boundW
  obtain ⟨negativeL1, sourceNegativeL1, negativePairing⟩ :=
    positive_weight_pairing μ ν r hr (fun x => -q x) hq.neg integrableQ.neg
      minus_ac W hW C boundW
  change Integrable (fun b => W b *
    ((plus.rnDeriv ν b).toReal - (minus.rnDeriv ν b).toReal)) ν ∧ _
  constructor
  · apply (positiveL1.sub negativeL1).congr
    exact Filter.Eventually.of_forall fun b => (mul_sub (W b) _ _).symm
  · calc
      _ = ∫ b,
          W b * (plus.rnDeriv ν b).toReal - W b * (minus.rnDeriv ν b).toReal ∂ν := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun b => mul_sub (W b) _ _
      _ = (∫ b, W b * (plus.rnDeriv ν b).toReal ∂ν) -
          (∫ b, W b * (minus.rnDeriv ν b).toReal ∂ν) :=
        integral_sub positiveL1 negativeL1
      _ = (∫ x, max (q x) 0 * W (r x) ∂μ) -
          (∫ x, max (-q x) 0 * W (r x) ∂μ) := by
        rw [positivePairing, negativePairing]
      _ = ∫ x, max (q x) 0 * W (r x) - max (-q x) 0 * W (r x) ∂μ :=
        (integral_sub sourcePositiveL1 sourceNegativeL1).symm
      _ = ∫ x, q x * W (r x) ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by
          dsimp only
          rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]

end

end Boltzmann.Molecule.SignedWeightedMarginalRNPairing
