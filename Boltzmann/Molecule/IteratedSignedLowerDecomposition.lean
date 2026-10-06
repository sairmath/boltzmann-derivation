module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Signed iterated integral from its two finite nonnegative lower integrals

The algebraic step used after the original
weighted-boundary identities in Definition 7.3(4) and Proposition 9.3(1).
Each actual inner real test is integrable. The two outer real profiles
of its positive and negative parts are integrable as well. These facts
justify every lower-to-real conversion and subtraction; no globally
finite source measure or interchange of dependent measures is used.

The positive part is taken BEFORE the inner integration, not afterwards.
The original-source consumer must derive all three integrability inputs
from its already proved actual-kernel estimates. This lemma alone is not
a physical-source identity or an unconditional collision estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.IteratedSignedLowerDecomposition

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- Genuine inner and two nonnegative outer integrability facts give the
signed double integral as the difference of the two finite lower values. -/
theorem integrable_and_integral_integral_eq_toReal_pos_sub_neg
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : α → Measure β) (q : α → β → ℝ)
    (hinner : ∀ a, Integrable (q a) (ν a))
    (hpos : Integrable (fun a => ∫ b, max (q a b) 0 ∂ν a) μ)
    (hneg : Integrable (fun a => ∫ b, max (-q a b) 0 ∂ν a) μ) :
    Integrable (fun a => ∫ b, q a b ∂ν a) μ ∧
      (∫ a, ∫ b, q a b ∂ν a ∂μ) =
        (∫⁻ a, ∫⁻ b, ENNReal.ofReal (q a b) ∂ν a ∂μ).toReal -
        (∫⁻ a, ∫⁻ b, ENNReal.ofReal (-q a b) ∂ν a ∂μ).toReal := by
  let P := fun a => ∫ b, max (q a b) 0 ∂ν a
  let N := fun a => ∫ b, max (-q a b) 0 ∂ν a
  have pos_nonnegative (a : α) : 0 ≤ P a := integral_nonneg (fun _ => le_max_right _ _)
  have neg_nonnegative (a : α) : 0 ≤ N a := integral_nonneg (fun _ => le_max_right _ _)
  have inner_decomposition (a : α) : (∫ b, q a b ∂ν a) = P a - N a := by
    have pointwise : q a = fun b => max (q a b) 0 - max (-q a b) 0 := by
      funext b
      by_cases sign : 0 ≤ q a b
      · rw [max_eq_left sign, max_eq_right (neg_nonpos.mpr sign), sub_zero]
      · have sign' : q a b ≤ 0 := le_of_not_ge sign
        rw [max_eq_right sign', max_eq_left (neg_nonneg.mpr sign')]
        ring
    calc
      _ = ∫ b, max (q a b) 0 - max (-q a b) 0 ∂ν a := by rw [← pointwise]
      _ = P a - N a := integral_sub (hinner a).pos_part (hinner a).neg_part
  have positive_conversion (a : α) : ENNReal.ofReal (P a) =
      ∫⁻ b, ENNReal.ofReal (q a b) ∂ν a := by
    have conversion := ofReal_integral_eq_lintegral_ofReal (hinner a).pos_part
      (Filter.Eventually.of_forall (fun b => le_max_right (q a b) 0))
    simpa only [P, ENNReal.ofReal_max, ENNReal.ofReal_zero, max_zero] using conversion
  have negative_conversion (a : α) : ENNReal.ofReal (N a) =
      ∫⁻ b, ENNReal.ofReal (-q a b) ∂ν a := by
    have conversion := ofReal_integral_eq_lintegral_ofReal (hinner a).neg_part
      (Filter.Eventually.of_forall (fun b => le_max_right (-q a b) 0))
    simpa only [N, ENNReal.ofReal_max, ENNReal.ofReal_zero, max_zero] using conversion
  have outer_positive : ENNReal.ofReal (∫ a, P a ∂μ) =
      ∫⁻ a, ∫⁻ b, ENNReal.ofReal (q a b) ∂ν a ∂μ := by
    calc
      _ = ∫⁻ a, ENNReal.ofReal (P a) ∂μ :=
        ofReal_integral_eq_lintegral_ofReal hpos (Filter.Eventually.of_forall pos_nonnegative)
      _ = _ := lintegral_congr positive_conversion
  have outer_negative : ENNReal.ofReal (∫ a, N a ∂μ) =
      ∫⁻ a, ∫⁻ b, ENNReal.ofReal (-q a b) ∂ν a ∂μ := by
    calc
      _ = ∫⁻ a, ENNReal.ofReal (N a) ∂μ :=
        ofReal_integral_eq_lintegral_ofReal hneg (Filter.Eventually.of_forall neg_nonnegative)
      _ = _ := lintegral_congr negative_conversion
  have decomposition : (fun a => ∫ b, q a b ∂ν a) = fun a => P a - N a :=
    funext inner_decomposition
  refine ⟨?_, ?_⟩
  · rw [decomposition]
    exact hpos.sub hneg
  · rw [decomposition, integral_sub hpos hneg, ← outer_positive, ← outer_negative,
      ENNReal.toReal_ofReal (integral_nonneg pos_nonnegative),
      ENNReal.toReal_ofReal (integral_nonneg neg_nonnegative)]

end

end Boltzmann.Molecule.IteratedSignedLowerDecomposition
