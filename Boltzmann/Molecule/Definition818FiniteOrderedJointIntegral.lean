module

public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Ordered integration of an unchanged joint nonnegative function

Formalization of the within-leaf ordering in Definition 8.16 and
(8.7), printed page 74. Tonelli successively integrates the finite
dependent coordinate family. No product decomposition of the test function
is assumed. The zero-coordinate case is evaluation at the unique empty
tuple, not a discarded factor. Different finite enumerations give the
same integral because each is proved equal to the actual product measure.

This applies within one component-refined leaf. It does not replace the
dependent free/fixed composition BETWEEN cut-tree leaves by an independent
product, nor does it assert a native singular measure or limit identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.FiniteOrderedJointIntegral

open MeasureTheory
open scoped ENNReal

universe u

noncomputable section

/-- Successive lower integration in the supplied finite order. Index zero
is outermost and hence its operator occurs leftmost in the composition;
later indices are integrated first. Each recursive test is the SAME joint
test with one literal coordinate inserted by the measurable equivalence. -/
def finIteratedLIntegral : {n : ℕ} → {X : Fin n → Type u} →
    [∀ i, MeasurableSpace (X i)] → (μ : ∀ i, Measure (X i)) →
    ((∀ i, X i) → ℝ≥0∞) → ℝ≥0∞
  | 0, _, _, _, Q => Q (fun i => Fin.elim0 i)
  | n + 1, X, _, μ, Q =>
      ∫⁻ x : X 0,
        finIteratedLIntegral (fun i : Fin n => μ ((0 : Fin (n + 1)).succAbove i))
          (fun tail => Q ((MeasurableEquiv.piFinSuccAbove X 0).symm (x, tail))) ∂μ 0

/-- Finite dependent Tonelli for the entire joint Q, including infinite
nonnegative integrals. Sigma-finiteness is on the actual factor measures;
there is no integrability, factorization or nonempty-index premise. -/
theorem lintegral_pi_eq_finIterated
    {n : ℕ} {X : Fin n → Type u} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (Q : (∀ i, X i) → ℝ≥0∞) (measurableQ : Measurable Q) :
    (∫⁻ input, Q input ∂Measure.pi μ) = finIteratedLIntegral μ Q := by
  induction n with
  | zero =>
      rw [Measure.pi_of_empty μ (fun i => Fin.elim0 i)]
      exact lintegral_dirac' _ measurableQ
  | succ n induction =>
      let chart := MeasurableEquiv.piFinSuccAbove X 0
      have measurableJoint : Measurable (fun input => Q (chart.symm input)) :=
        measurableQ.comp chart.symm.measurable
      calc
        _ = ∫⁻ input : X 0 × (∀ i : Fin n, X ((0 : Fin (n + 1)).succAbove i)),
            Q (chart.symm input)
            ∂(μ 0).prod (Measure.pi fun i : Fin n => μ ((0 : Fin (n + 1)).succAbove i)) :=
          (((measurePreserving_piFinSuccAbove μ 0).symm).lintegral_comp_emb
            chart.symm.measurableEmbedding Q).symm
        _ = ∫⁻ x : X 0,
            ∫⁻ tail, Q (chart.symm (x, tail))
              ∂Measure.pi (fun i : Fin n => μ ((0 : Fin (n + 1)).succAbove i)) ∂μ 0 :=
          lintegral_prod _ measurableJoint.aemeasurable
        _ = finIteratedLIntegral μ Q := by
          change (∫⁻ x : X 0,
            ∫⁻ tail, Q (chart.symm (x, tail))
              ∂Measure.pi (fun i : Fin n => μ ((0 : Fin (n + 1)).succAbove i)) ∂μ 0) =
            ∫⁻ x : X 0,
              finIteratedLIntegral
                (fun i : Fin n => μ ((0 : Fin (n + 1)).succAbove i))
                (fun tail => Q (chart.symm (x, tail))) ∂μ 0
          apply lintegral_congr
          intro x
          exact induction _ _ (measurableJoint.comp (measurable_const.prodMk measurable_id))

/-- Enumerate every actual factor, then integrate in that order. The test
is pulled through the full coordinate equivalence, not split into factors. -/
def orderedLIntegral {ι : Type*} {n : ℕ} {X : ι → Type u}
    [∀ i, MeasurableSpace (X i)] (order : ι ≃ Fin n)
    (μ : ∀ i, Measure (X i)) (Q : (∀ i, X i) → ℝ≥0∞) : ℝ≥0∞ :=
  finIteratedLIntegral (fun i => μ (order.symm i))
    (fun input => Q (MeasurableEquiv.piCongrLeft X order.symm input))

/-- An exact enumeration of all factors turns the SAME product-measure
integral into the ordered composition. In applications this enumeration
must include empty-edge components; no such component is filtered out. -/
theorem lintegral_pi_eq_ordered
    {ι : Type*} [Fintype ι] {n : ℕ} {X : ι → Type u}
    [∀ i, MeasurableSpace (X i)] (order : ι ≃ Fin n)
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (Q : (∀ i, X i) → ℝ≥0∞) (measurableQ : Measurable Q) :
    (∫⁻ input, Q input ∂Measure.pi μ) = orderedLIntegral order μ Q := by
  let chart := MeasurableEquiv.piCongrLeft X order.symm
  calc
    _ = ∫⁻ input, Q (chart input) ∂Measure.pi (fun i => μ (order.symm i)) :=
      ((measurePreserving_piCongrLeft μ order.symm).lintegral_comp_emb
        chart.measurableEmbedding Q).symm
    _ = _ := lintegral_pi_eq_finIterated _ _ (measurableQ.comp chart.measurable)

/-- The ordered value is independent of the enumeration WITHIN one
independent product. This does not commute dependent cut-child kernels. -/
theorem orderedLIntegral_eq_of_orders
    {ι : Type*} [Fintype ι] {n m : ℕ} {X : ι → Type u}
    [∀ i, MeasurableSpace (X i)] (first : ι ≃ Fin n) (second : ι ≃ Fin m)
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (Q : (∀ i, X i) → ℝ≥0∞) (measurableQ : Measurable Q) :
    orderedLIntegral first μ Q = orderedLIntegral second μ Q :=
  (lintegral_pi_eq_ordered first μ Q measurableQ).symm.trans
    (lintegral_pi_eq_ordered second μ Q measurableQ)

end

end Boltzmann.Molecule.FiniteOrderedJointIntegral
