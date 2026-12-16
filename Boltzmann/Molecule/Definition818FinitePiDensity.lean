module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Finite dependent products of ordinary densities

Technical Tonelli step for the actual complete-component factorization in
Definition 8.16 and equation (8.7), locked paper printed page 74. This
identifies a product of independently constructed ordinary component
measures with the original product density. It imposes no factorization
on the joint test function and makes no assertion about singular Delta.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.FinitePiDensity

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

private theorem lintegral_fin_prod {n : ℕ} {X : Fin n → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
    [∀ i, SigmaFinite (μ i)] (f : ∀ i, X i → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂μ i := by
  induction n with
  | zero => simp [Measure.pi_empty_univ]
  | succ n ih =>
      calc
        _ = ∫⁻ x : X 0 × (∀ i : Fin n, X i.succ),
            f 0 x.1 * ∏ i, f i.succ (x.2 i)
            ∂(μ 0).prod (Measure.pi fun i : Fin n => μ i.succ) := by
          rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).lintegral_comp_emb
            (MeasurableEquiv.measurableEmbedding _)]
          simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
            Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
            Fin.zero_succAbove, Fin.cons_zero, cast_eq]
        _ = (∫⁻ x, f 0 x ∂μ 0) *
            ∫⁻ x : ∀ i : Fin n, X i.succ, ∏ i, f i.succ (x i)
              ∂Measure.pi (fun i : Fin n => μ i.succ) := by
          exact lintegral_prod_mul (hf 0).aemeasurable
            (Finset.measurable_prod (Finset.univ : Finset (Fin n)) fun i _ =>
              (hf i.succ).comp (measurable_pi_apply i)).aemeasurable
        _ = ∏ i, ∫⁻ x, f i x ∂μ i := by
          rw [ih (fun i => μ i.succ) (fun i => f i.succ) (fun i => hf i.succ),
            Fin.prod_univ_succ]

/-- Tonelli for distinct measurable factors on finite dependent carriers,
including an empty index and infinite nonnegative integrals. -/
theorem lintegral_pi_prod {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
    [∀ i, SigmaFinite (μ i)] (f : ∀ i, X i → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂μ i := by
  let e := (Fintype.equivFin ι).symm
  rw [← (measurePreserving_piCongrLeft μ e).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _)]
  simp_rw [← e.prod_comp, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_apply]
  exact lintegral_fin_prod (fun i => μ (e i)) (fun i => f (e i)) (fun i => hf (e i))

/-- Pointwise finite ordinary densities give their genuine finite product
measure. This is a measure identity, not just agreement of supports. -/
theorem pi_withDensity {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
    [∀ i, SigmaFinite (μ i)] (f : ∀ i, X i → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) (finite : ∀ i x, f i x ≠ ∞) :
    (Measure.pi fun i => (μ i).withDensity (f i)) =
      (Measure.pi μ).withDensity (fun x => ∏ i, f i (x i)) := by
  letI : ∀ i, SigmaFinite ((μ i).withDensity (f i)) :=
    fun i => SigmaFinite.withDensity_of_ne_top' (finite i)
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    Measure.restrict_pi_pi]
  rw [lintegral_pi_prod (fun i => (μ i).restrict (s i)) f hf]
  congr 1
  funext i
  exact (withDensity_apply (f i) (hs i)).symm

end

end Boltzmann.Molecule.FinitePiDensity
