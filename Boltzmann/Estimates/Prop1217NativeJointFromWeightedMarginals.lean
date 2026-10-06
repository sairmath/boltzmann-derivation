module

public import Boltzmann.Estimates.Prop1217NativeKernelFiniteTruncationGain

/-!
# Weighted native marginals identify the complete joint source

The original sigma-finite source supplies a finite rectangle cover of its
boundary/state graph: the whole boundary times each finite original-state
spanning set. Exact identities of the ENTIRE weighted fixed marginals
therefore identify the joint measure with the concrete candidate kernel.
This is the pi-system uniqueness theorem with that explicit finite cover,
not the false claim that arbitrary sigma-finite measures agreeing on all
rectangles must agree. No finite boundary marginal or independent-source
assumption is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- Exact complete weighted marginals upgrade a concrete native kernel
to the full original boundary/state joint measure. -/
theorem q1217_native_joint_eq_of_weighted_marginals
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (mu : Measure Y) [SigmaFinite mu] (base : Measure X) [SFinite base]
    (reader : Y → X) (hr : Measurable reader) (K : Kernel X Y) [IsSFiniteKernel K]
    (weighted : ∀ P : Y → ℝ≥0∞, Measurable P →
      (mu.withDensity P).map reader =
        base.withDensity (fun fixed => ∫⁻ state, P state ∂K fixed)) :
    mu.map (fun state => (reader state, state)) = base ⊗ₘ K := by
  let graph := fun state => (reader state, state)
  have hg : Measurable graph := hr.prodMk measurable_id
  let rectangles := Set.image2 (· ×ˢ ·) {s : Set X | MeasurableSet s}
    {t : Set Y | MeasurableSet t}
  let cover : (mu.map graph).FiniteSpanningSetsIn rectangles := {
    set := fun n => Set.univ ×ˢ spanningSets mu n
    set_mem := fun n => ⟨Set.univ, MeasurableSet.univ,
      spanningSets mu n, measurableSet_spanningSets mu n, rfl⟩
    finite := fun n => by
      rw [Measure.map_apply hg (MeasurableSet.univ.prod (measurableSet_spanningSets mu n))]
      have preimage : graph ⁻¹' (Set.univ ×ˢ spanningSets mu n) = spanningSets mu n := by
        ext state
        simp only [graph, Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and]
      rw [preimage]
      exact measure_spanningSets_lt_top mu n
    spanning := by
      ext pair
      simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_univ, true_and, iff_true]
      exact ⟨spanningSetsIndex mu pair.2, mem_spanningSetsIndex mu pair.2⟩ }
  apply cover.ext generateFrom_prod.symm isPiSystem_prod
  rintro _ ⟨s, hs, t, ht, rfl⟩
  have law := congrArg (fun measure : Measure X => measure s)
    (weighted (t.indicator (fun _ => 1)) (measurable_const.indicator ht))
  rw [Measure.map_apply hr hs, withDensity_apply _ (hs.preimage hr), withDensity_apply _ hs] at law
  simp_rw [lintegral_indicator_fun_one ht] at law
  rw [Measure.restrict_apply ht] at law
  rw [Measure.map_apply hg (hs.prod ht), Measure.compProd_apply_prod hs ht]
  have preimage : graph ⁻¹' (s ×ˢ t) = t ∩ reader ⁻¹' s := by
    ext state
    simp only [graph, Set.mem_preimage, Set.mem_prod, Set.mem_inter_iff, and_comm]
  rw [preimage]
  exact law

end

end Boltzmann.HardSphere
