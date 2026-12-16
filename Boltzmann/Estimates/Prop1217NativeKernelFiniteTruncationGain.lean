module

public import Boltzmann.Estimates.Prop1217ActualThirtyThreeANativeWeightedKernel

/-!
# Genuine native-kernel gains from uniformly bounded finite-source truncations

A bounded Borel test is exhausted on the original sigma-finite source's
finite spanning sets. Each weighted original marginal is FINITE, so its
RN density is finite almost everywhere. The same native kernel's exact
weighted RN identity transfers a uniform normalized RN bound to each
truncated absolute integral. Countable AE intersection and monotone
convergence give the finite complete absolute integral and the real
signed integral bound. No finite ALL-fixed marginal, assumed kernel L1,
or inference from the real value of an infinite density is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- Uniform RN bounds on genuine finite-source truncations give actual
native-kernel integrability and the complete signed integral bound, AE
under the stated native base measure. -/
theorem q1217_native_kernel_gain_of_finite_source_truncations
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (mu : Measure Y) [SigmaFinite mu] (base : Measure X)
    (reader : Y → X) (K : Kernel X Y)
    (nativeDensity : ∀ P : Y → ℝ≥0∞, Measurable P →
      ((mu.withDensity P).map reader).rnDeriv base =ᵐ[base]
        fun fixed => ∫⁻ state, P state ∂K fixed)
    (Q : Y → ℝ) (hQ : Measurable Q) (B : ℝ) (bound : ∀ state, |Q state| ≤ B)
    (E C : ℝ) (hE : 0 < E) (hC : 0 ≤ C)
    (gain : ∀ n : ℕ,
      let P := (spanningSets mu n).indicator (fun state => ENNReal.ofReal |Q state|)
      ∀ᵐ fixed ∂base,
        E * (((mu.withDensity P).map reader).rnDeriv base fixed).toReal ≤ C) :
    ∀ᵐ fixed ∂base, Integrable Q (K fixed) ∧
      |E * ∫ state, Q state ∂K fixed| ≤ C ∧
      E * (∫⁻ state, ENNReal.ofReal |Q state| ∂K fixed).toReal ≤ C := by
  let P := fun n : ℕ => (spanningSets mu n).indicator
    (fun state => ENNReal.ofReal |Q state|)
  have hP (n : ℕ) : Measurable (P n) :=
    hQ.abs.ennreal_ofReal.indicator (measurableSet_spanningSets mu n)
  have cutBound (n : ℕ) : ∀ᵐ fixed ∂base,
      (∫⁻ state, P n state ∂K fixed) ≤ ENNReal.ofReal (C / E) := by
    have finiteIntegral : (∫⁻ state, P n state ∂mu) < ∞ := by
      calc
        _ ≤ ∫⁻ state, (spanningSets mu n).indicator
            (fun _ => ENNReal.ofReal B) state ∂mu := by
          apply lintegral_mono
          intro state
          by_cases member : state ∈ spanningSets mu n
          · simp only [P, Set.indicator_of_mem member]
            exact ENNReal.ofReal_le_ofReal (bound state)
          · simp only [P, Set.indicator_of_notMem member, le_refl]
        _ = ENNReal.ofReal B * mu (spanningSets mu n) :=
          lintegral_indicator_const (measurableSet_spanningSets mu n) _
        _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_spanningSets_lt_top mu n)
    letI : IsFiniteMeasure (mu.withDensity (P n)) :=
      isFiniteMeasure_withDensity finiteIntegral.ne
    have finite := Measure.rnDeriv_ne_top ((mu.withDensity (P n)).map reader) base
    filter_upwards [finite, nativeDensity (P n) (hP n), gain n] with fixed hfinite identity bounded
    change E * (((mu.withDensity (P n)).map reader).rnDeriv base fixed).toReal ≤ C at bounded
    rw [identity] at hfinite bounded
    apply (ENNReal.le_ofReal_iff_toReal_le hfinite (div_nonneg hC hE.le)).mpr
    apply (le_div_iff₀ hE).mpr
    simpa only [mul_comm] using bounded
  have everyCut : ∀ᵐ fixed ∂base, ∀ n : ℕ,
      (∫⁻ state, P n state ∂K fixed) ≤ ENNReal.ofReal (C / E) :=
    ae_all_iff.mpr cutBound
  have increasing : Monotone P := by
    intro m n order state
    by_cases member : state ∈ spanningSets mu m
    · have later := monotone_spanningSets mu order member
      simp only [P, Set.indicator_of_mem member, Set.indicator_of_mem later, le_refl]
    · simp only [P, Set.indicator_of_notMem member]
      exact bot_le
  have complete (state : Y) : (⨆ n : ℕ, P n state) = ENNReal.ofReal |Q state| := by
    apply le_antisymm
    · apply iSup_le
      intro n
      by_cases member : state ∈ spanningSets mu n
      · simp only [P, Set.indicator_of_mem member, le_refl]
      · simp only [P, Set.indicator_of_notMem member]
        exact bot_le
    · apply le_iSup_of_le (spanningSetsIndex mu state)
      simp only [P, Set.indicator_of_mem (mem_spanningSetsIndex mu state), le_refl]
  filter_upwards [everyCut] with fixed bounds
  have integralBound : (∫⁻ state, ENNReal.ofReal |Q state| ∂K fixed) ≤
      ENNReal.ofReal (C / E) := by
    calc
      _ = ∫⁻ state, ⨆ n : ℕ, P n state ∂K fixed := by
        apply lintegral_congr
        intro state
        exact (complete state).symm
      _ = ⨆ n : ℕ, ∫⁻ state, P n state ∂K fixed := lintegral_iSup hP increasing
      _ ≤ _ := iSup_le bounds
  have hfinite : HasFiniteIntegral Q (K fixed) := by
    rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_eq_abs] using integralBound.trans_lt ENNReal.ofReal_lt_top
  have normalized : E * (∫⁻ state, ENNReal.ofReal |Q state| ∂K fixed).toReal ≤ C := by
    have realBound := ENNReal.toReal_le_of_le_ofReal (div_nonneg hC hE.le) integralBound
    simpa only [mul_comm] using (le_div_iff₀ hE).mp realBound
  refine ⟨⟨hQ.aestronglyMeasurable, hfinite⟩, ?_, normalized⟩
  rw [abs_mul, abs_of_pos hE]
  refine (mul_le_mul_of_nonneg_left ?_ hE.le).trans normalized
  simpa only [Real.norm_eq_abs] using norm_integral_le_lintegral_norm (μ := K fixed) Q

end

end Boltzmann.HardSphere
