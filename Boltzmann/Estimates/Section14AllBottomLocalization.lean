module

public import Boltzmann.Estimates.Section14OriginalInputBol
public import Boltzmann.HardSphere.Definition514ComponentIntegralFactorization

/-!
# Point 2: localization at every original bottom input

Construct the countable family used by the Section 14.3 cut estimates.
Every original bottom end receives its own lattice center and its own
Maxwellian exponent. The literal plus clock shift is retained, and the
coefficient sum is exactly the product of the original input Bol norms.
The measurable majorants keep the full original time domain and velocity
cutoff. No estimate of the output or of an operation subcase is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory Kinetic
open scoped ENNReal BigOperators
noncomputable section

private theorem cell_weight_sum {N : RawIncidence} {d : ℕ}
    (beta : N.BottomEnd → ℝ) (h : N.BottomEnd → PhasePoint d → ℝ≥0∞) :
    (∑' cells : N.BottomEnd → (Fin d → ℤ), ∏ edge, bolLocalSup (beta edge) (h edge) (cells edge)) =
      ∏ edge, bolNorm (beta edge) (h edge) := by
  have counting : (Measure.pi (fun _ : N.BottomEnd => (Measure.count : Measure (Fin d → ℤ)))) =
      (Measure.count : Measure (N.BottomEnd → (Fin d → ℤ))) := by
    apply Measure.ext_of_singleton
    intro cells
    simp [Measure.pi_singleton]
  have product := lintegral_fintype_prod_eq_prod
    (μ := fun _ : N.BottomEnd => (Measure.count : Measure (Fin d → ℤ)))
    (f := fun edge cell => bolLocalSup (beta edge) (h edge) cell)
    (fun _ => (measurable_of_countable _).aemeasurable)
  rw [counting, lintegral_count] at product
  simpa only [lintegral_count, bolNorm] using product

/-- The actual input-product localization needed in Point 2. The whole
clock domain, every bottom phase and each separate Gaussian weight remain
in the constructed majorants. The coefficient sum is the original norm
product, including zero input factors and empty products. -/
theorem section14_all_bottom_input_localization {d : ℕ} (data : MoleculeData)
    (tau : PositiveLayerWidth) (beta : data.incidence.BottomEnd → ℝ)
    (h : data.incidence.BottomEnd → PhasePoint d → ℝ≥0∞)
    (finite : ∀ edge, bolNorm (beta edge) (h edge) ≠ ⊤)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (input : ∀ state, Q state ≤ ∏ edge, h edge
      ((state.1 edge.1).1 + (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.val : ℝ)) •
        (state.1 edge.1).2, (state.1 edge.1).2))
    (domain : ∀ state, Q state ≠ 0 → state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (speed : ℝ) :
    ∃ (A : (data.incidence.BottomEnd → (Fin d → ℤ)) → ℝ≥0∞)
      (q : (data.incidence.BottomEnd → (Fin d → ℤ)) →
        Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞),
      (∑' cells, A cells) = ∏ edge, bolNorm (beta edge) (h edge) ∧
      (∀ cells, A cells ≠ ⊤ ∧ Measurable (q cells) ∧
        (∀ state, q cells state ≤ ∏ edge : data.incidence.BottomEnd,
          ENNReal.ofReal (Real.exp (-(beta edge) * ‖(state.1 edge.1).2‖ ^ 2))) ∧
        (∀ state, q cells state ≠ 0 →
          state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
          (∀ edge, ‖(state.1 edge).2‖ ≤ speed) ∧
          ∀ edge : data.incidence.BottomEnd,
            ‖(state.1 edge.1).1 - latticePosition (cells edge)‖ ≤ Real.sqrt (d : ℝ) +
              |((data.layers.bounds.ellLo : ℝ) - 1) * (tau.val : ℝ)| * speed)) ∧
      ∀ state, (if ∀ edge, ‖(state.1 edge).2‖ ≤ speed then Q state else 0) ≤
        ∑' cells, A cells * q cells state := by
  let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.val : ℝ)
  let phase := fun (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (edge : data.incidence.BottomEnd) =>
      ((state.1 edge.1).1 + origin • (state.1 edge.1).2, (state.1 edge.1).2)
  let A := fun cells : data.incidence.BottomEnd → (Fin d → ℤ) =>
    ∏ edge, bolLocalSup (beta edge) (h edge) (cells edge)
  let gaussian := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
    ∏ edge : data.incidence.BottomEnd, ENNReal.ofReal (Real.exp (-(beta edge) * ‖(state.1 edge.1).2‖ ^ 2))
  let region := fun cells : data.incidence.BottomEnd → (Fin d → ℤ) =>
    {state : Definition73AllEdgeRealAssociatedVariables d data.incidence |
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
      (∀ edge, ‖(state.1 edge).2‖ ≤ speed) ∧
      ∀ edge : data.incidence.BottomEnd, ‖(phase state edge).1 - latticePosition (cells edge)‖ ≤ Real.sqrt (d : ℝ)}
  let q := fun cells state => if state ∈ region cells then gaussian state else 0
  have gaussianMeasurable : Measurable gaussian := by
    apply Finset.measurable_prod
    intro edge _
    fun_prop
  have regionMeasurable (cells) : MeasurableSet (region cells) := by
    have clocks : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d data.incidence |
        state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau} :=
      (measurableSet_definition73RealAssociatedTimeDomain data.layers tau).preimage measurable_snd
    have velocity : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d data.incidence |
        ∀ edge, ‖(state.1 edge).2‖ ≤ speed} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter (fun edge => measurableSet_le (by fun_prop) measurable_const)
    have spatial : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d data.incidence |
        ∀ edge : data.incidence.BottomEnd, ‖(phase state edge).1 - latticePosition (cells edge)‖ ≤ Real.sqrt (d : ℝ)} := by
      simp only [Set.ofPred_forall]
      apply MeasurableSet.iInter
      intro edge
      apply measurableSet_le _ measurable_const
      dsimp only [phase]
      fun_prop
    exact clocks.inter (velocity.inter spatial)
  refine ⟨A, q, cell_weight_sum beta h, ?_, ?_⟩
  · intro cells
    refine ⟨ENNReal.prod_ne_top (fun edge _ => ne_top_of_le_ne_top (finite edge)
      (ENNReal.le_tsum (cells edge))), gaussianMeasurable.piecewise (regionMeasurable cells) measurable_const, ?_, ?_⟩
    · intro state
      dsimp only [q]
      split_ifs
      · exact le_rfl
      · exact zero_le
    · intro state nonzero
      have member : state ∈ region cells := by
        by_contra outside
        exact nonzero (ite_eq_right outside)
      refine ⟨member.1, member.2.1, fun edge => ?_⟩
      have shift : (state.1 edge.1).1 - latticePosition (cells edge) =
          ((phase state edge).1 - latticePosition (cells edge)) - origin • (state.1 edge.1).2 := by
        dsimp only [phase]
        abel
      rw [shift]
      exact (norm_sub_le _ _).trans (add_le_add (member.2.2 edge)
        (by rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (member.2.1 edge.1) (abs_nonneg origin)))
  · intro state
    by_cases cutoff : ∀ edge, ‖(state.1 edge).2‖ ≤ speed
    · rw [ite_eq_left cutoff]
      by_cases zero : Q state = 0
      · rw [zero]
        exact zero_le
      have cover (edge : data.incidence.BottomEnd) : ∃ cell : Fin d → ℤ,
          ‖(phase state edge).1 - latticePosition cell‖ ≤ Real.sqrt (d : ℝ) :=
        Estimates.latticeBallsCover_all_dimensions d (phase state edge).1
      choose cells inside using cover
      have member : state ∈ region cells := ⟨domain state zero, cutoff, inside⟩
      have bound : (∏ edge, h edge (phase state edge)) ≤ A cells * gaussian state := by
        calc
          _ ≤ ∏ edge, ENNReal.ofReal (Real.exp (-(beta edge) * ‖(phase state edge).2‖ ^ 2)) *
              bolLocalSup (beta edge) (h edge) (cells edge) :=
            Finset.prod_le_prod (fun edge _ => Estimates.le_gaussian_mul_bolLocalSup (h edge) (cells edge) (inside edge))
          _ = _ := by rw [Finset.prod_mul_distrib, mul_comm]
      exact (input state).trans (bound.trans_eq (congrArg (fun value => A cells * value) (ite_eq_left member).symm)) |>.trans
        (ENNReal.le_tsum (f := fun c => A c * q c state) cells)
    · rw [ite_eq_right cutoff]
      exact zero_le

end
end Boltzmann.Molecule
