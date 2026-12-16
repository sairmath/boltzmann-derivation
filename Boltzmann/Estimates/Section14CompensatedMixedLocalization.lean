module

public import Boltzmann.Estimates.Section14MixedInputLocalization
public import Boltzmann.Estimates.Section14MixedGaussianCompensation

/-!
# Actual compensated inputs retain the original localization budget

Apply the existing all-bottom decomposition to the literal compensated
solution and remainder. Exact Gaussian norm compensation proves the
original coefficient gain; no gain is assumed for the new input family.
Each localized piece retains its separately reduced exponent, original
strict clocks, plus input shift and all-original-edge velocity cutoff.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory Kinetic
open scoped ENNReal BigOperators
noncomputable section

/-- Every Gaussian-compensated velocity tail has the SAME original
epsilon coefficient budget and separately adjusted input exponents. -/
theorem section14_compensated_mixed_input_localization {d L : ℕ} (data : MoleculeData)
    (tau : PositiveLayerWidth) {epsilon beta R : ℝ} (positive : 0 < epsilon)
    (nonnegativeR : 0 ≤ R) (previous : ℕ) (f remainder : PhasePoint d → ℝ)
    (solutionBound : bolNormReal beta f ≤ ENNReal.ofReal R)
    (remainderBound : bolNormReal (Boltzmann.layerBeta L beta previous) remainder ≤
      ENNReal.ofReal (epsilon ^ Boltzmann.layerTheta L d previous))
    (V : Finset data.incidence.Edge) (subset : V ⊆ data.incidence.bottomEndEdges) (alpha speed : ℝ) :
    ∃ (A : (data.incidence.BottomEnd → (Fin d → ℤ)) → ℝ≥0∞)
      (q : (data.incidence.BottomEnd → (Fin d → ℤ)) →
        Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞),
      (∑' cells, A cells) ≤ ENNReal.ofReal
        (epsilon ^ (Boltzmann.layerTheta L d previous * (V.card : ℝ)) *
          R ^ (data.incidence.bottomEndEdges \ V).card) ∧
      (∀ cells, A cells ≠ ⊤ ∧ Measurable (q cells) ∧
        (∀ state, q cells state ≤ ∏ edge : data.incidence.BottomEnd,
          ENNReal.ofReal (Real.exp (-(if edge.1 ∈ V then Boltzmann.layerBeta L beta previous - alpha else beta - alpha) *
            ‖(state.1 edge.1).2‖ ^ 2))) ∧
        (∀ state, q cells state ≠ 0 →
          state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
          (∀ edge, ‖(state.1 edge).2‖ ≤ speed) ∧
          ∀ edge : data.incidence.BottomEnd,
            ‖(state.1 edge.1).1 - latticePosition (cells edge)‖ ≤ Real.sqrt (d : ℝ) +
              |((data.layers.bounds.ellLo : ℝ) - 1) * (tau.val : ℝ)| * speed)) ∧
      ∀ state, (if ∀ edge, ‖(state.1 edge).2‖ ≤ speed then
        ENNReal.ofReal |data.section14SubleadingInputQ tau
          (fun phase => Real.exp (alpha * ‖phase.2‖ ^ 2) * f phase)
          (fun phase => Real.exp (alpha * ‖phase.2‖ ^ 2) * remainder phase) V state| else 0) ≤
        ∑' cells, A cells * q cells state := by
  let fRaised := fun phase : PhasePoint d => Real.exp (alpha * ‖phase.2‖ ^ 2) * f phase
  let rRaised := fun phase : PhasePoint d => Real.exp (alpha * ‖phase.2‖ ^ 2) * remainder phase
  let weights := fun edge : data.incidence.BottomEnd =>
    if edge.1 ∈ V then Boltzmann.layerBeta L beta previous - alpha else beta - alpha
  let inputs := fun (edge : data.incidence.BottomEnd) (phase : PhasePoint d) =>
    ENNReal.ofReal |(if edge.1 ∈ V then rRaised else fRaised) phase|
  let Q := fun state => ENNReal.ofReal |data.section14SubleadingInputQ tau
          (fun phase => Real.exp (alpha * ‖phase.2‖ ^ 2) * f phase)
          (fun phase => Real.exp (alpha * ‖phase.2‖ ^ 2) * remainder phase) V state|
  have norms (edge : data.incidence.BottomEnd) : bolNorm (weights edge) (inputs edge) ≤
      if edge.1 ∈ V then ENNReal.ofReal (epsilon ^ Boltzmann.layerTheta L d previous) else ENNReal.ofReal R := by
    dsimp only [weights, inputs]
    split_ifs
    · exact (section14_gaussian_compensation_bolNorm (Boltzmann.layerBeta L beta previous) alpha remainder).le.trans remainderBound
    · exact (section14_gaussian_compensation_bolNorm beta alpha f).le.trans solutionBound
  have finite (edge) : bolNorm (weights edge) (inputs edge) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (norms edge)
    split_ifs <;> exact ENNReal.ofReal_ne_top
  have input (state) : Q state ≤ ∏ edge, inputs edge
      ((state.1 edge.1).1 + (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.val : ℝ)) •
        (state.1 edge.1).2, (state.1 edge.1).2) := by
    dsimp only [Q, inputs]
    rw [data.section14SubleadingInputQ_eq_bottom_product tau fRaised rRaised V subset]
    split_ifs
    · rw [Finset.abs_prod, ENNReal.ofReal_prod_of_nonneg (fun _ _ => abs_nonneg _)]
    · rw [abs_zero, ENNReal.ofReal_zero]
      exact zero_le
  have domain (state) (nonzero : Q state ≠ 0) :
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau := by
    by_contra outside
    apply nonzero
    simp only [Q, MoleculeData.section14SubleadingInputQ, ite_eq_right outside, abs_zero, ENNReal.ofReal_zero]
  obtain ⟨A, q, sum, pieces, dominates⟩ := section14_all_bottom_input_localization data tau weights inputs finite Q input domain speed
  refine ⟨A, q, ?_, pieces, dominates⟩
  calc
    _ = ∏ edge, bolNorm (weights edge) (inputs edge) := sum
    _ ≤ ∏ edge : data.incidence.BottomEnd, if edge.1 ∈ V then
        ENNReal.ofReal (epsilon ^ Boltzmann.layerTheta L d previous) else ENNReal.ofReal R :=
      Finset.prod_le_prod (fun edge _ => norms edge)
    _ = _ := by
      rw [section14_selected_bottom_coefficient_product V subset, ← ENNReal.ofReal_pow (Real.rpow_nonneg positive.le _),
        ← ENNReal.ofReal_pow nonnegativeR, ← ENNReal.ofReal_mul (pow_nonneg (Real.rpow_nonneg positive.le _) _),
        ← Real.rpow_mul_natCast positive.le]

end
end Boltzmann.Molecule
