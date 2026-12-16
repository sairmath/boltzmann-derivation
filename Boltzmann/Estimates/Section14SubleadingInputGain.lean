module

public import Boltzmann.Estimates.Section14SubleadingMaxwellian
public import Boltzmann.Estimates.Section14InputGaussianEnvelope
public import Boltzmann.Molecule.Section14SubleadingInputExpansion

/-!
# Actual mixed-input gain before the Section 14.3 cuts

The preceding-layer remainder bound and original Bol norm of the solution
give the literal epsilon^(theta_previous * |V|) gain for the actual mixed
Q. On every retained fixed-root fiber, the original local energy equations
give exactly the Gaussian factors used in (14.29), at the current beta
required by Proposition 6.1. The original clock shift and full strict D
remain in the input. This is an input estimate, not the cut estimate (14.28).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory Kinetic RetainedFixedTopDisintegration Boltzmann.Estimates
open scoped BigOperators ENNReal
noncomputable section

private theorem gaussian_of_norm_le {d : ℕ} (weight : ℝ) (input : PhasePoint d → ℝ)
    {bound : ℝ} (nonneg : 0 ≤ bound)
    (normBound : bolNormReal weight input ≤ ENNReal.ofReal bound) (phase : PhasePoint d) :
    |input phase| ≤ bound * Real.exp (-weight * ‖phase.2‖ ^ 2) := by
  have finite := ne_top_of_le_ne_top ENNReal.ofReal_ne_top normBound
  have normReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top normBound
  rw [ENNReal.toReal_ofReal nonneg] at normReal
  exact (section14_input_abs_gaussian weight input finite phase).trans
    (mul_le_mul_of_nonneg_right normReal (Real.exp_pos _).le)

private theorem product_gaussian {I : Type*} [DecidableEq I] {d : ℕ}
    (indices : Finset I) (phase : I → PhasePoint d) (input : PhasePoint d → ℝ)
    (weight : ℝ) {bound : ℝ} (nonneg : 0 ≤ bound)
    (normBound : bolNormReal weight input ≤ ENNReal.ofReal bound) :
    |∏ index ∈ indices, input (phase index)| ≤
      bound ^ indices.card * Real.exp (-weight * (∑ index ∈ indices, ‖(phase index).2‖ ^ 2)) := by
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ index ∈ indices, bound * Real.exp (-weight * ‖(phase index).2‖ ^ 2) :=
      Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
        (fun index _ => gaussian_of_norm_le weight input nonneg normBound (phase index))
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum, Finset.mul_sum]

/-- The original mixed input pays for every selected remainder factor,
with the literal clock shift and strict time indicator kept intact. -/
theorem section14_subleadingInputQ_gaussian {d L : ℕ} (data : MoleculeData)
    (tau : PositiveLayerWidth) {epsilon beta R : ℝ} (epsilonPositive : 0 < epsilon)
    (nonnegR : 0 ≤ R) (previous : ℕ) (f remainder : PhasePoint d → ℝ)
    (solutionBound : bolNormReal beta f ≤ ENNReal.ofReal R)
    (remainderBound : bolNormReal (Boltzmann.layerBeta L beta previous) remainder ≤
      ENNReal.ofReal (epsilon ^ Boltzmann.layerTheta L d previous))
    (V : Finset data.incidence.Edge)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    |data.section14SubleadingInputQ tau f remainder V state| ≤
      epsilon ^ (Boltzmann.layerTheta L d previous * (V.card : ℝ)) *
        R ^ (data.incidence.bottomEndEdges \ V).card *
        Real.exp (-(Boltzmann.layerBeta L beta previous * (∑ edge ∈ V, ‖(state.1 edge).2‖ ^ 2) +
          beta * (∑ edge ∈ data.incidence.bottomEndEdges \ V, ‖(state.1 edge).2‖ ^ 2))) := by
  let phase := fun edge : data.incidence.Edge =>
    ((state.1 edge).1 + (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.val : ℝ)) • (state.1 edge).2,
      (state.1 edge).2)
  have gainNonneg : 0 ≤ epsilon ^ Boltzmann.layerTheta L d previous :=
    (Real.rpow_pos_of_pos epsilonPositive _).le
  unfold MoleculeData.section14SubleadingInputQ
  split_ifs
  · rw [abs_mul]
    have selected := product_gaussian V phase remainder (Boltzmann.layerBeta L beta previous)
      gainNonneg remainderBound
    have other := product_gaussian (data.incidence.bottomEndEdges \ V) phase f beta nonnegR solutionBound
    have bound := mul_le_mul selected other (abs_nonneg _)
      (mul_nonneg (pow_nonneg gainNonneg _) (Real.exp_pos _).le)
    change _ ≤ (epsilon ^ Boltzmann.layerTheta L d previous) ^ V.card *
      Real.exp (-(Boltzmann.layerBeta L beta previous) * (∑ edge ∈ V, ‖(state.1 edge).2‖ ^ 2)) *
        (R ^ (data.incidence.bottomEndEdges \ V).card *
          Real.exp (-beta * (∑ edge ∈ data.incidence.bottomEndEdges \ V, ‖(state.1 edge).2‖ ^ 2))) at bound
    calc
      _ ≤ _ := bound
      _ = _ := by
        rw [Real.rpow_mul_natCast epsilonPositive.le]
        rw [neg_add, ← neg_mul, ← neg_mul, Real.exp_add]
        ring
  · rw [abs_zero]
    positivity

/-- Every actual retained root fiber has the complete input gain and
four Gaussian factors of (14.29) at the required current-layer weight. -/
theorem section14_ae_retained_subleadingInputQ_gain
    {d L : ℕ} (positiveLayers : 0 < L) (data : MoleculeData) (wellFormed : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon beta R : ℝ} (epsilonPositive : 0 < epsilon)
    (betaNonneg : 0 ≤ beta) (nonnegR : 0 ≤ R) (previous : ℕ) (f remainder : PhasePoint d → ℝ)
    (solutionBound : bolNormReal beta f ≤ ENNReal.ofReal R)
    (remainderBound : bolNormReal (Boltzmann.layerBeta L beta previous) remainder ≤
      ENNReal.ofReal (epsilon ^ Boltzmann.layerTheta L d previous))
    (root : FixedTopEdge data.incidence) (fixed : FixedTopPhase d data.incidence)
    (V : Finset data.incidence.Edge) (inputSubset : V ⊆ data.incidence.bottomEndEdges) :
    ∀ᵐ state ∂retainedFixedTopKernel schedule wellFormed.linePathWellFormed presentations epsilon fixed,
      Real.exp (Boltzmann.layerBeta L beta (previous + 1) * ‖(fixed root).2‖ ^ 2) *
          |data.section14SubleadingInputQ tau f remainder V state| ≤
        (epsilon ^ (Boltzmann.layerTheta L d previous * (V.card : ℝ)) *
          R ^ (data.incidence.bottomEndEdges \ V).card) *
          (Real.exp (-(beta / (40 * L)) * ‖(fixed root).2‖ ^ 2) *
            Real.exp (-(beta / (40 * L)) * (∑ edge ∈ V, ‖(state.1 edge).2‖ ^ 2)) *
            Real.exp (-(beta / 2) * (∑ edge ∈ data.incidence.bottomEndEdges \ V, ‖(state.1 edge).2‖ ^ 2)) *
            Real.exp (-(section14IntermediateBeta L beta previous) *
              (∑ edge ∈ data.incidence.topEndEdges.erase root.1.1, ‖(state.1 edge).2‖ ^ 2))) := by
  filter_upwards [section14_ae_retained_subleading_gaussian positiveLayers schedule
    wellFormed.linePathWellFormed presentations epsilonPositive betaNonneg previous root fixed V inputSubset]
      with state gaussian
  have input := section14_subleadingInputQ_gaussian data tau epsilonPositive nonnegR previous
    f remainder solutionBound remainderBound V state
  have weighted := mul_le_mul_of_nonneg_left input
    (Real.exp_pos (Boltzmann.layerBeta L beta (previous + 1) * ‖(fixed root).2‖ ^ 2)).le
  calc
    _ ≤ _ := weighted
    _ = (epsilon ^ (Boltzmann.layerTheta L d previous * (V.card : ℝ)) *
          R ^ (data.incidence.bottomEndEdges \ V).card) *
        Real.exp (Boltzmann.layerBeta L beta (previous + 1) * ‖(fixed root).2‖ ^ 2 -
          (Boltzmann.layerBeta L beta previous * (∑ edge ∈ V, ‖(state.1 edge).2‖ ^ 2) +
            beta * (∑ edge ∈ data.incidence.bottomEndEdges \ V, ‖(state.1 edge).2‖ ^ 2))) := by
      rw [sub_eq_add_neg, Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left gaussian (by positivity)

end
end Boltzmann.Molecule
