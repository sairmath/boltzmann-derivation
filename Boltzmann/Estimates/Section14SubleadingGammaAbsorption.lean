module

public import Boltzmann.Estimates.Section14SubleadingInputGain

/-!
# Point 3: absorb the prescribed P9.8 Gaussian into the actual input

The original gamma = beta/(10^5 L) cost uses the ORIGINAL bottom energy.
The actual four weights from Point 1 absorb it while retaining half of
each selected-input Gaussian, half of each other-input Gaussian, and the
entire root and other-top weights. The result is on every original retained
root fiber and is consumed by the original T velocity/clock prefactor.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory Kinetic RetainedFixedTopDisintegration Boltzmann.Estimates
open scoped BigOperators ENNReal
noncomputable section

private theorem prescribed_gamma_bounds {L : ℕ} (positiveLayers : 0 < L)
    {beta : ℝ} (betaNonnegative : 0 ≤ beta) :
    beta / (100000 * (L : ℝ)) ≤ beta / (80 * (L : ℝ)) ∧
      beta / (100000 * (L : ℝ)) ≤ beta / 4 := by
  have layerOne : (1 : ℝ) ≤ L := by exact_mod_cast Nat.succ_le_iff.mpr positiveLayers
  constructor
  · exact div_le_div_of_nonneg_left betaNonnegative (by positivity) (by nlinarith)
  · exact div_le_div_of_nonneg_left betaNonnegative (by norm_num) (by nlinarith)

/-- The original (9.84) exponential at the prescribed gamma is absorbed
by (14.29) on EACH actual fixed-root input, without discarding its original
strict D, epsilon gain, or the remaining Gaussian factors. -/
theorem section14_ae_retained_subleading_gamma_absorption
    {d L : ℕ} (positiveLayers : 0 < L) (data : MoleculeData) (wellFormed : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon beta R : ℝ} (epsilonPositive : 0 < epsilon)
    (betaNonnegative : 0 ≤ beta) (nonnegativeR : 0 ≤ R) (previous : ℕ) (f remainder : PhasePoint d → ℝ)
    (solutionBound : bolNormReal beta f ≤ ENNReal.ofReal R)
    (remainderBound : bolNormReal (Boltzmann.layerBeta L beta previous) remainder ≤
      ENNReal.ofReal (epsilon ^ Boltzmann.layerTheta L d previous))
    (root : FixedTopEdge data.incidence) (fixed : FixedTopPhase d data.incidence)
    (V : Finset data.incidence.Edge) (inputSubset : V ⊆ data.incidence.bottomEndEdges) :
    ∀ᵐ state ∂retainedFixedTopKernel schedule wellFormed.linePathWellFormed presentations epsilon fixed,
      Real.exp ((beta / (100000 * (L : ℝ))) *
          (∑ edge ∈ data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)) *
        (Real.exp (Boltzmann.layerBeta L beta (previous + 1) * ‖(fixed root).2‖ ^ 2) *
          |data.section14SubleadingInputQ tau f remainder V state|) ≤
        (epsilon ^ (Boltzmann.layerTheta L d previous * (V.card : ℝ)) *
          R ^ (data.incidence.bottomEndEdges \ V).card) *
          (Real.exp (-(beta / (40 * L)) * ‖(fixed root).2‖ ^ 2) *
            Real.exp (-(beta / (80 * L)) * (∑ edge ∈ V, ‖(state.1 edge).2‖ ^ 2)) *
            Real.exp (-(beta / 4) * (∑ edge ∈ data.incidence.bottomEndEdges \ V, ‖(state.1 edge).2‖ ^ 2)) *
            Real.exp (-(section14IntermediateBeta L beta previous) *
              (∑ edge ∈ data.incidence.topEndEdges.erase root.1.1, ‖(state.1 edge).2‖ ^ 2))) := by
  have gammaBounds := prescribed_gamma_bounds positiveLayers betaNonnegative
  filter_upwards [section14_ae_retained_subleadingInputQ_gain positiveLayers data wellFormed
    schedule presentations tau epsilonPositive betaNonnegative nonnegativeR previous f remainder
    solutionBound remainderBound root fixed V inputSubset] with state gain
  let selected := ∑ edge ∈ V, ‖(state.1 edge).2‖ ^ 2
  let other := ∑ edge ∈ data.incidence.bottomEndEdges \ V, ‖(state.1 edge).2‖ ^ 2
  let rootEnergy := ‖(fixed root).2‖ ^ 2
  let rest := ∑ edge ∈ data.incidence.topEndEdges.erase root.1.1, ‖(state.1 edge).2‖ ^ 2
  let gamma := beta / (100000 * (L : ℝ))
  let coefficient := epsilon ^ (Boltzmann.layerTheta L d previous * (V.card : ℝ)) *
    R ^ (data.incidence.bottomEndEdges \ V).card
  have bottom : (∑ edge ∈ data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) = selected + other := by
    have partition := Finset.sum_sdiff inputSubset (f := fun edge => ‖(state.1 edge).2‖ ^ 2)
    dsimp only [selected, other]
    linarith
  have selectedCost := mul_le_mul_of_nonneg_right gammaBounds.1
    (show 0 ≤ selected from Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have otherCost := mul_le_mul_of_nonneg_right gammaBounds.2
    (show 0 ≤ other from Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have half : beta / (40 * (L : ℝ)) = 2 * (beta / (80 * (L : ℝ))) := by ring
  have absorbed : Real.exp (gamma * (selected + other)) *
      (Real.exp (-(beta / (40 * L)) * rootEnergy) * Real.exp (-(beta / (40 * L)) * selected) *
        Real.exp (-(beta / 2) * other) * Real.exp (-(section14IntermediateBeta L beta previous) * rest)) ≤
      Real.exp (-(beta / (40 * L)) * rootEnergy) * Real.exp (-(beta / (80 * L)) * selected) *
        Real.exp (-(beta / 4) * other) * Real.exp (-(section14IntermediateBeta L beta previous) * rest) := by
    simp only [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    simp only [half]
    dsimp only [gamma]
    nlinarith
  have weighted := mul_le_mul_of_nonneg_left gain (Real.exp_pos (gamma * (selected + other))).le
  rw [bottom]
  calc
    _ ≤ Real.exp (gamma * (selected + other)) *
        (coefficient * (Real.exp (-(beta / (40 * L)) * rootEnergy) *
          Real.exp (-(beta / (40 * L)) * selected) * Real.exp (-(beta / 2) * other) *
          Real.exp (-(section14IntermediateBeta L beta previous) * rest))) := by
      simpa only [coefficient, gamma, selected, other, rootEnergy, rest, mul_assoc] using weighted
    _ = coefficient * (Real.exp (gamma * (selected + other)) *
        (Real.exp (-(beta / (40 * L)) * rootEnergy) * Real.exp (-(beta / (40 * L)) * selected) *
          Real.exp (-(beta / 2) * other) * Real.exp (-(section14IntermediateBeta L beta previous) * rest))) := by ring
    _ ≤ _ := by
      simpa only [coefficient, selected, other, rootEnergy, rest, mul_assoc] using
        mul_le_mul_of_nonneg_left absorbed (show 0 ≤ coefficient by dsimp only [coefficient]; positivity)

end
end Boltzmann.Molecule
