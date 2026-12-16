module

public import Boltzmann.Estimates.Section14OriginalTreeUniformGaussian

/-!
# Proposition 14.3: leave Gaussian decay for the velocity tails

Apply the already proved Gaussian integral estimate with doubled layer
resolution and a slightly smaller beta. Its output weight is exactly the
original intermediate weight, while at least beta/(80L) of the original
bottom Maxwellian remains for the tail decomposition in part 2.
Only the original (1.34) sequence and the actual positive-layer range
are used; this is not an additional integral estimate hypothesis.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

/-- The original intermediate output weight can be retained while
reserving a positive Gaussian factor on the original bottom energy. -/
theorem section14_exists_velocity_tail_weights {L previous : ℕ}
    (positiveLayers : 0 < L) {beta : ℝ} (positiveBeta : 0 < beta)
    (inRange : previous + 1 ≤ L) :
    ∃ adjustedBeta : ℝ,
      beta / 2 ≤ adjustedBeta ∧ adjustedBeta ≤ beta ∧
      2 * previous + 1 ≤ 2 * L ∧
      section14IntermediateBeta (2 * L) adjustedBeta (2 * previous) =
        section14IntermediateBeta L beta previous ∧
      Boltzmann.layerBeta (2 * L) adjustedBeta (2 * previous) + beta / (80 * (L : ℝ)) ≤
        Boltzmann.layerBeta L beta previous := by
  have positiveL : (0 : ℝ) < L := Nat.cast_pos.mpr positiveLayers
  have nonzeroL : (L : ℝ) ≠ 0 := ne_of_gt positiveL
  have rangeReal : (previous : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast inRange
  let a : ℝ := 40 * (L : ℝ) - 4 * (previous : ℝ) - 1
  have aTwo : 2 ≤ a := by dsimp only [a]; linarith
  have positiveA : 0 < a := lt_of_lt_of_le (by norm_num) aTwo
  let adjustedBeta := beta * (a - 1) / a
  have scaled : adjustedBeta * a = beta * (a - 1) := by
    dsimp only [adjustedBeta]
    exact div_mul_cancel₀ _ (ne_of_gt positiveA)
  have lower : beta / 2 ≤ adjustedBeta := by
    apply (le_div_iff₀ positiveA).mpr
    nlinarith [mul_nonneg positiveBeta.le (sub_nonneg.mpr aTwo)]
  have upper : adjustedBeta ≤ beta := by
    apply (div_le_iff₀ positiveA).mpr
    nlinarith
  have first (b : ℝ) : Boltzmann.layerBeta (2 * L) b (2 * previous) = b * (a + 1) / (80 * (L : ℝ)) := by
    unfold Boltzmann.layerBeta Boltzmann.equation134Factor
    dsimp only [a]
    push_cast
    field_simp
    ring
  have old : Boltzmann.layerBeta L beta previous = beta * (a + 1) / (80 * (L : ℝ)) := by
    unfold Boltzmann.layerBeta Boltzmann.equation134Factor
    dsimp only [a]
    field_simp
    ring
  have newIntermediate : section14IntermediateBeta (2 * L) adjustedBeta (2 * previous) =
      adjustedBeta * a / (80 * (L : ℝ)) := by
    rw [section14IntermediateBeta_eq_previous_sub (by omega), first]
    push_cast
    field_simp
    ring
  have oldIntermediate : section14IntermediateBeta L beta previous = beta * (a - 1) / (80 * (L : ℝ)) := by
    rw [section14IntermediateBeta_eq_previous_sub positiveLayers, old]
    field_simp
    ring
  refine ⟨adjustedBeta, lower, upper, by omega, ?_, ?_⟩
  · rw [newIntermediate, oldIntermediate, scaled]
  · rw [first, old, ← add_div]
    apply (div_le_div_iff_of_pos_right (by positivity : 0 < 80 * (L : ℝ))).mpr
    nlinarith [scaled]

end

end Boltzmann.Molecule
