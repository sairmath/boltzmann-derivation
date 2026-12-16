module

public import Boltzmann.HardSphere.Section5ActualMarginalContraction
public import Boltzmann.HardSphere.Section5ActualSectorNormalization

/-!
# The original factorials cancel honest placement multiplicity

Each complete normalized regular or error marginal is L1. Its norm is
bounded by the original input norm divided by the complementary factorial.
The bound uses the existing surjective placement orbit and does not require
pointwise symmetric input or constant orbit summands.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open scoped NNReal BigOperators
noncomputable section

private theorem regular_card_le {ell s n : ℕ} {parameters : Definition57Parameters}
    {cls : Definition511F parameters ell s}
    (subset : Definition537PhysicalRegularAdmissibleTailSubset n cls) :
    Nat.card (Definition537PhysicalRegularTailPlacementFiber subset) ≤
      (definition537Definition511FParticleCount cls - s).factorial := by
  cases isEmpty_or_nonempty (Definition537PhysicalRegularTailPlacementFiber subset) with
  | inl empty => simp
  | inr nonempty =>
    exact (Definition537PhysicalRegularTailPlacementAnchor.ofFiber (Classical.choice nonempty)).residual_card_le_definition511Factorial

private theorem error_card_le {ell s n : ℕ} {parameters : Definition57Parameters}
    {cls : Definition511FError parameters ell s}
    (subset : Definition537PhysicalErrorAdmissibleTailSubset n cls) :
    Nat.card (Definition537PhysicalErrorTailPlacementFiber subset) ≤
      (definition537Definition511FErrorParticleCount cls - s).factorial := by
  cases isEmpty_or_nonempty (Definition537PhysicalErrorTailPlacementFiber subset) with
  | inl empty => simp
  | inr nonempty =>
    exact (Definition537PhysicalErrorTailPlacementAnchor.ofFiber (Classical.choice nonempty)).residual_card_le_definition511Factorial

private theorem factorial_bound (q k c : ℕ) (cardBound : c ≤ q.factorial)
    (B : ℝ) (nonnegative : 0 ≤ B) :
    (definition48InverseFactorialReal q * definition48InverseFactorialReal k) * ((c : ℝ) * B) ≤
      definition48InverseFactorialReal k * B := by
  have coefficient : 0 ≤ definition48InverseFactorialReal q * definition48InverseFactorialReal k := by
    simp only [definition48InverseFactorialReal_eq]
    positivity
  calc
    _ ≤ (definition48InverseFactorialReal q * definition48InverseFactorialReal k) * ((q.factorial : ℝ) * B) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast cardBound) nonnegative) coefficient
    _ = _ := by
      simp only [definition48InverseFactorialReal_eq]
      have nonzero : (q.factorial : ℝ) ≠ 0 := by positivity
      field_simp

variable {d ell s n : ℕ} {parameters : Definition57Parameters} {fits : s ≤ s + n}
  (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

/-- The original complete regular normalized sector is L1 with precisely
the complementary factorial majorant, from original input L1 alone. -/
theorem normalizedFullRegularSectorTerm_L1_bound (cls : Definition511F parameters ell s)
    (density : Definition51FullConfiguration d (s + n) → ℝ) (inputL1 : Integrable density volume) :
    Integrable (normalizedFullRegularSectorTerm (fits := fits) two hd positive tau cls density) volume ∧
    (∫ head, |normalizedFullRegularSectorTerm (fits := fits) two hd positive tau cls density head|) ≤
      definition48InverseFactorialReal (n - (definition537Definition511FParticleCount cls - s)) *
        ∫ initial, |density initial| := by
  change Integrable (fun head => normalizedFullRegularSectorTerm (fits := fits) two hd positive tau cls density head) volume ∧ _
  by_cases size : definition537Definition511FParticleCount cls - s ≤ n
  · let subset := definition537PhysicalRegularNormalizedAdmissibleTailSubset n cls size
    have laws := fullRegularSubsetTailIntegral_L1_bound (fits := fits) two hd positive tau subset density inputL1
    have coefficient : 0 ≤ definition48InverseFactorialReal (definition537Definition511FParticleCount cls - s) *
        definition48InverseFactorialReal (n - (definition537Definition511FParticleCount cls - s)) := by
      simp only [definition48InverseFactorialReal_eq]
      positivity
    simp only [normalizedFullRegularSectorTerm, dite_eq_left size]
    refine ⟨laws.1.const_mul _, ?_⟩
    simp only [abs_mul, abs_of_nonneg coefficient, integral_const_mul]
    exact (mul_le_mul_of_nonneg_left laws.2 coefficient).trans
      (factorial_bound _ _ _ (regular_card_le subset) _ (integral_nonneg (fun _ => abs_nonneg _)))
  · simp only [normalizedFullRegularSectorTerm, dite_eq_right size, abs_zero, integral_zero]
    refine ⟨integrable_zero _ _ _, ?_⟩
    apply mul_nonneg
    · simp only [definition48InverseFactorialReal_eq]
      positivity
    · exact integral_nonneg (fun _ => abs_nonneg _)

include two in
/-- The original full error normalized majorant has the same factorial
L1 bound on its entire error carrier. -/
theorem normalizedFullErrorSectorTerm_L1_bound (cls : Definition511FError parameters ell s)
    (density : Definition51FullConfiguration d (s + n) → ℝ) (inputL1 : Integrable density volume) :
    Integrable (normalizedFullErrorSectorTerm hd positive tau cls density) volume ∧
    (∫ head, |normalizedFullErrorSectorTerm hd positive tau cls density head|) ≤
      definition48InverseFactorialReal (n - (definition537Definition511FErrorParticleCount cls - s)) *
        ∫ initial, |density initial| := by
  change Integrable (fun head => normalizedFullErrorSectorTerm hd positive tau cls density head) volume ∧ _
  by_cases size : definition537Definition511FErrorParticleCount cls - s ≤ n
  · let subset := definition537PhysicalActualErrorNormalizedAdmissibleTailSubset n cls size
    have laws := fullErrorSubsetTailIntegral_L1_bound two hd positive tau subset density inputL1
    have coefficient : 0 ≤ definition48InverseFactorialReal (definition537Definition511FErrorParticleCount cls - s) *
        definition48InverseFactorialReal (n - (definition537Definition511FErrorParticleCount cls - s)) := by
      simp only [definition48InverseFactorialReal_eq]
      positivity
    simp only [normalizedFullErrorSectorTerm, dite_eq_left size]
    refine ⟨laws.1.const_mul _, ?_⟩
    simp only [abs_mul, abs_of_nonneg coefficient, integral_const_mul]
    exact (mul_le_mul_of_nonneg_left laws.2 coefficient).trans
      (factorial_bound _ _ _ (error_card_le subset) _ (integral_nonneg (fun _ => abs_nonneg _)))
  · simp only [normalizedFullErrorSectorTerm, dite_eq_right size, abs_zero, integral_zero]
    refine ⟨integrable_zero _ _ _, ?_⟩
    apply mul_nonneg
    · simp only [definition48InverseFactorialReal_eq]
      positivity
    · exact integral_nonneg (fun _ => abs_nonneg _)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
