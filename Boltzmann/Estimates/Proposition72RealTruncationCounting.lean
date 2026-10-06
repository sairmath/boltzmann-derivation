module

public import Boltzmann.Estimates.Proposition72TruncationZeroClassEncoding
public import Boltzmann.Estimates.Proposition72RealRegularCounting

/-!
# Proposition 7.2 counting for the original real truncation family

The proved actual original class injection is combined with the existing
whole-profile bound for positive rho. Zero rho uses its forced actual
single profile, allowing a nonempty exceptional top. All original size
and rho budgets are derived from the unchanged real source, and the same
universal atom constant and dimension/layer/root exponent are retained.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10
open Classical Boltzmann.HardSphere
noncomputable section

private theorem positiveLayer_card (n : ℕ) : Fintype.card (PositiveCumulantLayerIndex n) = n := by
  change Fintype.card (Finset.Icc 1 n) = n
  rw [Fintype.card_coe, Nat.card_Icc]
  omega

private theorem positive_union_bound
    (scales : RealScaleSequence) (ell : PositiveCumulantLayerIndex scales.layers)
    (H : Finset ℕ) (totalAtoms rho h : ℕ) (large : 2 ≤ |Real.log scales.epsilon|)
    (atoms : (totalAtoms : ℝ) ≤ |Real.log scales.epsilon| ^ scales.sizeExponent)
    (budget : (rho : ℝ) ≤ |Real.log scales.epsilon| ^ (scales.sizeExponent + scales.layers + 3))
    (labels : (H.card : ℝ) ≤ |Real.log scales.epsilon| ^ h) (positive : 1 ≤ rho) :
    (Nat.card (scales.proposition72TruncationCodeChoices ell H totalAtoms rho) : ℝ) ≤
      (3125 * 2 ^ 33 : ℝ) ^ totalAtoms *
        |Real.log scales.epsilon| ^ (scales.proposition72CountingExponent h * rho) := by
  have bound := proposition72ProfiledCodeChoices_card_le_power
    (PositiveCumulantLayerIndex ell.1) (Proposition72CodeInterface ell)
    totalAtoms rho scales.proposition72LineCap
    (proposition72InterfaceLower ell) (proposition72InterfaceUpper ell)
    (proposition72FirstLayer ell) (proposition72LastLayer ell) H
    (proposition72InterfaceLower_injective ell) |Real.log scales.epsilon| large
    scales.sizeExponent h (scales.sizeExponent + scales.layers + 3)
    atoms scales.proposition72LineCap_cast_le labels budget positive
  have layerBound : Fintype.card (PositiveCumulantLayerIndex ell.1) ≤ scales.layers := by
    rw [positiveLayer_card]
    exact (Finset.mem_Icc.mp ell.2).2
  have exponentBound :
      (scales.sizeExponent + 1) * Fintype.card (PositiveCumulantLayerIndex ell.1) +
        (scales.sizeExponent + scales.layers + 3 + 1) *
          (2 * Fintype.card (PositiveCumulantLayerIndex ell.1) + 1) +
        (8 * scales.sizeExponent + h + 6) ≤ scales.proposition72CountingExponent h := by
    unfold RealScaleSequence.proposition72CountingExponent
    gcongr
  exact bound.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_right rho exponentBound)) (by positivity))

/-- Proposition 7.2's truncation-F bound on the literal original real
source and its own root-labeled fixed-size/rho quotient. The strict real
trigger and exceptional top are unchanged. Both rho branches and empty
fibers are proved, with no quantitative or reconstruction hypothesis. -/
theorem proposition72RealTruncation_counting
    (scales : RealScaleSequence) (dimension : 1 ≤ scales.dimension)
    (Gamma : ℕ) (small : (Gamma : ℝ) + 2 ≤ |Real.log scales.epsilon|)
    (ell : PositiveCumulantLayerIndex scales.layers) (H : Finset ℕ)
    (totalAtoms rho rootExponent : ℕ)
    (labels : (H.card : ℝ) ≤ |Real.log scales.epsilon| ^ rootExponent) :
    Finite (RealScaleTruncationFFixedSizeRhoFiber scales Gamma ell H totalAtoms rho) ∧
      (Nat.card (RealScaleTruncationFFixedSizeRhoFiber scales Gamma ell H totalAtoms rho) : ℝ) ≤
        (3125 * 2 ^ 33 : ℝ) ^ totalAtoms *
          |Real.log scales.epsilon| ^ (scales.proposition72CountingExponent rootExponent * rho) := by
  refine ⟨proposition72TruncationClass_finite scales Gamma ell H totalAtoms rho dimension small, ?_⟩
  by_cases zero : rho = 0
  · subst rho
    have bound : (Nat.card (RealScaleTruncationFFixedSizeRhoFiber scales Gamma ell H totalAtoms 0) : ℝ) ≤
        (3125 * 2 ^ 33 : ℝ) ^ totalAtoms := by
      exact_mod_cast proposition72TruncationClass_zero_card_le scales Gamma ell H totalAtoms dimension small
    simpa only [Nat.mul_zero, pow_zero, mul_one] using bound
  · by_cases inhabited : Nonempty (RealScaleTruncationFFixedSizeRhoFiber scales Gamma ell H totalAtoms rho)
    · obtain ⟨fiber⟩ := inhabited
      obtain ⟨M, _, atomCount, rhoCount⟩ := fiber.2
      have atoms : (totalAtoms : ℝ) ≤ |Real.log scales.epsilon| ^ scales.sizeExponent := by
        rw [← atomCount]
        exact realScaleTruncationF_atomCount_cast_le_log_pow scales dimension Gamma small ell M.1 M.2
      have budget : (rho : ℝ) ≤ |Real.log scales.epsilon| ^ (scales.sizeExponent + scales.layers + 3) := by
        rw [← rhoCount]
        exact realScaleTruncationF_rho_cast_le_log_pow scales dimension Gamma small ell M.1 M.2
      have large : 2 ≤ |Real.log scales.epsilon| := by
        have := Nat.cast_nonneg (α := ℝ) Gamma
        linarith
      have count :
          (Nat.card (RealScaleTruncationFFixedSizeRhoFiber scales Gamma ell H totalAtoms rho) : ℝ) ≤
            Nat.card (scales.proposition72TruncationCodeChoices ell H totalAtoms rho) := by
        exact_mod_cast proposition72TruncationClass_card_le scales Gamma ell H totalAtoms rho dimension small
      exact count.trans (positive_union_bound scales ell H totalAtoms rho rootExponent large
        atoms budget labels (by omega))
    · letI : IsEmpty (RealScaleTruncationFFixedSizeRhoFiber scales Gamma ell H totalAtoms rho) :=
        not_nonempty_iff.mp inhabited
      rw [Nat.card_of_isEmpty, Nat.cast_zero]
      positivity

end
end Boltzmann.Molecule.Section10
