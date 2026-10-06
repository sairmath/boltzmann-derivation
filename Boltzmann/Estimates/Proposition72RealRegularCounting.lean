module

public import Boltzmann.Estimates.Proposition72ProfileUnionPowerBound
public import Boltzmann.Estimates.Proposition72RealScaleClassEncoding
public import Boltzmann.Estimates.Proposition72ZeroBudget

/-!
# Original real regular-F fixed-size/rho counting bound

The actual original class injection is combined with the cardinality of
the WHOLE finite dependent profile union. Every numerical input is derived
from the original real-scale source. Empty fibers and rho zero are handled
without added hypotheses. The atom exponential constant is universal;
the logarithmic exponent depends only on dimension, layer count and the
displayed root-label exponent. The other three families are separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10

open Classical Boltzmann.HardSphere
noncomputable section

/-- Explicit final exponent; sizeExponent depends only on dimension and L.
Neither epsilon, Gamma nor the terminal layer index occurs in this value. -/
def RealScaleSequence.proposition72CountingExponent (scales : RealScaleSequence) (rootExponent : ℕ) : ℕ :=
  (scales.sizeExponent + 1) * scales.layers +
    (scales.sizeExponent + scales.layers + 4) * (2 * scales.layers + 1) +
    (8 * scales.sizeExponent + rootExponent + 6)

private theorem positiveLayer_card (n : ℕ) : Fintype.card (PositiveCumulantLayerIndex n) = n := by
  change Fintype.card (Finset.Icc 1 n) = n
  rw [Fintype.card_coe, Nat.card_Icc]
  omega

private theorem full_union_bound
    (scales : RealScaleSequence) (Gamma : ℕ)
    (ell : PositiveCumulantLayerIndex scales.layers) (H : Finset ℕ) (totalAtoms rho h : ℕ)
    (large : 2 ≤ |Real.log scales.epsilon|)
    (atoms : (totalAtoms : ℝ) ≤ |Real.log scales.epsilon| ^ scales.sizeExponent)
    (budget : (rho : ℝ) ≤ |Real.log scales.epsilon| ^ (scales.sizeExponent + scales.layers + 3))
    (labels : (H.card : ℝ) ≤ |Real.log scales.epsilon| ^ h)
    (zeroAtoms : rho = 0 → totalAtoms = 0) :
    (Nat.card (scales.proposition72CodeChoices Gamma ell H totalAtoms rho) : ℝ) ≤
      (3125 * 2 ^ 33 : ℝ) ^ totalAtoms *
        |Real.log scales.epsilon| ^ (scales.proposition72CountingExponent h * rho) := by
  let auxiliary := proposition72AuxiliaryStructuralCaps scales Gamma ell
  by_cases zero : rho = 0
  · have empty := zeroAtoms zero
    subst totalAtoms
    subst rho
    have bound := proposition72ProfiledCodeChoices_zero_card_le_one
      (PositiveCumulantLayerIndex auxiliary.layer.1) (Proposition72CodeInterface auxiliary.layer)
      scales.proposition72LineCap (proposition72InterfaceLower auxiliary.layer)
      (proposition72InterfaceUpper auxiliary.layer) (proposition72FirstLayer auxiliary.layer)
      (equation587TerminalPositiveLayer auxiliary.layer) H
      (proposition72InterfaceLower_injective auxiliary.layer) |Real.log scales.epsilon| large
      scales.sizeExponent h scales.proposition72LineCap_cast_le labels
    simpa only [pow_zero, Nat.mul_zero, one_mul] using bound
  · have bound := proposition72ProfiledCodeChoices_card_le_power
      (PositiveCumulantLayerIndex auxiliary.layer.1) (Proposition72CodeInterface auxiliary.layer)
      totalAtoms rho scales.proposition72LineCap (proposition72InterfaceLower auxiliary.layer)
      (proposition72InterfaceUpper auxiliary.layer) (proposition72FirstLayer auxiliary.layer)
      (equation587TerminalPositiveLayer auxiliary.layer) H
      (proposition72InterfaceLower_injective auxiliary.layer) |Real.log scales.epsilon| large
      scales.sizeExponent h (scales.sizeExponent + scales.layers + 3)
      atoms scales.proposition72LineCap_cast_le labels budget (by omega)
    have layerBound : Fintype.card (PositiveCumulantLayerIndex auxiliary.layer.1) ≤ scales.layers := by
      rw [positiveLayer_card, auxiliary.layer_value]
      exact (Finset.mem_Icc.mp ell.2).2
    have exponentBound :
        (scales.sizeExponent + 1) * Fintype.card (PositiveCumulantLayerIndex auxiliary.layer.1) +
          (scales.sizeExponent + scales.layers + 3 + 1) *
            (2 * Fintype.card (PositiveCumulantLayerIndex auxiliary.layer.1) + 1) +
          (8 * scales.sizeExponent + h + 6) ≤ scales.proposition72CountingExponent h := by
      unfold RealScaleSequence.proposition72CountingExponent
      gcongr
    exact bound.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_right rho exponentBound)) (by positivity))

/-- Proposition 7.2's regular-F count on the ORIGINAL real source and its
own root-labeled fixed-size/rho quotient. All source-dependent numerical
budgets, the actual injection and whole carrier bounds are proved here.
The universal atom constant is independent of dimension and layer count. -/
theorem proposition72RealRegular_counting
    (scales : RealScaleSequence) (dimension : 1 ≤ scales.dimension)
    (Gamma : ℕ) (small : (Gamma : ℝ) + 2 ≤ |Real.log scales.epsilon|)
    (ell : PositiveCumulantLayerIndex scales.layers) (H : Finset ℕ)
    (totalAtoms rho rootExponent : ℕ)
    (labels : (H.card : ℝ) ≤ |Real.log scales.epsilon| ^ rootExponent) :
    Finite (RealScaleRegularFFixedSizeRhoFiber scales Gamma ell H totalAtoms rho) ∧
      (Nat.card (RealScaleRegularFFixedSizeRhoFiber scales Gamma ell H totalAtoms rho) : ℝ) ≤
        (3125 * 2 ^ 33 : ℝ) ^ totalAtoms *
          |Real.log scales.epsilon| ^ (scales.proposition72CountingExponent rootExponent * rho) := by
  refine ⟨proposition72RealScaleClass_finite scales dimension Gamma small ell H totalAtoms rho, ?_⟩
  by_cases inhabited : Nonempty (RealScaleRegularFFixedSizeRhoFiber scales Gamma ell H totalAtoms rho)
  · obtain ⟨fiber⟩ := inhabited
    obtain ⟨M, _, atomCount, rhoCount⟩ := fiber.2
    have atoms : (totalAtoms : ℝ) ≤ |Real.log scales.epsilon| ^ scales.sizeExponent := by
      rw [← atomCount]
      exact realScaleRegularF_atomCount_cast_le_log_pow scales dimension Gamma small ell M.1 M.2
    have budget : (rho : ℝ) ≤ |Real.log scales.epsilon| ^ (scales.sizeExponent + scales.layers + 3) := by
      rw [← rhoCount]
      exact realScaleRegularF_rho_cast_le_log_pow scales dimension Gamma small ell M.1 M.2
    have zeroAtoms : rho = 0 → totalAtoms = 0 := fun zero =>
      atomCount.symm.trans (M.2.atomCount_eq_zero_of_rho_zero (rhoCount.trans zero))
    have large : 2 ≤ |Real.log scales.epsilon| := by
      have := Nat.cast_nonneg (α := ℝ) Gamma
      linarith
    have count :
        (Nat.card (RealScaleRegularFFixedSizeRhoFiber scales Gamma ell H totalAtoms rho) : ℝ) ≤
          Nat.card (scales.proposition72CodeChoices Gamma ell H totalAtoms rho) := by
      exact_mod_cast proposition72RealScaleClass_card_le scales dimension Gamma small ell H totalAtoms rho
    exact count.trans (full_union_bound scales Gamma ell H totalAtoms rho rootExponent large atoms budget labels zeroAtoms)
  · letI : IsEmpty (RealScaleRegularFFixedSizeRhoFiber scales Gamma ell H totalAtoms rho) :=
      not_nonempty_iff.mp inhabited
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
    positivity

end
end Boltzmann.Molecule.Section10
