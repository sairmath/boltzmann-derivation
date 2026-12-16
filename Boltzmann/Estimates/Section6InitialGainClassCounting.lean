module

public import Boltzmann.Estimates.Section6InitialGainClassEncoding
public import Boltzmann.Estimates.Section6InitialGainCountingBounds

/-!
# Quantitative counts for the actual gain-preserving source classes

Both fixed-size/rho fibers are in the original corrected root quotients
used by the actual Chapter 6 whole-integral sums. Their genuine class
injection and actual carrier bounds supply the numerical estimate below.
The universal atom constant and complete-profile exponent remain unchanged;
no gain is forgotten, no extra gain-size sum is introduced, and no whole-Q
integral rate is asserted by this counting result.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6InitialGainClassCounting
open Classical Boltzmann.Molecule Boltzmann.Molecule.Section10 Boltzmann.HardSphere
open Section6InitialGainClassEncoding Section6InitialGainSourceSize
open Section6InitialGainCountingBounds
noncomputable section

/-- Quantitative counting in the SAME corrected regular root-class fiber,
with original atoms, physical rho and every actual gain end retained. -/
theorem regular_counting
    (parameters : Proposition325Parameters) (dimension : 1 ≤ parameters.scaleDimension)
    (small : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|)
    (ell : PositiveCumulantLayerIndex parameters.L) (H : Finset ℕ) (nonempty : H.Nonempty)
    (h : ℕ) (labels : (H.card : ℝ) ≤ |Real.log parameters.epsilon| ^ h)
    (m rho : ℕ) :
    Finite (RegularFixedSizeRhoFiber parameters ell H m rho) ∧
      (Nat.card (RegularFixedSizeRhoFiber parameters ell H m rho) : ℝ) ≤
        (3125 * 2 ^ 33 : ℝ) ^ m *
          |Real.log parameters.epsilon| ^ (countingExponent parameters h * rho) := by
  obtain ⟨finite, count⟩ := regular_finite_and_card_le parameters ell H m rho
  refine ⟨finite, ?_⟩
  by_cases inhabited : Nonempty (RegularFixedSizeRhoFiber parameters ell H m rho)
  · obtain ⟨fiber⟩ := inhabited
    obtain ⟨representative, _class, atoms, budget⟩ := fiber.2
    have geometry : Proposition72LayeredCodeGeometry ell representative.1.molecule :=
      ⟨representative.2.1.1, representative.2.1.2.1, representative.2.1.2.2.1⟩
    have bound := actual_profiledCode_card_le parameters dimension small ell H nonempty h labels
      representative.1 geometry representative.2.2.2
      (regular_rawBounds parameters ell representative.1 representative.2.1)
    rw [atoms, budget] at bound
    exact (Nat.cast_le.mpr count).trans bound
  · letI : IsEmpty (RegularFixedSizeRhoFiber parameters ell H m rho) :=
      not_nonempty_iff.mp inhabited
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
    positivity

/-- The actual bounded error fiber has the same numerical count, with its
original exceptional top and retained caps. No regular-source replacement
or unqualified target counting hypothesis is used. -/
theorem boundedError_counting
    (parameters : Proposition325Parameters) (dimension : 1 ≤ parameters.scaleDimension)
    (small : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|)
    (ell : PositiveCumulantLayerIndex parameters.L) (H : Finset ℕ) (nonempty : H.Nonempty)
    (h : ℕ) (labels : (H.card : ℝ) ≤ |Real.log parameters.epsilon| ^ h)
    (m rho : ℕ) :
    Finite (ErrorFixedSizeRhoFiber parameters ell H m rho) ∧
      (Nat.card (ErrorFixedSizeRhoFiber parameters ell H m rho) : ℝ) ≤
        (3125 * 2 ^ 33 : ℝ) ^ m *
          |Real.log parameters.epsilon| ^ (countingExponent parameters h * rho) := by
  obtain ⟨finite, count⟩ := error_finite_and_card_le parameters ell H m rho
  refine ⟨finite, ?_⟩
  by_cases inhabited : Nonempty (ErrorFixedSizeRhoFiber parameters ell H m rho)
  · obtain ⟨fiber⟩ := inhabited
    obtain ⟨representative, _class, atoms, budget⟩ := fiber.2
    have geometry : Proposition72LayeredCodeGeometry ell representative.1.molecule :=
      ⟨representative.2.1.1.1, representative.2.1.1.2.1, representative.2.1.1.2.2.1⟩
    have bound := actual_profiledCode_card_le parameters dimension small ell H nonempty h labels
      representative.1 geometry representative.2.2.2
      (boundedError_rawBounds parameters ell representative.1 representative.2.1)
    rw [atoms, budget] at bound
    exact (Nat.cast_le.mpr count).trans bound
  · letI : IsEmpty (ErrorFixedSizeRhoFiber parameters ell H m rho) :=
      not_nonempty_iff.mp inhabited
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
    positivity

end
end Boltzmann.Estimates.Section6InitialGainClassCounting
