module

public import Boltzmann.Estimates.Proposition72TCodePowerBound
public import Boltzmann.Estimates.Section10RealScaleTSize
public import Boltzmann.Estimates.Proposition72RealScaleCanonicalLineCap

/-!
# Original real T class injection and quantitative count

The source is the literal real-scale T predicate and its OWN original
root-labeled fixed-size/rho quotient. Its existing exact-T ceiling inclusion
and original real size bound supply the actual finite-code reader. Equal
codes construct the original labeled isomorphism, proving an injection.
The whole finite code count gives the final logarithmic-power bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10

open Classical Boltzmann.HardSphere
noncomputable section

/-- The existing fixed-root/size/rho construction for the ORIGINAL real T source. -/
abbrev RealScaleTFixedSizeRhoFiber (scales : RealScaleSequence) (Gamma : ℕ)
    (ell : PositiveCumulantLayerIndex scales.layers) (H : Finset ℕ) (totalAtoms rho : ℕ) :=
  Proposition72FixedSizeRhoFiber (RealScaleTClauses scales Gamma ell) H totalAtoms rho

variable (scales : RealScaleSequence) (dimension : 1 ≤ scales.dimension)
variable (Gamma : ℕ) (small : (Gamma : ℝ) + 2 ≤ |Real.log scales.epsilon|)
variable (ell : PositiveCumulantLayerIndex scales.layers) (H : Finset ℕ) (totalAtoms rho : ℕ)

include small in
private theorem logLarge : 1 ≤ |Real.log scales.epsilon| := by
  have := Nat.cast_nonneg (α := ℝ) Gamma
  linarith

private def chosen (fiber : RealScaleTFixedSizeRhoFiber scales Gamma ell H totalAtoms rho) :
    {M : LabeledMolecule // RealScaleTClauses scales Gamma ell M} := Classical.choose fiber.2

private theorem chosen_class (fiber : RealScaleTFixedSizeRhoFiber scales Gamma ell H totalAtoms rho) :
    Quotient.mk (representativeSetoid (RealScaleTClauses scales Gamma ell))
      (chosen scales Gamma ell H totalAtoms rho fiber) = fiber.1.1 :=
  (Classical.choose_spec fiber.2).1

private theorem chosen_atoms (fiber : RealScaleTFixedSizeRhoFiber scales Gamma ell H totalAtoms rho) :
    (chosen scales Gamma ell H totalAtoms rho fiber).1.data.incidence.atomCount = totalAtoms :=
  (Classical.choose_spec fiber.2).2.1

private theorem chosen_rho (fiber : RealScaleTFixedSizeRhoFiber scales Gamma ell H totalAtoms rho) :
    (chosen scales Gamma ell H totalAtoms rho fiber).1.definition71Rho = rho :=
  (Classical.choose_spec fiber.2).2.2

/-- The actual complete original T code of a representative certified to have
the fixed original atom count and rho; its line cap uses original epsilon. -/
def proposition72RealTClassCode (fiber : RealScaleTFixedSizeRhoFiber scales Gamma ell H totalAtoms rho) :
    Proposition72TCompleteCode totalAtoms rho scales.proposition72LineCap :=
  let M := chosen scales Gamma ell H totalAtoms rho fiber
  proposition72TActualCompleteCode (M.2.toExactRepresentative (logLarge scales Gamma small))
    totalAtoms rho scales.proposition72LineCap
    (chosen_atoms scales Gamma ell H totalAtoms rho fiber)
    (chosen_rho scales Gamma ell H totalAtoms rho fiber)
    (RealScaleTClauses.lineCount_le_floor_log_pow scales dimension Gamma small ell M.1 M.2)

/-- Equal actual T codes recover equality in the ORIGINAL real source's own
setoid, with no substitution of an auxiliary natural-cap quotient. -/
theorem proposition72RealTClassCode_injective :
    Function.Injective (proposition72RealTClassCode scales dimension Gamma small ell H totalAtoms rho) := by
  intro first second same
  let M := chosen scales Gamma ell H totalAtoms rho first
  let N := chosen scales Gamma ell H totalAtoms rho second
  let sourceM := M.2.toExactRepresentative (logLarge scales Gamma small)
  let sourceN := N.2.toExactRepresentative (logLarge scales Gamma small)
  have iso := proposition72TActualCompleteCode_eq_labeledIso sourceM totalAtoms rho scales.proposition72LineCap
    (chosen_atoms scales Gamma ell H totalAtoms rho first) (chosen_rho scales Gamma ell H totalAtoms rho first)
    (RealScaleTClauses.lineCount_le_floor_log_pow scales dimension Gamma small ell M.1 M.2)
    sourceN (chosen_atoms scales Gamma ell H totalAtoms rho second) (chosen_rho scales Gamma ell H totalAtoms rho second)
    (RealScaleTClauses.lineCount_le_floor_log_pow scales dimension Gamma small ell N.1 N.2) same
  have classes : Quotient.mk (representativeSetoid (RealScaleTClauses scales Gamma ell)) M =
      Quotient.mk (representativeSetoid (RealScaleTClauses scales Gamma ell)) N := Quotient.sound ⟨iso⟩
  apply Subtype.ext
  apply Subtype.ext
  exact (chosen_class scales Gamma ell H totalAtoms rho first).symm.trans
    (classes.trans (chosen_class scales Gamma ell H totalAtoms rho second))

include dimension small

/-- Original real T classes are finite via the proved actual finite-code injection. -/
theorem proposition72RealTClass_finite :
    Finite (RealScaleTFixedSizeRhoFiber scales Gamma ell H totalAtoms rho) :=
  Finite.of_injective _
    (proposition72RealTClassCode_injective scales dimension Gamma small ell H totalAtoms rho)

/-- Proposition 7.2's T count with a universal atom constant, on the ORIGINAL
real-family quotient, exact original atom count and Definition-7.1 rho.
The root label is fixed by the source, so no assumption on H's size is needed. -/
theorem proposition72RealT_counting :
    Finite (RealScaleTFixedSizeRhoFiber scales Gamma ell H totalAtoms rho) ∧
      (Nat.card (RealScaleTFixedSizeRhoFiber scales Gamma ell H totalAtoms rho) : ℝ) ≤
        (3125 * 2 ^ 33 : ℝ) ^ totalAtoms *
          |Real.log scales.epsilon| ^ ((3 * scales.sizeExponent + 5) * rho) := by
  refine ⟨proposition72RealTClass_finite scales dimension Gamma small ell H totalAtoms rho, ?_⟩
  by_cases inhabited : Nonempty (RealScaleTFixedSizeRhoFiber scales Gamma ell H totalAtoms rho)
  · obtain ⟨fiber⟩ := inhabited
    obtain ⟨M, _, atoms, budget⟩ := fiber.2
    have large : 2 ≤ |Real.log scales.epsilon| := by
      have := Nat.cast_nonneg (α := ℝ) Gamma
      linarith
    have atomBound : (totalAtoms : ℝ) ≤ |Real.log scales.epsilon| ^ scales.sizeExponent := by
      rw [← atoms]
      exact realScaleT_atomCount_cast_le_log_pow scales dimension Gamma small ell M.1 M.2
    have positive : 1 ≤ rho := by
      rw [← budget]
      exact proposition72T_rho_positive (M.2.toExactRepresentative (logLarge scales Gamma small))
    have count : (Nat.card (RealScaleTFixedSizeRhoFiber scales Gamma ell H totalAtoms rho) : ℝ) ≤
        Nat.card (Proposition72TCompleteCode totalAtoms rho scales.proposition72LineCap) := by
      exact_mod_cast Nat.card_le_card_of_injective _
        (proposition72RealTClassCode_injective scales dimension Gamma small ell H totalAtoms rho)
    exact count.trans (proposition72TCompleteCode_card_le_power totalAtoms rho scales.proposition72LineCap
      |Real.log scales.epsilon| large scales.sizeExponent atomBound scales.proposition72LineCap_cast_le positive)
  · letI : IsEmpty (RealScaleTFixedSizeRhoFiber scales Gamma ell H totalAtoms rho) := not_nonempty_iff.mp inhabited
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
    positivity

end
end Boltzmann.Molecule.Section10
