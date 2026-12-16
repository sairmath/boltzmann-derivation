module

public import Boltzmann.Estimates.Proposition72TruncationProfiledRecovery
public import Boltzmann.HardSphere.Proposition72NaturalCapCountingScope

/-!
# Inject original real truncation classes into the full finite code

The original real source keeps its exceptional top and strict real
truncation trigger. Each original fixed-size/rho class is read using an
actual representative; equality of readers gives equality in that same
original quotient through the proved complete labeled reconstruction.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10
open Classical Boltzmann.HardSphere
noncomputable section

/-- The existing original fixed-root, fixed-size/rho construction applied
to the literal real truncation predicate, including its strict trigger. -/
abbrev RealScaleTruncationFFixedSizeRhoFiber (scales : RealScaleSequence) (Gamma : ℕ)
    (ell : PositiveCumulantLayerIndex scales.layers) (H : Finset ℕ) (totalAtoms rho : ℕ) :=
  Proposition72FixedSizeRhoFiber (RealScaleTruncationFClauses scales Gamma ell) H totalAtoms rho

/-- The existing full dependent finite code union at the original scales. -/
abbrev RealScaleSequence.proposition72TruncationCodeChoices (scales : RealScaleSequence)
    (ell : PositiveCumulantLayerIndex scales.layers) (H : Finset ℕ) (totalAtoms rho : ℕ) :=
  Proposition72ProfiledCodeChoices (PositiveCumulantLayerIndex ell.1) (Proposition72CodeInterface ell)
    totalAtoms rho scales.proposition72LineCap
    (proposition72InterfaceLower ell) (proposition72InterfaceUpper ell)
    (proposition72FirstLayer ell) (proposition72LastLayer ell) H

variable (scales : RealScaleSequence) (Gamma : ℕ)
variable (ell : PositiveCumulantLayerIndex scales.layers) (H : Finset ℕ) (totalAtoms rho : ℕ)

/-- Choose an actual representative from the original fixed-size/rho
fiber's own witness, retaining the literal original source predicate. -/
def proposition72TruncationClassRepresentative
    (fiber : RealScaleTruncationFFixedSizeRhoFiber scales Gamma ell H totalAtoms rho) :
    {M : LabeledMolecule // RealScaleTruncationFClauses scales Gamma ell M} :=
  Classical.choose fiber.2

/-- The chosen original representative retains class, atom count, rho and
literal root-label set simultaneously. No invariance premise is supplied. -/
theorem proposition72TruncationClassRepresentative_spec
    (fiber : RealScaleTruncationFFixedSizeRhoFiber scales Gamma ell H totalAtoms rho) :
    let M := proposition72TruncationClassRepresentative scales Gamma ell H totalAtoms rho fiber
    Quotient.mk (representativeSetoid (RealScaleTruncationFClauses scales Gamma ell)) M = fiber.1.1 ∧
      M.1.data.incidence.atomCount = totalAtoms ∧ M.1.definition71Rho = rho ∧
      M.1.labels.rootLabelSet M.1.data.layers = H := by
  have facts := Classical.choose_spec fiber.2
  refine ⟨facts.1, facts.2.1, facts.2.2, ?_⟩
  have same := congrArg classRootLabelSet facts.1
  exact same.trans fiber.1.2

variable (dimension : 1 ≤ scales.dimension)
variable (small : (Gamma : ℝ) + 2 ≤ |Real.log scales.epsilon|)

/-- Read the entire original representative into the full finite union. -/
def proposition72TruncationClassCode
    (fiber : RealScaleTruncationFFixedSizeRhoFiber scales Gamma ell H totalAtoms rho) :
    scales.proposition72TruncationCodeChoices ell H totalAtoms rho :=
  let M := proposition72TruncationClassRepresentative scales Gamma ell H totalAtoms rho fiber
  let facts := proposition72TruncationClassRepresentative_spec scales Gamma ell H totalAtoms rho fiber
  M.2.profiledCode dimension small facts.2.2.2 totalAtoms rho facts.2.1 facts.2.2.1

/-- Actual reader equality proves equality in the original real-source
quotient, rather than equality of an auxiliary smaller class family. -/
theorem proposition72TruncationClassCode_injective :
    Function.Injective
      (proposition72TruncationClassCode scales Gamma ell H totalAtoms rho dimension small) := by
  intro first second same
  let M := proposition72TruncationClassRepresentative scales Gamma ell H totalAtoms rho first
  let N := proposition72TruncationClassRepresentative scales Gamma ell H totalAtoms rho second
  have factsM := proposition72TruncationClassRepresentative_spec scales Gamma ell H totalAtoms rho first
  have factsN := proposition72TruncationClassRepresentative_spec scales Gamma ell H totalAtoms rho second
  have classes := M.2.profiledCode_eq_originalClass N.2 dimension small factsM.2.2.2 factsN.2.2.2
    totalAtoms rho factsM.2.1 factsM.2.2.1 factsN.2.1 factsN.2.2.1
    (RealScaleTruncationFClauses scales Gamma ell) M.2 N.2 same
  apply Subtype.ext
  apply Subtype.ext
  exact factsM.1.symm.trans (classes.trans factsN.1)

include dimension small

/-- The original real truncation class fiber is finite by the proved
injection into the genuinely finite whole dependent code carrier. -/
theorem proposition72TruncationClass_finite :
    Finite (RealScaleTruncationFFixedSizeRhoFiber scales Gamma ell H totalAtoms rho) :=
  Finite.of_injective _
    (proposition72TruncationClassCode_injective scales Gamma ell H totalAtoms rho dimension small)

/-- The original class count is bounded by the whole finite code union. -/
theorem proposition72TruncationClass_card_le :
    Nat.card (RealScaleTruncationFFixedSizeRhoFiber scales Gamma ell H totalAtoms rho) ≤
      Nat.card (scales.proposition72TruncationCodeChoices ell H totalAtoms rho) :=
  Nat.card_le_card_of_injective _
    (proposition72TruncationClassCode_injective scales Gamma ell H totalAtoms rho dimension small)

end
end Boltzmann.Molecule.Section10
