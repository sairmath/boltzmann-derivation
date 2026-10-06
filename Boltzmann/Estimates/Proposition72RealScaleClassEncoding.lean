module

public import Boltzmann.HardSphere.Proposition72OriginalClassEncoding
public import Boltzmann.Molecule.Section10.Proposition72AuxiliaryStructuralCaps
public import Boltzmann.Estimates.Proposition72RealScaleCanonicalLineCap

/-!
# Original real-scale regular-F class injection into the whole finite code

The source is the existing literal real-scale predicate and its OWN
Definition-3.3 representative setoid, fixed literal root fiber, atom count
and Definition-7.1 rho. Auxiliary scales supply structural membership only.
The common finite line cap uses the ORIGINAL epsilon and size exponent.
The actual full reader and full labeled decoder prove the class injection.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10

open Classical Boltzmann.HardSphere
noncomputable section

/-- The existing fixed-size/rho construction on the ORIGINAL real predicate. -/
abbrev RealScaleRegularFFixedSizeRhoFiber (scales : RealScaleSequence) (Gamma : ℕ)
    (ell : PositiveCumulantLayerIndex scales.layers) (H : Finset ℕ) (totalAtoms rho : ℕ) :=
  Proposition72FixedSizeRhoFiber (RealScaleRegularFClauses scales Gamma ell) H totalAtoms rho

/-- The complete finite profile union; its line cap uses the original scale.
The auxiliary layer has the proved identical literal original index. -/
abbrev RealScaleSequence.proposition72CodeChoices (scales : RealScaleSequence) (Gamma : ℕ)
    (ell : PositiveCumulantLayerIndex scales.layers) (H : Finset ℕ) (totalAtoms rho : ℕ) :=
  let auxiliary := proposition72AuxiliaryStructuralCaps scales Gamma ell
  Proposition72ProfiledCodeChoices (PositiveCumulantLayerIndex auxiliary.layer.1)
    (Proposition72CodeInterface auxiliary.layer) totalAtoms rho scales.proposition72LineCap
    (proposition72InterfaceLower auxiliary.layer) (proposition72InterfaceUpper auxiliary.layer)
    (proposition72FirstLayer auxiliary.layer) (equation587TerminalPositiveLayer auxiliary.layer) H

variable (scales : RealScaleSequence) (dimension : 1 ≤ scales.dimension)
variable (Gamma : ℕ) (small : (Gamma : ℝ) + 2 ≤ |Real.log scales.epsilon|)
variable (ell : PositiveCumulantLayerIndex scales.layers) (H : Finset ℕ) (totalAtoms rho : ℕ)

/-- Actual code of each original real-family class. Every required structural
membership and common line bound is proved from the original source clauses. -/
def proposition72RealScaleClassCode :
    RealScaleRegularFFixedSizeRhoFiber scales Gamma ell H totalAtoms rho →
      scales.proposition72CodeChoices Gamma ell H totalAtoms rho :=
  let auxiliary := proposition72AuxiliaryStructuralCaps scales Gamma ell
  proposition72OriginalClassCode auxiliary.parameters auxiliary.layer
    (RealScaleRegularFClauses scales Gamma ell)
    (fun _ source => source.toAuxiliaryExactRepresentative auxiliary)
    scales.proposition72LineCap
    (fun _ source => source.lineCount_le_proposition72LineCap dimension small)
    H totalAtoms rho

/-- Equal actual codes imply equality in the ORIGINAL real-family quotient. -/
theorem proposition72RealScaleClassCode_injective :
    Function.Injective (proposition72RealScaleClassCode scales dimension Gamma small ell H totalAtoms rho) :=
  let auxiliary := proposition72AuxiliaryStructuralCaps scales Gamma ell
  proposition72OriginalClassCode_injective auxiliary.parameters auxiliary.layer
    (RealScaleRegularFClauses scales Gamma ell)
    (fun _ source => source.toAuxiliaryExactRepresentative auxiliary)
    scales.proposition72LineCap
    (fun _ source => source.lineCount_le_proposition72LineCap dimension small)
    H totalAtoms rho

include dimension small

/-- The original real fixed-size/rho class fiber is genuinely finite. -/
theorem proposition72RealScaleClass_finite :
    Finite (RealScaleRegularFFixedSizeRhoFiber scales Gamma ell H totalAtoms rho) :=
  Finite.of_injective _
    (proposition72RealScaleClassCode_injective scales dimension Gamma small ell H totalAtoms rho)

/-- Count the ORIGINAL real-family classes by the complete finite code union.
No family equality with auxiliary scales or counting hypothesis is used. -/
theorem proposition72RealScaleClass_card_le :
    Nat.card (RealScaleRegularFFixedSizeRhoFiber scales Gamma ell H totalAtoms rho) ≤
      Nat.card (scales.proposition72CodeChoices Gamma ell H totalAtoms rho) :=
  Nat.card_le_card_of_injective _
    (proposition72RealScaleClassCode_injective scales dimension Gamma small ell H totalAtoms rho)

end
end Boltzmann.Molecule.Section10
