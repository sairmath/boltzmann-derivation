module

public import Boltzmann.HardSphere.Proposition72ProfiledCodeRecovery

/-!
# Actual injection of original fixed-size/rho classes into finite codes

Choose a representative from the EXISTING fixed-size/rho fiber certificate.
Its complete original numerical profile and actual code are read into the
whole finite union. Equal codes reconstruct a labeled isomorphism and hence
equality in the ORIGINAL predicate's setoid. No invariance of the chosen
code or auxiliary quotient substitution is required or assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule
noncomputable section

variable (parameters : Proposition325Parameters)
variable (ell : PositiveCumulantLayerIndex parameters.L)
variable (predicate : LabeledMolecule → Prop)
variable (structural : ∀ M, predicate M → MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M)
variable (P : ℕ) (lineBounds : ∀ M, predicate M → M.data.incidence.lineCount ≤ P)
variable (H : Finset ℕ) (totalAtoms rho : ℕ)

private def chosen (fiber : Proposition72FixedSizeRhoFiber predicate H totalAtoms rho) :
    {M : LabeledMolecule // predicate M} := Classical.choose fiber.2

private theorem chosen_class (fiber : Proposition72FixedSizeRhoFiber predicate H totalAtoms rho) :
    Quotient.mk (representativeSetoid predicate) (chosen predicate H totalAtoms rho fiber) = fiber.1.1 :=
  (Classical.choose_spec fiber.2).1

private theorem chosen_atoms (fiber : Proposition72FixedSizeRhoFiber predicate H totalAtoms rho) :
    (chosen predicate H totalAtoms rho fiber).1.data.incidence.atomCount = totalAtoms :=
  (Classical.choose_spec fiber.2).2.1

private theorem chosen_rho (fiber : Proposition72FixedSizeRhoFiber predicate H totalAtoms rho) :
    (chosen predicate H totalAtoms rho fiber).1.definition71Rho = rho :=
  (Classical.choose_spec fiber.2).2.2

private theorem chosen_roots (fiber : Proposition72FixedSizeRhoFiber predicate H totalAtoms rho) :
    (chosen predicate H totalAtoms rho fiber).1.labels.rootLabelSet
      (chosen predicate H totalAtoms rho fiber).1.data.layers = H := by
  have same := congrArg classRootLabelSet (chosen_class predicate H totalAtoms rho fiber)
  exact same.trans fiber.1.2

/-- Read the actual chosen representative of each ORIGINAL class into the
whole finite code union, retaining all source numerical counts and labels. -/
def proposition72OriginalClassCode (fiber : Proposition72FixedSizeRhoFiber predicate H totalAtoms rho) :
    Proposition72ProfiledCodeChoices (PositiveCumulantLayerIndex ell.1) (Proposition72CodeInterface ell)
      totalAtoms rho P (proposition72InterfaceLower ell) (proposition72InterfaceUpper ell)
      (proposition72FirstLayer ell) (equation587TerminalPositiveLayer ell) H :=
  let M := chosen predicate H totalAtoms rho fiber
  proposition72ActualProfiledCode parameters ell M.1 (structural M.1 M.2) totalAtoms rho P
    (chosen_atoms predicate H totalAtoms rho fiber) (chosen_rho predicate H totalAtoms rho fiber)
    (lineBounds M.1 M.2) (chosen_roots predicate H totalAtoms rho fiber)

/-- This is an actual class injection: equality of the read codes is
decoded to equality in the ORIGINAL predicate's own quotient. -/
theorem proposition72OriginalClassCode_injective :
    Function.Injective
      (proposition72OriginalClassCode parameters ell predicate structural P lineBounds H totalAtoms rho) := by
  intro first second same
  let M := chosen predicate H totalAtoms rho first
  let N := chosen predicate H totalAtoms rho second
  have classes := proposition72ActualProfiledCode_eq_originalClass parameters ell M.1 N.1
    (structural M.1 M.2) (structural N.1 N.2) totalAtoms rho P
    (chosen_atoms predicate H totalAtoms rho first) (chosen_rho predicate H totalAtoms rho first)
    (chosen_atoms predicate H totalAtoms rho second) (chosen_rho predicate H totalAtoms rho second)
    (lineBounds M.1 M.2) (lineBounds N.1 N.2)
    (chosen_roots predicate H totalAtoms rho first) (chosen_roots predicate H totalAtoms rho second)
    predicate M.2 N.2 same
  apply Subtype.ext
  apply Subtype.ext
  exact (chosen_class predicate H totalAtoms rho first).symm.trans
    (classes.trans (chosen_class predicate H totalAtoms rho second))

include parameters ell structural P lineBounds

/-- Finiteness of the ORIGINAL class fiber follows from the proved injection
into the genuinely finite whole code union. -/
theorem proposition72OriginalClass_finite :
    Finite (Proposition72FixedSizeRhoFiber predicate H totalAtoms rho) :=
  Finite.of_injective _
    (proposition72OriginalClassCode_injective parameters ell predicate structural P lineBounds H totalAtoms rho)

/-- The original class count is bounded by the WHOLE finite profiled carrier. -/
theorem proposition72OriginalClass_card_le :
    Nat.card (Proposition72FixedSizeRhoFiber predicate H totalAtoms rho) ≤
      Nat.card (Proposition72ProfiledCodeChoices (PositiveCumulantLayerIndex ell.1)
        (Proposition72CodeInterface ell) totalAtoms rho P
        (proposition72InterfaceLower ell) (proposition72InterfaceUpper ell)
        (proposition72FirstLayer ell) (equation587TerminalPositiveLayer ell) H) :=
  Nat.card_le_card_of_injective _
    (proposition72OriginalClassCode_injective parameters ell predicate structural P lineBounds H totalAtoms rho)

end
end Boltzmann.HardSphere
