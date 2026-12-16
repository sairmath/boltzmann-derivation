module

public import Boltzmann.HardSphere.Equation588LiteralForestRepresentativeCoverage
public import Boltzmann.HardSphere.Equation571InitialForestNaturality
public import Boltzmann.HardSphere.Equation588InheritedKernelNaturality
public import Boltzmann.HardSphere.Equation587RegularSequenceTransport

/-!
# Actual literal-forest input transport

Source: Definitions 3.1--3.3, printed pages 25--27, the literal initial
forest following (5.71), page 54, and the full correspondence (5.87)--(5.94),
pages 57--59 of the locked paper.

The map below acts on actual admissible representative inputs. Physical
piece maps preserve ALL particle labels, not only root labels. The output
comparison is in the original corrected fixed-root quotient. No descent
under arbitrary root-only piece maps, multiplicity statement, weighted sum
identity, or bijection with the printed source summation is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- Two ACTUAL admissible inputs whose pieces are physically isomorphic
produce the same corrected class in the same literal root fiber. The
complete constructor qualifications are retained, not assumed for an
unqualified replacement. -/
theorem equation588LiteralForestRepresentativeInput_toRootFiber_eq_of_physicalPieceIso
    (source target : Equation588LiteralForestRepresentativeInput parameters ell H)
    (physicalIso : ∀ piece : PositiveCumulantLayerIndex ell.1,
      PhysicalLabeledMoleculeIso (source.1.pieces piece).1 (target.1.pieces piece).1) :
    equation588LiteralForestRepresentativeInput_toRootFiber source =
      equation588LiteralForestRepresentativeInput_toRootFiber target := by
  apply Subtype.ext
  apply Quotient.sound
  exact ⟨equation588CandidateLabeledMoleculeIsoOfPhysicalPieceIso
    source.1 target.1 source.2.2.1 target.2.2.1 physicalIso⟩

/-- Replace the actual piece data carriers, pulling every source label.
All exact qualification, descent, inherited-kernel and initial-forest
conditions are DERIVED. The original roots function, including H0, and the
literal initial forest are retained. No qualification of the new carriers
is added as a premise beyond their ordinary structural well-formedness. -/
def Equation588LiteralForestRepresentativeInput.transportData
    (input : Equation588LiteralForestRepresentativeInput parameters ell H)
    (targetData : PositiveCumulantLayerIndex ell.1 → MoleculeData)
    (targetWellFormed : ∀ piece, (targetData piece).WellFormed)
    (dataIso : ∀ piece,
      MoleculeDataIso (input.1.pieces piece).1.data (targetData piece)) :
    Equation588LiteralForestRepresentativeInput parameters ell H := by
  let target := input.1.transportData targetData targetWellFormed dataIso
  let physicalIso := input.1.transportData_physicalPieceIso
    targetData targetWellFormed dataIso
  refine ⟨target, input.2.1, ?_, input.2.2.2.1, ?_⟩
  · exact (equation588InheritedLabelKernelExact_iff_of_physicalPieceIso
      input.1 target physicalIso).mp input.2.2.1
  · exact (input.2.1.realizes_iff_of_physicalIso
      (physicalIso (equation588FirstPositiveLayer ell))).mpr input.2.2.2.2

/-- The complete literal root family is unchanged, including its zero layer. -/
@[simp] theorem Equation588LiteralForestRepresentativeInput.transportData_roots
    (input : Equation588LiteralForestRepresentativeInput parameters ell H)
    (targetData : PositiveCumulantLayerIndex ell.1 → MoleculeData)
    (targetWellFormed : ∀ piece, (targetData piece).WellFormed)
    (dataIso : ∀ piece,
      MoleculeDataIso (input.1.pieces piece).1.data (targetData piece)) :
    (input.transportData targetData targetWellFormed dataIso).1.roots =
      input.1.roots := rfl

/-- The transported input keeps the same literal initial-forest summand,
not merely an isomorphic graph or its support. -/
@[simp] theorem Equation588LiteralForestRepresentativeInput.transportData_forest
    (input : Equation588LiteralForestRepresentativeInput parameters ell H)
    (targetData : PositiveCumulantLayerIndex ell.1 → MoleculeData)
    (targetWellFormed : ∀ piece, (targetData piece).WellFormed)
    (dataIso : ∀ piece,
      MoleculeDataIso (input.1.pieces piece).1.data (targetData piece)) :
    (input.transportData targetData targetWellFormed dataIso).2.1 = input.2.1 := rfl

/-- The genuinely admissible transported input produces exactly the same
corrected fixed-root class. This proves a concrete representative transport,
not descent under arbitrary unchanged-label coarse representative choices. -/
theorem Equation588LiteralForestRepresentativeInput.transportData_toRootFiber
    (input : Equation588LiteralForestRepresentativeInput parameters ell H)
    (targetData : PositiveCumulantLayerIndex ell.1 → MoleculeData)
    (targetWellFormed : ∀ piece, (targetData piece).WellFormed)
    (dataIso : ∀ piece,
      MoleculeDataIso (input.1.pieces piece).1.data (targetData piece)) :
    equation588LiteralForestRepresentativeInput_toRootFiber
        (input.transportData targetData targetWellFormed dataIso) =
      equation588LiteralForestRepresentativeInput_toRootFiber input :=
  (equation588LiteralForestRepresentativeInput_toRootFiber_eq_of_physicalPieceIso
    input (input.transportData targetData targetWellFormed dataIso)
    (input.1.transportData_physicalPieceIso targetData targetWellFormed dataIso)).symm

end

end Boltzmann.HardSphere
