module

public import Boltzmann.HardSphere.Equation588PiecewiseLabeledCandidateIso

/-!
# Inherited-label kernel transport under physical piece isomorphisms

Source: Definitions 3.1--3.3, printed pages 25--27, and the complete
equation-(5.87)--(5.94) correspondence, pages 57--59 of the locked paper.

Actual physical-label piece isomorphisms preserve every tagged label and
derive the exact adjacent-interface square. The existing tagged-line
equivalence and generated-relation equivalence therefore transport the full
inherited-label kernel in both directions. The candidate consumer needs
only the source kernel; its target kernel is proved, not assumed.

The physical piece maps preserve ALL labels, whereas the resulting candidate
map preserves root labels. This does not assert transport under arbitrary
root-only piece maps, a universal kernel, literal-forest transport, a marked
source quotient, physical support, or the weighted equation (5.88).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- The full inherited-label kernel is invariant under actual piecewise
isomorphisms preserving every physical label. No target kernel or separate
interface compatibility is assumed. -/
theorem equation588InheritedLabelKernelExact_iff_of_physicalPieceIso
    (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (physicalIso : ∀ piece : PositiveCumulantLayerIndex ell.1,
      PhysicalLabeledMoleculeIso (source.pieces piece).1 (target.pieces piece).1) :
    Equation588InheritedLabelKernelExact source ↔
      Equation588InheritedLabelKernelExact target := by
  let pieceIso := fun piece => (physicalIso piece).dataIso
  let lineEquiv := equation588TaggedLineEquivOfPieceIso source target pieceIso
  have compatible := equation588PhysicalPieceIso_interfaceCompatible source target physicalIso
  have labels (line : Equation588TaggedLine source) :
      equation588TaggedLineLabel target (lineEquiv line) =
        equation588TaggedLineLabel source line :=
    (physicalIso line.1).label_map line.2
  constructor
  · intro sourceKernel first second equal
    obtain ⟨first, rfl⟩ := lineEquiv.surjective first
    obtain ⟨second, rfl⟩ := lineEquiv.surjective second
    apply (equation588TaggedLineEqvGen_iff_of_pieceIso
      source target pieceIso compatible first second).mp
    exact sourceKernel first second
      ((labels first).symm.trans (equal.trans (labels second)))
  · intro targetKernel first second equal
    apply (equation588TaggedLineEqvGen_iff_of_pieceIso
      source target pieceIso compatible first second).mpr
    exact targetKernel (lineEquiv first) (lineEquiv second)
      ((labels first).trans (equal.trans (labels second).symm))

/-- Actual physical piece maps and the source kernel construct the full
root-label candidate isomorphism. The former independent target-kernel
premise is discharged by the proved kernel transport. -/
def equation588CandidateLabeledMoleculeIsoOfPhysicalPieceIsoOfSourceKernel
    (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (sourceKernel : Equation588InheritedLabelKernelExact source)
    (physicalIso : ∀ piece : PositiveCumulantLayerIndex ell.1,
      PhysicalLabeledMoleculeIso (source.pieces piece).1 (target.pieces piece).1) :
    LabeledMoleculeIso (equation588CandidateLabeledMolecule source sourceKernel)
      (equation588CandidateLabeledMolecule target
        ((equation588InheritedLabelKernelExact_iff_of_physicalPieceIso
          source target physicalIso).mp sourceKernel)) :=
  equation588CandidateLabeledMoleculeIsoOfPhysicalPieceIso source target sourceKernel
    ((equation588InheritedLabelKernelExact_iff_of_physicalPieceIso
      source target physicalIso).mp sourceKernel) physicalIso

end

end Boltzmann.HardSphere
