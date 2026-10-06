module

public import Boltzmann.HardSphere.Equation588PiecewiseLabeledCandidateIso
public import Boltzmann.HardSphere.Equation588InitialForestSummandBridge

/-!
# Exact prescribed-root-fiber equality under compatible actual piece maps

Source: root-label classes in Definition 3.3, printed page 26; the regular
F class in Definition 3.20, pages 31--32; the literal forest summands of
(5.71), page 54, reused in (5.87), and the prescribed root fiber of (5.88),
pages 57--58, of the locked arXiv:2408.07818v3 paper.

The actual full labeled isomorphism identifies two supplied qualifying
forward constructors in their exact prescribed root fiber. Each constructor
keeps its OWN full inherited-label kernel, literal forest on its OWN H0,
and that forest's complete realization of its own first piece. The outer
parameters, ell, terminal root set, and terminal cap are common.
No equality of forests or H0 is required; neither is silently identified.

This compares the displayed inputs through proved full labeled compatibility.
It does not prove qualifying-input existence, interface compatibility from
bare source classes, a universal kernel, reverse coverage, finite root
fibers, the full (5.71) summation, or the full (5.88) sum/integral identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- The two supplied qualifying constructors agree in the exact prescribed
root fiber through their actual labeled isomorphism, even when their
literal initial-forest carriers and witnesses differ. -/
theorem equation588CandidateSourceExactFRootFiberOfLiteralInitialForest_eq_of_pieceIso
    (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (pieceIso : ∀ piece : PositiveCumulantLayerIndex ell.1,
      LabeledMoleculeIso (source.pieces piece).1 (target.pieces piece).1)
    (compatible : Equation588PiecewiseInterfaceCompatible source target
      (fun piece => (pieceIso piece).dataIso))
    (sourceKernel : Equation588InheritedLabelKernelExact source)
    (targetKernel : Equation588InheritedLabelKernelExact target)
    (hterminal : H.card ≤ parameters.A ell.1)
    (sourceForest : Equation571InitialForestSummand
      (source.roots (equation588ZeroRootIndex ell)))
    (sourceIdentification : sourceForest.Realizes
      (source.pieces (equation588FirstPositiveLayer ell)).1)
    (targetForest : Equation571InitialForestSummand
      (target.roots (equation588ZeroRootIndex ell)))
    (targetIdentification : targetForest.Realizes
      (target.pieces (equation588FirstPositiveLayer ell)).1) :
    equation588CandidateSourceExactFRootFiberOfLiteralInitialForest
        source sourceKernel hterminal sourceForest sourceIdentification =
      equation588CandidateSourceExactFRootFiberOfLiteralInitialForest
        target targetKernel hterminal targetForest targetIdentification := by
  apply Subtype.ext
  exact Quotient.sound
    ⟨equation588CandidateLabeledMoleculeIsoOfPieceIso
      source target pieceIso compatible sourceKernel targetKernel⟩

end

end Boltzmann.HardSphere
