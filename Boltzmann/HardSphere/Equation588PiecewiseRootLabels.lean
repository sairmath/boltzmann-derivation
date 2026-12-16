module

public import Boltzmann.HardSphere.Equation588PiecewiseRawLineEquiv
public import Boltzmann.HardSphere.Equation588CandidateCrossingRootEquiv

/-!
# Actual candidate root labels under compatible labeled piece maps

Source: root-label equivalence in Definition 3.3, printed page 26, and
the terminal root fiber after the merge (5.88), pages 57--58, of the
locked arXiv:2408.07818v3 paper.

Every actual candidate root is represented by an actual terminal-piece
root through the full root-line equivalence. The actual raw-line map and
both piece-label naming laws reduce the label equality to the terminal
piece's root-label law. No representative is inferred from its label.

The piece maps preserve root labels, and the forward adjacent-interface
square is a separate input. BOTH full inherited-label kernels remain
explicit so that both labeled candidates exist. No all-line label law,
forest, H0 equality, or global candidate molecule isomorphism is assumed.
This is not arbitrary coarse source-class descent or the full (5.88).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- Root labels commute with the actual committed raw-line equivalence.
Only an actual terminal-piece root-label law is used; non-root labels may vary. -/
theorem equation588Candidate_rootLabel_of_pieceIso
    (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (pieceIso : ∀ piece : PositiveCumulantLayerIndex ell.1,
      LabeledMoleculeIso (source.pieces piece).1 (target.pieces piece).1)
    (compatible : Equation588PiecewiseInterfaceCompatible source target
      (fun piece => (pieceIso piece).dataIso))
    (sourceKernel : Equation588InheritedLabelKernelExact source)
    (targetKernel : Equation588InheritedLabelKernelExact target)
    (line : (equation588CandidateRawIncidence source).Line)
    (hroot : (equation588CandidateLayerData source).IsRootLine line) :
    equation588CandidateLineLabeling target targetKernel
        (equation588CandidateRawLineEquivOfPieceIso source target
          (fun piece => (pieceIso piece).dataIso) compatible line) =
      equation588CandidateLineLabeling source sourceKernel line := by
  obtain ⟨root, rootName⟩ :=
    (equation588TerminalRootLineEquivCandidateRootLines source).surjective
      ⟨line, ((equation588CandidateLayerData source).mem_rootLines line).mpr hroot⟩
  have lineName : equation588PieceLineToCandidateRaw source
      (equation587TerminalPositiveLayer ell) root.1 = line :=
    congrArg Subtype.val rootName
  rw [← lineName, equation588CandidateRawLineEquivOfPieceIso_pieceLine]
  simp only [equation588PieceLineToCandidateRaw, equation588CandidateLineLabeling_mk]
  exact (pieceIso (equation587TerminalPositiveLayer ell)).rootLabel_map root.1 root.2

end

end Boltzmann.HardSphere
