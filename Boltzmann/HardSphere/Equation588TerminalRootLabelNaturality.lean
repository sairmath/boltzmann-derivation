module

public import Boltzmann.HardSphere.Equation588PiecewiseRootLabels
public import Boltzmann.HardSphere.Equation588PiecewiseCandidateMoleculeIso

/-!
# Existing global root recovery with only terminal-piece label preservation

This is the minimal input generalization needed by Proposition 7.2, where
only the terminal root particles are labeled. All piece maps retain complete
molecule data, and the actual adjacent interface square is explicit. The
existing full terminal-root equivalence and piece-line naming laws reduce
the global label statement to its actual terminal root. No preservation of
intermediate root labels or non-root labels is imposed or counted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
variable (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
variable (pieceIso : ∀ k : PositiveCumulantLayerIndex ell.1,
  MoleculeDataIso (source.pieces k).1.data (target.pieces k).1.data)
variable (compatible : Equation588PiecewiseInterfaceCompatible source target pieceIso)
variable (terminalLabels : ∀ line,
  (source.pieces (equation587TerminalPositiveLayer ell)).1.data.layers.IsRootLine line →
    (target.pieces (equation587TerminalPositiveLayer ell)).1.labels
      ((pieceIso (equation587TerminalPositiveLayer ell)).incidenceIso.lineEquiv line) =
        (source.pieces (equation587TerminalPositiveLayer ell)).1.labels line)
variable (sourceKernel : Equation588InheritedLabelKernelExact source)
variable (targetKernel : Equation588InheritedLabelKernelExact target)

include terminalLabels

/-- The existing complete candidate root carrier reduces its original
label law to the terminal piece alone, using the same raw line decoder. -/
theorem equation588Candidate_rootLabel_of_terminalDataIso
    (line : (equation588CandidateRawIncidence source).Line)
    (root : (equation588CandidateLayerData source).IsRootLine line) :
    equation588CandidateLineLabeling target targetKernel
      (equation588CandidateRawLineEquivOfPieceIso source target pieceIso compatible line) =
        equation588CandidateLineLabeling source sourceKernel line := by
  obtain ⟨terminalRoot, rootName⟩ :=
    (equation588TerminalRootLineEquivCandidateRootLines source).surjective
      ⟨line, ((equation588CandidateLayerData source).mem_rootLines line).mpr root⟩
  have lineName : equation588PieceLineToCandidateRaw source
      (equation587TerminalPositiveLayer ell) terminalRoot.1 = line :=
    congrArg Subtype.val rootName
  rw [← lineName, equation588CandidateRawLineEquivOfPieceIso_pieceLine]
  simp only [equation588PieceLineToCandidateRaw, equation588CandidateLineLabeling_mk]
  exact terminalLabels terminalRoot.1 terminalRoot.2

/-- Full existing molecule-data naturality plus ONLY the terminal-piece
root-label law gives the exact original labeled candidate isomorphism. -/
def equation588CandidateLabeledIsoOfTerminalDataIso :
    LabeledMoleculeIso (equation588CandidateLabeledMolecule source sourceKernel)
      (equation588CandidateLabeledMolecule target targetKernel) where
  dataIso := equation588CandidateMoleculeDataIsoOfPieceIso source target pieceIso compatible
  rootLabel_map := equation588Candidate_rootLabel_of_terminalDataIso
    source target pieceIso compatible terminalLabels sourceKernel targetKernel

end
end Boltzmann.HardSphere
