module

public import Boltzmann.HardSphere.Section15TerminalAnchoredKernel

/-!
# The actual terminal-anchored regular source sequence

Apply the existing structural terminal anchoring to an arbitrary original
regular representative sequence. Regular qualification and original root
descent are transported using the SAME molecule data and selected lines.
The resulting genuine regular sequence has the proved inherited-label
kernel and the original terminal H, without assuming any kernel for the
original sequence. Intermediate auxiliary labels do change; their weight
and source-index transport are separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5TerminalAnchoredRegularSequence
open Classical Boltzmann.Molecule
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)

private abbrev structural := Section15StructuralSequence.ofRegular sequence

/-- A genuine original-regular source sequence after terminal anchoring.
All original incidence, end status, layers, initial links and truncation
parameters are retained; only intermediate names and root carriers change. -/
def anchoredSequence : Equation587ExactRegularRepresentativeSequence parameters ell H where
  roots := (structural sequence).terminalAnchoredRoots
  pieces piece := ⟨(structural sequence).terminalAnchoredPiece piece, by
    rw [(structural sequence).terminalAnchoredRoots_current]
    exact (structural sequence).terminalAnchoredPiece_regular piece (sequence.pieces piece).2⟩
  rootDescends piece := by
    rw [(structural sequence).terminalAnchoredRoots_previous]
    exact (structural sequence).terminalAnchoredPiece_rootDescends piece (sequence.rootDescends piece)
  terminalRoot_eq := (structural sequence).terminalAnchoredRoots_terminal

/-- Forgetting qualification gives exactly the already-constructed actual
structural anchored sequence, retaining its real interface maps. -/
theorem anchoredSequence_toStructural :
    Section15StructuralSequence.ofRegular (anchoredSequence sequence) =
      (structural sequence).terminalAnchoredSequence := rfl

/-- Every original molecule datum is literal, including fixed/free ends. -/
theorem anchoredSequence_piece_data (piece : PositiveCumulantLayerIndex ell.1) :
    ((anchoredSequence sequence).pieces piece).1.data = (sequence.pieces piece).1.data := rfl

/-- All terminal physical labels, and hence the original terminal H, stay
fixed. This does not claim literal preservation of intermediate root names. -/
theorem anchoredSequence_terminal_labels :
    ((anchoredSequence sequence).pieces (equation587TerminalPositiveLayer ell)).1.labels =
      (sequence.pieces (equation587TerminalPositiveLayer ell)).1.labels := by
  apply LineLabeling.ext
  exact (structural sequence).terminalAnchoredPieceLabels_terminal

/-- The exact inherited-label kernel is DERIVED for the constructed regular
sequence for every original input, without a required-kernel hypothesis. -/
theorem anchoredSequence_inheritedLabelKernel :
    Equation588InheritedLabelKernelExact (anchoredSequence sequence) := by
  change Section15StructuralEngine.Equation588InheritedLabelKernelExact
    (Section15StructuralSequence.ofRegular (anchoredSequence sequence))
  rw [anchoredSequence_toStructural]
  exact (structural sequence).terminalAnchoredSequence_inheritedLabelKernel

end
end Boltzmann.HardSphere.Section5TerminalAnchoredRegularSequence
