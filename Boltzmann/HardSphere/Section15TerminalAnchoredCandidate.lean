module

public import Boltzmann.HardSphere.Section15TerminalAnchoredLabels
public import Boltzmann.HardSphere.Equation588CandidateMoleculeData

/-!
# Actual labeled splice with terminal-anchored particle names

Source: the unlabeled lower-class convention immediately before (5.88),
and the actual interface gluing in (5.88). The existing structural splice
supplies the SAME well-formed molecule data. Its real pushout lines receive
an injective labeling that preserves every terminal physical particle name.
No inherited-label-kernel premise, enumeration surrogate, or regularity
condition on the exceptional top piece is introduced.

This constructs the labeled candidate; membership in the full corrected
(3.20) truncation class and transport of its integrals are separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralSequence
open Boltzmann.Molecule Section15StructuralEngine
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (sequence : Section15StructuralSequence parameters ell H)

def terminalAnchoredCandidateLineLabeling :
    LineLabeling (Section15StructuralEngine.equation588CandidateRawIncidence sequence) ℕ where
  toEmbedding := (Section15StructuralEngine.equation588PushoutLineEquivIdentity sequence).symm.toEmbedding.trans
    sequence.terminalAnchoredLabelEmbedding

theorem terminalAnchoredCandidateLineLabeling_owner (owner : sequence.PushoutLine) :
    sequence.terminalAnchoredCandidateLineLabeling
      (Section15StructuralEngine.equation588PushoutLineEquivIdentity sequence owner) = sequence.terminalAnchoredLabel owner := by
  change sequence.terminalAnchoredLabel ((Section15StructuralEngine.equation588PushoutLineEquivIdentity sequence).symm
    (Section15StructuralEngine.equation588PushoutLineEquivIdentity sequence owner)) = _
  rw [Equiv.symm_apply_apply]

theorem terminalAnchoredCandidateLineLabeling_terminal
    (line : (sequence.pieces (equation587TerminalPositiveLayer ell)).1.data.incidence.Line) :
    sequence.terminalAnchoredCandidateLineLabeling
      (Section15StructuralEngine.equation588PushoutLineEquivIdentity sequence
        (sequence.pushoutLineMk ⟨equation587TerminalPositiveLayer ell, line⟩)) =
      (sequence.pieces (equation587TerminalPositiveLayer ell)).1.labels line := by
  rw [sequence.terminalAnchoredCandidateLineLabeling_owner]
  exact sequence.terminalAnchoredLabel_of_terminalAnchored ⟨line, rfl⟩

theorem terminalAnchoredCandidateLineLabeling_piece
    (k : PositiveCumulantLayerIndex ell.1)
    (line : (sequence.pieces k).1.data.incidence.Line) :
    sequence.terminalAnchoredCandidateLineLabeling
      (Section15StructuralEngine.equation588PushoutLineEquivIdentity sequence
        (sequence.pushoutLineMk ⟨k, line⟩)) =
      sequence.terminalAnchoredPieceLabels k line :=
  sequence.terminalAnchoredCandidateLineLabeling_owner _

def terminalAnchoredCandidate : LabeledMolecule where
  data := Section15StructuralEngine.equation588CandidateMoleculeData sequence
  wellFormed := Section15StructuralEngine.equation588CandidateMoleculeData_wellFormed sequence
  labels := sequence.terminalAnchoredCandidateLineLabeling

theorem terminalAnchoredCandidate_data :
    sequence.terminalAnchoredCandidate.data = Section15StructuralEngine.equation588CandidateMoleculeData sequence := rfl

theorem terminalAnchoredCandidate_label_terminal
    (line : (sequence.pieces (equation587TerminalPositiveLayer ell)).1.data.incidence.Line) :
    sequence.terminalAnchoredCandidate.labels
      (Section15StructuralEngine.equation588PushoutLineEquivIdentity sequence
        (sequence.pushoutLineMk ⟨equation587TerminalPositiveLayer ell, line⟩)) =
      (sequence.pieces (equation587TerminalPositiveLayer ell)).1.labels line :=
  sequence.terminalAnchoredCandidateLineLabeling_terminal line

end
end Boltzmann.HardSphere.Section15StructuralSequence
