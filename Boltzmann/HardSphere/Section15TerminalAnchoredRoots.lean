module

public import Boltzmann.HardSphere.Section15TerminalAnchoredCandidate
public import Boltzmann.HardSphere.Equation588CandidateCrossingRootEquiv

/-!
# Exact original roots of the actual terminal-anchored splice

Source: the prescribed root set in (5.88), (5.100), and Definition 3.20(4).
The actual structural terminal-root equivalence maps each original terminal
root to a genuine candidate root. Its label is the SAME original physical
label. Surjectivity proves that the candidate root set is exactly H,
not merely equicardinal with H or contained in a global enumeration.

This discharges the exact root-label obligation of the constructed labeled
splice. The complete multi-layer truncation predicate and its physical
integral majorant are not claimed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralSequence
open Boltzmann.Molecule
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (sequence : Section15StructuralSequence parameters ell H)

theorem terminalAnchoredCandidate_root_label
    (root : RootLine (sequence.pieces (equation587TerminalPositiveLayer ell)).1.data.layers) :
    sequence.terminalAnchoredCandidate.labels
      (Section15StructuralEngine.equation588TerminalRootLineEquivCandidateRootLines sequence root).1 =
        (sequence.pieces (equation587TerminalPositiveLayer ell)).1.labels root.1 :=
  sequence.terminalAnchoredCandidate_label_terminal root.1

theorem terminalAnchoredCandidate_rootLabelSet :
    sequence.terminalAnchoredCandidate.labels.rootLabelSet sequence.terminalAnchoredCandidate.data.layers = H := by
  have terminal : (sequence.pieces (equation587TerminalPositiveLayer ell)).1.labels.rootLabelSet
      (sequence.pieces (equation587TerminalPositiveLayer ell)).1.data.layers = H :=
    (sequence.piece_rootLabelSet (equation587TerminalPositiveLayer ell)).trans sequence.terminalRoot_eq
  ext label
  have terminalMembership : label ∈ H ↔ label ∈
      (sequence.pieces (equation587TerminalPositiveLayer ell)).1.labels.rootLabelSet
        (sequence.pieces (equation587TerminalPositiveLayer ell)).1.data.layers := by
    rw [terminal]
  rw [LineLabeling.mem_rootLabelSet, terminalMembership, LineLabeling.mem_rootLabelSet]
  constructor
  · rintro ⟨line, root, named⟩
    let target : {line : (Section15StructuralEngine.equation588CandidateRawIncidence sequence).Line //
        line ∈ (Section15StructuralEngine.equation588CandidateLayerData sequence).rootLines} :=
      ⟨line, (LayerData.mem_rootLines _ _).mpr root⟩
    obtain ⟨source, equal⟩ :=
      (Section15StructuralEngine.equation588TerminalRootLineEquivCandidateRootLines sequence).surjective target
    refine ⟨source.1, source.2, ?_⟩
    have labelEq := sequence.terminalAnchoredCandidate_root_label source
    have lineEq := congrArg Subtype.val equal
    rw [lineEq] at labelEq
    exact labelEq.symm.trans named
  · rintro ⟨line, root, named⟩
    let target := Section15StructuralEngine.equation588TerminalRootLineEquivCandidateRootLines
      sequence ⟨line, root⟩
    refine ⟨target.1, (LayerData.mem_rootLines _ _).mp target.2, ?_⟩
    exact (sequence.terminalAnchoredCandidate_root_label ⟨line, root⟩).trans named

end
end Boltzmann.HardSphere.Section15StructuralSequence
