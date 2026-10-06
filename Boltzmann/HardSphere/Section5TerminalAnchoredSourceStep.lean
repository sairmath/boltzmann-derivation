module

public import Boltzmann.HardSphere.Section5TerminalAnchoredRegularSequence
public import Boltzmann.HardSphere.Section5MarkedCoordinateRelabeling

/-!
# Actual intermediate marked source step under terminal anchoring

The source is any original regular representative sequence, without an
inherited-label or required-label kernel. The actual anchored sequence's
selected previous lines are proved identical to the original selected
lines. Its literal previous and current root coordinates are transported
through those lines, and its full mixed source step agrees pointwise with
the original step under the resulting joint-prior and root-coordinate maps.
This does not yet reindex the complete source-class sum.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5TerminalAnchoredSourceStep
open Classical Boltzmann.Molecule MeasureTheory
open Section5TerminalAnchoredRegularSequence
open scoped NNReal
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
  (piece : PositiveCumulantLayerIndex ell.1)

private theorem previousLines :
    ((anchoredSequence sequence).pieces piece).1.labels.linesLabeledBy
        ((anchoredSequence sequence).roots (equation587PreviousRootIndex piece)) =
      (sequence.pieces piece).1.labels.linesLabeledBy
        (sequence.roots (equation587PreviousRootIndex piece)) := by
  change ((Section15StructuralSequence.ofRegular sequence).terminalAnchoredPiece piece).labels.linesLabeledBy
    ((Section15StructuralSequence.ofRegular sequence).terminalAnchoredRoots (equation587PreviousRootIndex piece)) = _
  rw [(Section15StructuralSequence.ofRegular sequence).terminalAnchoredRoots_previous]
  exact (Section15StructuralSequence.ofRegular sequence).terminalAnchoredPreviousLines piece

/-- The ORIGINAL previous-H configuration read from the actual newly named
incoming boundary, along its same selected physical particle lines. -/
def previousCoordinates {d : ℕ} :
    LabelConfiguration d ((anchoredSequence sequence).roots (equation587PreviousRootIndex piece)) →
      LabelConfiguration d (sequence.roots (equation587PreviousRootIndex piece)) :=
  Section5MarkedCoordinateRelabeling.previousConfiguration
    (sequence.pieces piece).1 ((anchoredSequence sequence).pieces piece).1.labels
    (sequence.roots (equation587PreviousRootIndex piece))
    ((anchoredSequence sequence).roots (equation587PreviousRootIndex piece))
    (sequence.previousRoot_subset_labelSet piece)
    ((anchoredSequence sequence).previousRoot_subset_labelSet piece) (previousLines sequence piece)

/-- Actual previous-boundary product volume is preserved; no label-kernel
or independently supplied measure assertion is used. -/
theorem previousCoordinates_preserving (d : ℕ) :
    MeasurePreserving (previousCoordinates sequence piece (d := d)) volume volume :=
  Section5MarkedCoordinateRelabeling.previousConfiguration_preserving
    (sequence.pieces piece).1 ((anchoredSequence sequence).pieces piece).1.labels
    (sequence.roots (equation587PreviousRootIndex piece))
    ((anchoredSequence sequence).roots (equation587PreviousRootIndex piece))
    (sequence.previousRoot_subset_labelSet piece)
    ((anchoredSequence sequence).previousRoot_subset_labelSet piece) (previousLines sequence piece) d

/-- The original outgoing root configuration along the SAME root lines.
The anchored regular sequence already retains the original terminal H. -/
def rootCoordinates {d : ℕ} :
    LabelConfiguration d ((anchoredSequence sequence).roots (equation587CurrentRootIndex piece)) →
      LabelConfiguration d (sequence.roots (equation587CurrentRootIndex piece)) :=
  Section5MarkedCoordinateRelabeling.rootConfiguration
    (sequence.pieces piece).1 ((anchoredSequence sequence).pieces piece).1.labels
    (sequence.roots (equation587CurrentRootIndex piece))
    ((anchoredSequence sequence).roots (equation587CurrentRootIndex piece))
    (sequence.piece_rootLabelSet_eq piece) ((anchoredSequence sequence).piece_rootLabelSet_eq piece)

/-- The anchored source's own full marked input, original nonroot integral
and epsilon factor give the SAME mixed source step under the constructed
intermediate-coordinate maps. The supplied original deletion is literal
on both sides, and every output, fA and complete prior function is covered.
No kernel is required of the original regular source sequence. -/
theorem sourceStep_terminalAnchored
    (deleted : AllODeletedCMolecule (sequence.pieces piece).1.data)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ)
    (prior : LabelConfiguration d (sequence.roots (equation587PreviousRootIndex piece)) → ℝ)
    (root : LabelConfiguration d ((anchoredSequence sequence).roots (equation587CurrentRootIndex piece))) :
    Section5GeometricMixedSourceWeight.sourceStep ((anchoredSequence sequence).pieces piece).1 deleted
        ((anchoredSequence sequence).roots (equation587PreviousRootIndex piece))
        ((anchoredSequence sequence).roots (equation587CurrentRootIndex piece))
        ((anchoredSequence sequence).previousRoot_subset_labelSet piece)
        ((anchoredSequence sequence).piece_rootLabelSet_eq piece) hd positive tau fA
        (prior ∘ previousCoordinates sequence piece) root =
      Section5GeometricMixedSourceWeight.sourceStep (sequence.pieces piece).1 deleted
        (sequence.roots (equation587PreviousRootIndex piece))
        (sequence.roots (equation587CurrentRootIndex piece))
        (sequence.previousRoot_subset_labelSet piece) (sequence.piece_rootLabelSet_eq piece)
        hd positive tau fA prior (rootCoordinates sequence piece root) :=
  Section5MarkedCoordinateRelabeling.sourceStep_relabel
    (sequence.pieces piece).1 ((anchoredSequence sequence).pieces piece).1.labels
    (sequence.roots (equation587PreviousRootIndex piece))
    ((anchoredSequence sequence).roots (equation587PreviousRootIndex piece))
    (sequence.previousRoot_subset_labelSet piece)
    ((anchoredSequence sequence).previousRoot_subset_labelSet piece) (previousLines sequence piece)
    deleted (sequence.roots (equation587CurrentRootIndex piece))
    ((anchoredSequence sequence).roots (equation587CurrentRootIndex piece))
    (sequence.piece_rootLabelSet_eq piece) ((anchoredSequence sequence).piece_rootLabelSet_eq piece)
    hd positive tau fA prior root

end
end Boltzmann.HardSphere.Section5TerminalAnchoredSourceStep
