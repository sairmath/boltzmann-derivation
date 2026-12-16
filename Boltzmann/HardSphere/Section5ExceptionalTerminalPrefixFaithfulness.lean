module

public import Boltzmann.HardSphere.Section5ExceptionalTerminalSourceRecovery
public import Boltzmann.HardSphere.Section15ExceptionalSequenceSource
public import Boltzmann.HardSphere.Equation587OriginalSourceFaithfulness

/-!
# Faithfulness of the original regular prefix at a fixed error terminal

Append the SAME original error representative to the original dependent
regular `SourceChoice`, retaining EVERY actual previous-label subset.
Complete native-cut recovery gives the interface squares and recovers that
previous set. The error-terminal label law supplies the one new root-label
step; all remaining backward rigidity and initial-forest recovery use the
existing original-source theorem. No outer error class, permutation or
inverse-factorial coordinate is identified by this result.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5ExceptionalTerminalPrefixFaithfulness
open Classical Boltzmann.Molecule
open Equation587OriginalRecursiveChoices Equation587OriginalRecursiveRealization
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

private def previousLayer (two : 2 ≤ ell.1) : PositiveCumulantLayerIndex parameters.L :=
  ⟨ell.1 - 1, Finset.mem_Icc.mpr
    ⟨by omega, (Nat.sub_le _ _).trans (Finset.mem_Icc.mp ell.2).2⟩⟩

private def includePiece (piece : PositiveCumulantLayerIndex (ell.1 - 1)) :
    PositiveCumulantLayerIndex ell.1 :=
  ⟨piece.1, Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp piece.2).1, (Finset.mem_Icc.mp piece.2).2.trans (Nat.sub_le _ _)⟩⟩

private def lowerPiece (piece : PositiveCumulantLayerIndex ell.1) (before : piece.1 < ell.1) :
    PositiveCumulantLayerIndex (ell.1 - 1) :=
  ⟨piece.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp piece.2).1, by omega⟩⟩

private theorem includePiece_before (piece : PositiveCumulantLayerIndex (ell.1 - 1)) :
    (includePiece (ell := ell) piece).1 < ell.1 := by
  have bounds := Finset.mem_Icc.mp piece.2
  change piece.1 < ell.1
  omega

private def extendedRoots {two : 2 ≤ ell.1} {previous : Finset ℕ}
    (priorSequence : Equation587ExactRegularRepresentativeSequence parameters (previousLayer two) previous)
    (roots : Finset ℕ) (index : CumulantLayerIndex ell.1) : Finset ℕ :=
  if lower : index.1 ≤ ell.1 - 1 then
    priorSequence.roots ⟨index.1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, lower⟩⟩
  else roots

private theorem extendedRoots_current {two : 2 ≤ ell.1} {previous : Finset ℕ}
    (priorSequence : Equation587ExactRegularRepresentativeSequence parameters (previousLayer two) previous)
    (roots : Finset ℕ) (piece : PositiveCumulantLayerIndex ell.1) (before : piece.1 < ell.1) :
    extendedRoots priorSequence roots (equation587CurrentRootIndex piece) =
      priorSequence.roots (equation587CurrentRootIndex (lowerPiece piece before)) := by
  have lower : piece.1 ≤ ell.1 - 1 := by omega
  simp only [extendedRoots, equation587CurrentRootIndex_value, dite_eq_left lower]
  rfl

private theorem extendedRoots_previous {two : 2 ≤ ell.1} {previous : Finset ℕ}
    (priorSequence : Equation587ExactRegularRepresentativeSequence parameters (previousLayer two) previous)
    (roots : Finset ℕ) (piece : PositiveCumulantLayerIndex ell.1) (before : piece.1 < ell.1) :
    extendedRoots priorSequence roots (equation587PreviousRootIndex piece) =
      priorSequence.roots (equation587PreviousRootIndex (lowerPiece piece before)) := by
  have lower : piece.1 - 1 ≤ ell.1 - 1 := Nat.sub_le_sub_right (Finset.mem_Icc.mp piece.2).2 1
  simp only [extendedRoots, equation587PreviousRootIndex_value, dite_eq_left lower]
  rfl

private theorem extendedRoots_top {two : 2 ≤ ell.1} {previous : Finset ℕ}
    (priorSequence : Equation587ExactRegularRepresentativeSequence parameters (previousLayer two) previous)
    (roots : Finset ℕ) :
    extendedRoots priorSequence roots (section15StructuralTerminalIndex ell.1) = roots := by
  have outside : ¬ ell.1 ≤ ell.1 - 1 := by omega
  exact dite_eq_right outside

private theorem extendedRoots_beforeTop {two : 2 ≤ ell.1} {previous : Finset ℕ}
    (priorSequence : Equation587ExactRegularRepresentativeSequence parameters (previousLayer two) previous)
    (roots : Finset ℕ) :
    extendedRoots priorSequence roots
      (equation587PreviousRootIndex (equation587TerminalPositiveLayer ell)) = previous := by
  change (if lower : ell.1 - 1 ≤ ell.1 - 1 then _ else roots) = previous
  rw [dite_eq_left le_rfl]
  exact priorSequence.terminalRoot_eq

private def extendedLower {two : 2 ≤ ell.1} {previous : Finset ℕ}
    (priorSequence : Equation587ExactRegularRepresentativeSequence parameters (previousLayer two) previous)
    (roots : Finset ℕ) (piece : PositiveCumulantLayerIndex ell.1) (before : piece.1 < ell.1) :
    Definition57ExactFAtRoot
      (parameters.definition57ParametersAt (equation587AmbientPositiveLayer ell piece))
      piece.1 (extendedRoots priorSequence roots (equation587CurrentRootIndex piece)) :=
  ⟨(priorSequence.pieces (lowerPiece piece before)).1, by
    rw [extendedRoots_current priorSequence roots piece before]
    exact (priorSequence.pieces (lowerPiece piece before)).2⟩

private theorem extendedLower_descends {two : 2 ≤ ell.1} {previous : Finset ℕ}
    (priorSequence : Equation587ExactRegularRepresentativeSequence parameters (previousLayer two) previous)
    (roots : Finset ℕ) (piece : PositiveCumulantLayerIndex ell.1) (before : piece.1 < ell.1) :
    Definition514RootDescendsIntoLabels (extendedLower priorSequence roots piece before).1
      (extendedRoots priorSequence roots (equation587PreviousRootIndex piece)) := by
  rw [extendedRoots_previous priorSequence roots piece before]
  exact priorSequence.rootDescends (lowerPiece piece before)

variable (selectors : Sections parameters) (two : 2 ≤ ell.1)
  (terminal : LabeledMolecule)
  (member : Definition57ExactIsFErrorRepresentativeAtRoot
    (parameters.definition57ParametersAt ell) ell.1 H terminal)

/-- The actual original regular prefix followed by the fixed original
error representative. Every original previous-label subset is retained; no
regular qualification is imposed on the terminal. -/
def appendErrorTerminal {previous : Finset ℕ}
    (included : previous ⊆ terminal.labels.labelSet)
    (choice : SourceChoice selectors (ell.1 - 1) previous) :
    Section15StructuralSequence parameters ell H :=
  let priorSequence := sequence (ell := previousLayer two) selectors choice
  section15ExceptionalSequence ell H (extendedRoots priorSequence H)
    (extendedRoots_top priorSequence H) (extendedLower priorSequence H) (extendedLower_descends priorSequence H)
    terminal member.1.2.1 member.1.2.2.1
    (by rw [extendedRoots_beforeTop priorSequence H]; exact included)

private theorem append_piece {previous : Finset ℕ}
    (included : previous ⊆ terminal.labels.labelSet)
    (choice : SourceChoice selectors (ell.1 - 1) previous)
    (piece : PositiveCumulantLayerIndex (ell.1 - 1)) :
    ((appendErrorTerminal selectors two terminal member included choice).pieces
      (includePiece (ell := ell) piece)).1 =
        ((sequence (ell := previousLayer two) selectors choice).pieces piece).1 := by
  rw [appendErrorTerminal, section15ExceptionalSequence_piece_lower
    _ _ _ _ _ _ _ _ _ _ _ (includePiece_before piece)]
  rfl

private theorem append_top {previous : Finset ℕ}
    (included : previous ⊆ terminal.labels.labelSet)
    (choice : SourceChoice selectors (ell.1 - 1) previous) :
    ((appendErrorTerminal selectors two terminal member included choice).pieces
      (equation587TerminalPositiveLayer ell)).1 = terminal := by
  let priorSequence := sequence (ell := previousLayer two) selectors choice
  exact section15ExceptionalSequence_piece_terminal ell H (extendedRoots priorSequence H)
    (extendedRoots_top priorSequence H) (extendedLower priorSequence H) (extendedLower_descends priorSequence H)
    terminal member.1.2.1 member.1.2.2.1
    (by rw [extendedRoots_beforeTop priorSequence H]; exact included)

private theorem append_previous {previous : Finset ℕ}
    (included : previous ⊆ terminal.labels.labelSet)
    (choice : SourceChoice selectors (ell.1 - 1) previous) :
    (appendErrorTerminal selectors two terminal member included choice).roots
      (equation587PreviousRootIndex (equation587TerminalPositiveLayer ell)) = previous :=
  extendedRoots_beforeTop (sequence (ell := previousLayer two) selectors choice) H

private def equalPieceIso {source target : LabeledMolecule} (same : source = target) :
    MoleculeDataIso source.data target.data := by
  subst target
  exact MoleculeDataIso.refl source.data

private theorem equalPieceIso_labels {source target : LabeledMolecule} (same : source = target)
    (line : source.data.incidence.Line) :
    target.labels ((equalPieceIso same).incidenceIso.lineEquiv line) = source.labels line := by
  subst target
  rfl

private def pieceReader {previous : Finset ℕ}
    (included : previous ⊆ terminal.labels.labelSet)
    (choice : SourceChoice selectors (ell.1 - 1) previous)
    (piece : PositiveCumulantLayerIndex (ell.1 - 1)) :
    MoleculeDataIso ((sequence (ell := previousLayer two) selectors choice).pieces piece).1.data
      ((appendErrorTerminal selectors two terminal member included choice).pieces
        (includePiece (ell := ell) piece)).1.data :=
  equalPieceIso (append_piece selectors two terminal member included choice piece).symm

private theorem pieceReader_labels {previous : Finset ℕ}
    (included : previous ⊆ terminal.labels.labelSet)
    (choice : SourceChoice selectors (ell.1 - 1) previous)
    (piece : PositiveCumulantLayerIndex (ell.1 - 1))
    (line : ((sequence (ell := previousLayer two) selectors choice).pieces piece).1.data.incidence.Line) :
    ((appendErrorTerminal selectors two terminal member included choice).pieces
      (includePiece (ell := ell) piece)).1.labels
        ((pieceReader selectors two terminal member included choice piece).incidenceIso.lineEquiv line) =
      ((sequence (ell := previousLayer two) selectors choice).pieces piece).1.labels line :=
  equalPieceIso_labels _ line

private theorem pieceReader_interface {previous : Finset ℕ}
    (included : previous ⊆ terminal.labels.labelSet)
    (choice : SourceChoice selectors (ell.1 - 1) previous)
    (current next : PositiveCumulantLayerIndex (ell.1 - 1)) (adjacent : current.1 + 1 = next.1)
    (root : RootLine ((sequence (ell := previousLayer two) selectors choice).pieces current).1.data.layers) :
    (pieceReader selectors two terminal member included choice next).incidenceIso.lineEquiv
      (((sequence (ell := previousLayer two) selectors choice).interfaceLineEquiv current next adjacent root).1) =
    ((appendErrorTerminal selectors two terminal member included choice).interfaceLineEquiv
      (includePiece current) (includePiece next) adjacent
        ((pieceReader selectors two terminal member included choice current).rootLineEquiv root)).1 := by
  apply ((appendErrorTerminal selectors two terminal member included choice).pieces
    (includePiece next)).1.labels.injective
  rw [pieceReader_labels, Equation587ExactRegularRepresentativeSequence.interfaceLineEquiv_label,
    Section15StructuralSequence.interfaceLineEquiv_label]
  exact (pieceReader_labels selectors two terminal member included choice current root.1).symm

private theorem prefix_eq_of_recovered {previous : Finset ℕ}
    (firstIncluded secondIncluded : previous ⊆ terminal.labels.labelSet)
    (first second : SourceChoice selectors (ell.1 - 1) previous)
    (pieceIso : ∀ piece : PositiveCumulantLayerIndex ell.1,
      MoleculeDataIso
        ((appendErrorTerminal selectors two terminal member firstIncluded first).pieces piece).1.data
        ((appendErrorTerminal selectors two terminal member secondIncluded second).pieces piece).1.data)
    (interfaces : ∀ (current next : PositiveCumulantLayerIndex ell.1)
        (adjacent : current.1 + 1 = next.1)
        (root : RootLine
          ((appendErrorTerminal selectors two terminal member firstIncluded first).pieces current).1.data.layers),
      (pieceIso next).incidenceIso.lineEquiv
        (((appendErrorTerminal selectors two terminal member firstIncluded first).interfaceLineEquiv
          current next adjacent root).1) =
        ((appendErrorTerminal selectors two terminal member secondIncluded second).interfaceLineEquiv
          current next adjacent ((pieceIso current).rootLineEquiv root)).1)
    (terminalLabels : ∀ line :
        ((appendErrorTerminal selectors two terminal member firstIncluded first).pieces
          (equation587TerminalPositiveLayer ell)).1.data.incidence.Line,
      ((appendErrorTerminal selectors two terminal member secondIncluded second).pieces
        (equation587TerminalPositiveLayer ell)).1.labels
          ((pieceIso (equation587TerminalPositiveLayer ell)).incidenceIso.lineEquiv line) =
      ((appendErrorTerminal selectors two terminal member firstIncluded first).pieces
        (equation587TerminalPositiveLayer ell)).1.labels line) :
    first = second := by
  let source := appendErrorTerminal selectors two terminal member firstIncluded first
  let target := appendErrorTerminal selectors two terminal member secondIncluded second
  let sourcePrefix := sequence (ell := previousLayer two) selectors first
  let targetPrefix := sequence (ell := previousLayer two) selectors second
  let sourceRead := pieceReader selectors two terminal member firstIncluded first
  let targetRead := pieceReader selectors two terminal member secondIncluded second
  let prefixIso := fun piece => (sourceRead piece).trans
    ((pieceIso (includePiece piece)).trans (targetRead piece).symm)
  have cancellation (piece : PositiveCumulantLayerIndex (ell.1 - 1))
      (line : (sourcePrefix.pieces piece).1.data.incidence.Line) :
      (targetRead piece).incidenceIso.lineEquiv ((prefixIso piece).incidenceIso.lineEquiv line) =
        (pieceIso (includePiece piece)).incidenceIso.lineEquiv
          ((sourceRead piece).incidenceIso.lineEquiv line) := by
    exact (targetRead piece).incidenceIso.lineEquiv.apply_symm_apply _
  have cancellationRoot (piece : PositiveCumulantLayerIndex (ell.1 - 1))
      (root : RootLine (sourcePrefix.pieces piece).1.data.layers) :
      (targetRead piece).rootLineEquiv ((prefixIso piece).rootLineEquiv root) =
        (pieceIso (includePiece piece)).rootLineEquiv ((sourceRead piece).rootLineEquiv root) :=
    Subtype.ext (cancellation piece root.1)
  have compatible : Equation588PiecewiseInterfaceCompatible sourcePrefix targetPrefix prefixIso := by
    intro current next adjacent root
    apply (targetRead next).incidenceIso.lineEquiv.injective
    rw [cancellation next]
    rw [pieceReader_interface selectors two terminal member firstIncluded first]
    rw [interfaces]
    rw [pieceReader_interface selectors two terminal member secondIncluded second]
    rw [cancellationRoot]
  have terminalRootLabel (line :
      (sourcePrefix.pieces (equation587TerminalPositiveLayer (previousLayer two))).1.data.incidence.Line)
      (root : (sourcePrefix.pieces (equation587TerminalPositiveLayer (previousLayer two))).1.data.layers.IsRootLine line) :
      (targetPrefix.pieces (equation587TerminalPositiveLayer (previousLayer two))).1.labels
        ((prefixIso (equation587TerminalPositiveLayer (previousLayer two))).incidenceIso.lineEquiv line) =
      (sourcePrefix.pieces (equation587TerminalPositiveLayer (previousLayer two))).1.labels line := by
    let current := includePiece (ell := ell) (equation587TerminalPositiveLayer (previousLayer two))
    let top := equation587TerminalPositiveLayer ell
    have adjacent : current.1 + 1 = top.1 := by dsimp [current, top, includePiece, previousLayer]; omega
    let sourceRoot := (sourceRead (equation587TerminalPositiveLayer (previousLayer two))).rootLineEquiv
      ⟨line, root⟩
    have square := congrArg (target.pieces top).1.labels (interfaces current top adjacent sourceRoot)
    rw [target.interfaceLineEquiv_label] at square
    have label := square.symm.trans ((terminalLabels
      (source.interfaceLineEquiv current top adjacent sourceRoot).1).trans
        (source.interfaceLineEquiv_label current top adjacent sourceRoot))
    change (target.pieces current).1.labels
        ((pieceIso current).incidenceIso.lineEquiv
          ((sourceRead (equation587TerminalPositiveLayer (previousLayer two))).incidenceIso.lineEquiv line)) =
      (source.pieces current).1.labels
        ((sourceRead (equation587TerminalPositiveLayer (previousLayer two))).incidenceIso.lineEquiv line) at label
    rw [← cancellation (equation587TerminalPositiveLayer (previousLayer two)) line] at label
    rw [pieceReader_labels, pieceReader_labels] at label
    exact label
  exact Equation587OriginalSourceFaithfulness.sourceChoice_eq_of_coherent
    (ell := previousLayer two) selectors first second
    ⟨prefixIso, compatible, terminalRootLabel⟩

/-- For a fixed original exceptional terminal, a genuine rooted whole
isomorphism determines the ENTIRE original previous-label subset and
regular-prefix choice, including the actual initial forest. This is the
inner prefix injectivity statement; the outer original class/permutation
and inverse-factorial coordinates are not reindexed here. -/
theorem fixedErrorTerminal_prefixChoice_eq
    (first second : Σ previous : {previous : Finset ℕ //
        previous ⊆ terminal.labels.labelSet},
      SourceChoice selectors (ell.1 - 1) previous.1)
    (firstFull : ∀ piece,
      ((appendErrorTerminal selectors two terminal member first.1.2 first.2).pieces piece).1.data.IsFull)
    (secondFull : ∀ piece,
      ((appendErrorTerminal selectors two terminal member second.1.2 second.2).pieces piece).1.data.IsFull)
    (globalIso : LabeledMoleculeIso
      (appendErrorTerminal selectors two terminal member first.1.2 first.2).terminalAnchoredCandidate
      (appendErrorTerminal selectors two terminal member second.1.2 second.2).terminalAnchoredCandidate) :
    first = second := by
  rcases first with ⟨⟨firstPrevious, firstIncluded⟩, first⟩
  rcases second with ⟨⟨secondPrevious, secondIncluded⟩, second⟩
  obtain ⟨pieceIso, _owners, interfaces, _marks, terminalLabels, previousEq⟩ :=
    Section5ExceptionalTerminalSourceRecovery.fixedErrorTerminal_recoveredPieces_and_previousRoots
      (appendErrorTerminal selectors two terminal member firstIncluded first)
      (appendErrorTerminal selectors two terminal member secondIncluded second)
      firstFull secondFull two
      (by rw [append_top]; exact member)
      ((append_top selectors two terminal member firstIncluded first).trans
        (append_top selectors two terminal member secondIncluded second).symm) globalIso
  rw [append_previous, append_previous] at previousEq
  subst secondPrevious
  have same := prefix_eq_of_recovered selectors two terminal member firstIncluded secondIncluded
    first second pieceIso interfaces terminalLabels
  cases same
  rfl

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5ExceptionalTerminalPrefixFaithfulness

/-! The corrected initial leaf has the same actual regular piece sequence.
Expose only the existing sequence-level error append and its literal readers
for the corrected prefix PAPER/whole-source consumer. -/
namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5ExceptionalTerminalPrefixFaithfulness
open Classical Boltzmann.Molecule
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (two : 2 ≤ ell.1) (terminal : LabeledMolecule)
  (member : Definition57ExactIsFErrorRepresentativeAtRoot
    (parameters.definition57ParametersAt ell) ell.1 H terminal)
  {previous : Finset ℕ} (included : previous ⊆ terminal.labels.labelSet)
  (priorSequence : Equation587ExactRegularRepresentativeSequence parameters (previousLayer two) previous)

/-- Append the same original exceptional terminal to the actual regular
piece sequence. This is the old append construction before its leaf choice. -/
def appendErrorTerminalOfSequence : Section15StructuralSequence parameters ell H :=
  section15ExceptionalSequence ell H (extendedRoots priorSequence H)
    (extendedRoots_top priorSequence H) (extendedLower priorSequence H) (extendedLower_descends priorSequence H)
    terminal member.1.2.1 member.1.2.2.1
    (by rw [extendedRoots_beforeTop priorSequence H]; exact included)

/-- Every actual lower piece is unchanged by the error append. -/
theorem appendErrorTerminalOfSequence_lower
    (piece : PositiveCumulantLayerIndex (ell.1 - 1)) :
    ((appendErrorTerminalOfSequence two terminal member included priorSequence).pieces
      ⟨piece.1, Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp piece.2).1, (Finset.mem_Icc.mp piece.2).2.trans (Nat.sub_le _ _)⟩⟩).1 =
      (priorSequence.pieces piece).1 := by
  change ((appendErrorTerminalOfSequence two terminal member included priorSequence).pieces
    (includePiece (ell := ell) piece)).1 = _
  rw [appendErrorTerminalOfSequence, section15ExceptionalSequence_piece_lower
    _ _ _ _ _ _ _ _ _ _ _ (includePiece_before piece)]
  rfl

/-- The top remains the same exceptional molecule, with no regular casting. -/
theorem appendErrorTerminalOfSequence_top :
    ((appendErrorTerminalOfSequence two terminal member included priorSequence).pieces
      (equation587TerminalPositiveLayer ell)).1 = terminal :=
  section15ExceptionalSequence_piece_terminal ell H (extendedRoots priorSequence H)
    (extendedRoots_top priorSequence H) (extendedLower priorSequence H) (extendedLower_descends priorSequence H)
    terminal member.1.2.1 member.1.2.2.1
    (by rw [extendedRoots_beforeTop priorSequence H]; exact included)

/-- All lower root sets, including the complete zero-layer support, are the
original sets of the actual regular prefix. -/
theorem appendErrorTerminalOfSequence_roots
    (index : CumulantLayerIndex ell.1) (lower : index.1 ≤ ell.1 - 1) :
    (appendErrorTerminalOfSequence two terminal member included priorSequence).roots index =
      priorSequence.roots ⟨index.1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, lower⟩⟩ := by
  change extendedRoots priorSequence H index = _
  exact dite_eq_left lower

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5ExceptionalTerminalPrefixFaithfulness
