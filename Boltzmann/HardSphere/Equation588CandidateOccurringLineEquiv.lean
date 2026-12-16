module

public import Boltzmann.HardSphere.Equation588CandidateLifespanCoverage

/-!
# Exact source-piece line carriers in candidate physical layers

For each selected source piece, this module identifies its literal particle
lines with exactly the implemented candidate lines occurring in that piece's
physical layer.  The forward map crosses the tagged-line quotient and the
registered pushout-to-raw-line equivalence.  The reverse proof uses the
order-connected full occurrence carrier, never equality of finite counts.

A root sentinel on the greatest literal occurrence is proved to force the
terminal piece: otherwise the exact adjacent interface creates a strictly
later occurrence, contradicting maximality.  This module proves only the
occurring-line carrier bridge; it does not yet identify crossing lines,
components, clusters, root labels, or a Definition 3.20 representative.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
namespace Section15StructuralEngine

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
variable
  (sequence : Section15StructuralSequence parameters ell H)

/-- The candidate physical layer carrying one selected source piece. -/
def equation588CandidatePieceLayer
    (piece : PositiveCumulantLayerIndex ell.1) :
    AtomLayer (equation588CandidateLayerBounds (ell := ell)) :=
  ⟨piece.1, piece.2⟩

/-- Encode one literal source-piece line through the exact pushout and
registered implementation equivalence. -/
def equation588PieceLineToCandidateRaw
    (piece : PositiveCumulantLayerIndex ell.1)
    (line : (sequence.pieces piece).1.data.incidence.Line) :
    (equation588CandidateRawIncidence sequence).Line :=
  equation588PushoutLineEquivIdentity sequence
    (equation588PushoutLineMk sequence ⟨piece, line⟩)

/-- Fixed-piece source lines remain distinct after exact candidate
encoding. -/
theorem equation588PieceLineToCandidateRaw_injective
    (piece : PositiveCumulantLayerIndex ell.1) :
    Function.Injective (equation588PieceLineToCandidateRaw sequence piece) := by
  intro first second equal
  apply equation588PushoutLineMk_injective_at_piece
    (sequence := sequence) piece
  apply (equation588PushoutLineEquivIdentity sequence).injective
  exact equal

/-- Every encoded source-piece line occurs in that piece's exact candidate
physical layer. -/
theorem equation588PieceLineToCandidateRaw_lineOccursAt
    (piece : PositiveCumulantLayerIndex ell.1)
    (line : (sequence.pieces piece).1.data.incidence.Line) :
    (equation588CandidateLayerData sequence).LineOccursAt
      (equation588PieceLineToCandidateRaw sequence piece line)
      (equation588CandidatePieceLayer (ell := ell) piece) := by
  let rawLine := equation588PieceLineToCandidateRaw sequence piece line
  let owner := (equation588PushoutLineEquivIdentity sequence).symm rawLine
  have sourceOwner :
      equation588PushoutLineMk sequence ⟨piece, line⟩ = owner := by
    change equation588PushoutLineMk sequence ⟨piece, line⟩ =
      (equation588PushoutLineEquivIdentity sequence).symm
        (equation588PushoutLineEquivIdentity sequence
          (equation588PushoutLineMk sequence ⟨piece, line⟩))
    exact ((equation588PushoutLineEquivIdentity sequence).symm_apply_apply
      (equation588PushoutLineMk sequence ⟨piece, line⟩)).symm
  let occurrence : Equation588PushoutLineOccurrence sequence owner :=
    ⟨⟨piece, line⟩, sourceOwner⟩
  let index : Equation588PushoutLineOccurrenceIndex sequence owner :=
    equation588PushoutLineOccurrenceEquivIndex sequence owner occurrence
  have firstOrder : equation588FirstOccurrenceIndex sequence owner ≤ index :=
    equation588FirstOccurrenceIndex_le sequence owner index
  have lastOrder : index ≤ equation588LastOccurrenceIndex sequence owner :=
    equation588LastOccurrenceIndex_ge sequence owner index
  change (equation588CandidateLayerData sequence).LineOccursAt rawLine
    (equation588CandidatePieceLayer (ell := ell) piece)
  constructor
  · change (equation588FirstOccurrenceIndex sequence owner).1.1 ≤ piece.1
    change (equation588FirstOccurrenceIndex sequence owner).1.1 ≤
      index.1.1 at firstOrder
    rw [equation588PushoutLineOccurrenceEquivIndex_piece] at firstOrder
    exact firstOrder
  · change (equation588CandidateFinishLayer sequence rawLine).Contains
      (equation588CandidatePieceLayer (ell := ell) piece)
    let lastOccurrence := equation588CandidateLastOccurrence sequence rawLine
    unfold equation588CandidateFinishLayer
    change (match
        (sequence.pieces lastOccurrence.1.1).1.data.layers.finishLayer
          lastOccurrence.1.2 with
      | .physical _ =>
          FinishLayer.physical
            ⟨lastOccurrence.1.1.1, lastOccurrence.1.1.2⟩
      | .rootSentinel => FinishLayer.rootSentinel).Contains
        (equation588CandidatePieceLayer (ell := ell) piece)
    generalize finishEq :
        (sequence.pieces lastOccurrence.1.1).1.data.layers.finishLayer
          lastOccurrence.1.2 = finish
    cases finish with
    | physical sourceFinish =>
        simp only [FinishLayer.Contains]
        have lastValue : piece.1 ≤
            (equation588LastOccurrenceIndex sequence owner).1.1 := by
          change index.1.1 ≤
            (equation588LastOccurrenceIndex sequence owner).1.1 at lastOrder
          rw [equation588PushoutLineOccurrenceEquivIndex_piece] at lastOrder
          change piece.1 ≤
            (equation588LastOccurrenceIndex sequence owner).1.1 at lastOrder
          exact lastOrder
        have lastPiece : lastOccurrence.1.1 =
            (equation588LastOccurrenceIndex sequence owner).1 := by
          change
            ((equation588PushoutLineOccurrenceEquivIndex sequence owner).symm
              (equation588LastOccurrenceIndex sequence owner)).1.1 =
                (equation588LastOccurrenceIndex sequence owner).1
          exact equation588PushoutLineOccurrenceEquivIndex_symm_piece
            sequence owner _
        change piece.1 ≤ lastOccurrence.1.1.1
        rw [lastPiece]
        exact lastValue
    | rootSentinel =>
        simp only [FinishLayer.Contains]

/-- A greatest literal occurrence carrying a root sentinel must lie in the
terminal source piece. -/
theorem equation588LastOccurrence_piece_eq_terminal_of_rootSentinel
    (owner : Equation588PushoutLine sequence)
    (hroot :
      let lastOccurrence :=
        (equation588PushoutLineOccurrenceEquivIndex sequence owner).symm
          (equation588LastOccurrenceIndex sequence owner)
      (sequence.pieces lastOccurrence.1.1).1.data.layers.finishLayer
        lastOccurrence.1.2 = .rootSentinel) :
    let lastOccurrence :=
      (equation588PushoutLineOccurrenceEquivIndex sequence owner).symm
        (equation588LastOccurrenceIndex sequence owner)
    lastOccurrence.1.1 = equation587TerminalPositiveLayer ell := by
  dsimp only
  let lastOccurrence :=
    (equation588PushoutLineOccurrenceEquivIndex sequence owner).symm
      (equation588LastOccurrenceIndex sequence owner)
  apply Subtype.ext
  by_contra notTerminal
  change lastOccurrence.1.1.1 ≠ ell.1 at notTerminal
  have lastUpper : lastOccurrence.1.1.1 ≤ ell.1 :=
    (Finset.mem_Icc.mp lastOccurrence.1.1.2).2
  have lastLt : lastOccurrence.1.1.1 < ell.1 := by
    omega
  let next : PositiveCumulantLayerIndex ell.1 :=
    ⟨lastOccurrence.1.1.1 + 1, Finset.mem_Icc.mpr ⟨by
      have lastLower := (Finset.mem_Icc.mp lastOccurrence.1.1.2).1
      omega
    , by omega⟩⟩
  have nextValue : lastOccurrence.1.1.1 + 1 = next.1 := rfl
  let rootLine :
      RootLine (sequence.pieces lastOccurrence.1.1).1.data.layers :=
    ⟨lastOccurrence.1.2, hroot⟩
  let nextLine :=
    (sequence.interfaceLineEquiv lastOccurrence.1.1 next nextValue rootLine).1
  have nextOwner :
      equation588PushoutLineMk sequence ⟨next, nextLine⟩ = owner := by
    exact (equation588PushoutLineMk_interface_eq sequence
      lastOccurrence.1.1 next nextValue rootLine).symm.trans
        lastOccurrence.2
  let nextOccurrence : Equation588PushoutLineOccurrence sequence owner :=
    ⟨⟨next, nextLine⟩, nextOwner⟩
  let nextIndex : Equation588PushoutLineOccurrenceIndex sequence owner :=
    equation588PushoutLineOccurrenceEquivIndex sequence owner nextOccurrence
  have nextLeLast :
      nextIndex ≤ equation588LastOccurrenceIndex sequence owner :=
    equation588LastOccurrenceIndex_ge sequence owner nextIndex
  change nextIndex.1.1 ≤
    (equation588LastOccurrenceIndex sequence owner).1.1 at nextLeLast
  rw [equation588PushoutLineOccurrenceEquivIndex_piece] at nextLeLast
  have lastPiece : lastOccurrence.1.1 =
      (equation588LastOccurrenceIndex sequence owner).1 := by
    exact equation588PushoutLineOccurrenceEquivIndex_symm_piece
      sequence owner _
  rw [← lastPiece] at nextLeLast
  change lastOccurrence.1.1.1 + 1 ≤ lastOccurrence.1.1.1 at nextLeLast
  omega

/-- Every candidate line occurring at a fixed piece layer has a unique
literal source-line representative in that piece. -/
theorem equation588CandidateLineOccursAt_exists_pieceLine
    (piece : PositiveCumulantLayerIndex ell.1)
    (rawLine : (equation588CandidateRawIncidence sequence).Line)
    (occurs : (equation588CandidateLayerData sequence).LineOccursAt rawLine
      (equation588CandidatePieceLayer (ell := ell) piece)) :
    ∃ line : (sequence.pieces piece).1.data.incidence.Line,
      equation588PieceLineToCandidateRaw sequence piece line = rawLine := by
  let owner := (equation588PushoutLineEquivIdentity sequence).symm rawLine
  let firstOccurrence :=
    (equation588PushoutLineOccurrenceEquivIndex sequence owner).symm
      (equation588FirstOccurrenceIndex sequence owner)
  let lastOccurrence := equation588CandidateLastOccurrence sequence rawLine
  have firstLePiece : firstOccurrence.1.1.1 ≤ piece.1 := by
    have start := occurs.1
    change (equation588FirstOccurrenceIndex sequence owner).1.1 ≤ piece.1
      at start
    have firstPiece : firstOccurrence.1.1 =
        (equation588FirstOccurrenceIndex sequence owner).1 := by
      exact equation588PushoutLineOccurrenceEquivIndex_symm_piece
        sequence owner _
    rw [firstPiece]
    exact start
  have pieceLeLast : piece.1 ≤ lastOccurrence.1.1.1 := by
    have finish := occurs.2
    change (equation588CandidateFinishLayer sequence rawLine).Contains
      (equation588CandidatePieceLayer (ell := ell) piece) at finish
    change (match
        (sequence.pieces lastOccurrence.1.1).1.data.layers.finishLayer
          lastOccurrence.1.2 with
      | .physical _ =>
          FinishLayer.physical
            ⟨lastOccurrence.1.1.1, lastOccurrence.1.1.2⟩
      | .rootSentinel => FinishLayer.rootSentinel).Contains
        (equation588CandidatePieceLayer (ell := ell) piece) at finish
    generalize finishEq :
        (sequence.pieces lastOccurrence.1.1).1.data.layers.finishLayer
          lastOccurrence.1.2 = sourceFinish at finish
    cases sourceFinish with
    | physical layer =>
        simpa only [FinishLayer.Contains, equation588CandidatePieceLayer] using finish
    | rootSentinel =>
        have lastTerminal :
            lastOccurrence.1.1 = equation587TerminalPositiveLayer ell := by
          apply equation588LastOccurrence_piece_eq_terminal_of_rootSentinel
            sequence owner
          exact finishEq
        rw [lastTerminal]
        exact (Finset.mem_Icc.mp piece.2).2
  have firstLeLast : firstOccurrence.1.1 ≤ lastOccurrence.1.1 := by
    have firstLast := equation588FirstOccurrenceIndex_le sequence owner
      (equation588LastOccurrenceIndex sequence owner)
    change (equation588FirstOccurrenceIndex sequence owner).1 ≤
      (equation588LastOccurrenceIndex sequence owner).1 at firstLast
    have firstPiece : firstOccurrence.1.1 =
        (equation588FirstOccurrenceIndex sequence owner).1 := by
      exact equation588PushoutLineOccurrenceEquivIndex_symm_piece
        sequence owner _
    have lastPiece : lastOccurrence.1.1 =
        (equation588LastOccurrenceIndex sequence owner).1 := by
      exact equation588PushoutLineOccurrenceEquivIndex_symm_piece
        sequence owner _
    rw [firstPiece, lastPiece]
    exact firstLast
  have connected :=
    equation588PushoutLineOccurrenceIndex_ordConnected sequence owner
  rw [Set.ordConnected_iff] at connected
  have firstMem :
      ∃ line : (sequence.pieces firstOccurrence.1.1).1.data.incidence.Line,
        equation588PushoutLineMk sequence
          ⟨firstOccurrence.1.1, line⟩ = owner :=
    ⟨firstOccurrence.1.2, firstOccurrence.2⟩
  have lastMem :
      ∃ line : (sequence.pieces lastOccurrence.1.1).1.data.incidence.Line,
        equation588PushoutLineMk sequence
          ⟨lastOccurrence.1.1, line⟩ = owner :=
    ⟨lastOccurrence.1.2, lastOccurrence.2⟩
  obtain ⟨line, lineOwner⟩ := connected
    firstOccurrence.1.1 firstMem lastOccurrence.1.1 lastMem firstLeLast
      ⟨firstLePiece, pieceLeLast⟩
  refine ⟨line, ?_⟩
  unfold equation588PieceLineToCandidateRaw
  calc
    equation588PushoutLineEquivIdentity sequence
        (equation588PushoutLineMk sequence ⟨piece, line⟩) =
      equation588PushoutLineEquivIdentity sequence owner :=
        congrArg (equation588PushoutLineEquivIdentity sequence) lineOwner
    _ = rawLine :=
      (equation588PushoutLineEquivIdentity sequence).apply_symm_apply rawLine

/-- Pointwise characterization of the candidate occurring-line finset by
literal fixed-piece source lines. -/
theorem equation588_exists_pieceLine_iff_mem_candidateLinesOccurringAt
    (piece : PositiveCumulantLayerIndex ell.1)
    (rawLine : (equation588CandidateRawIncidence sequence).Line) :
    (∃ line : (sequence.pieces piece).1.data.incidence.Line,
        equation588PieceLineToCandidateRaw sequence piece line = rawLine) ↔
      rawLine ∈ (equation588CandidateLayerData sequence).linesOccurringAt
        (equation588CandidatePieceLayer (ell := ell) piece) := by
  constructor
  · rintro ⟨line, rfl⟩
    apply ((equation588CandidateLayerData sequence).mem_linesOccurringAt
      (equation588CandidatePieceLayer (ell := ell) piece) _).mpr
    exact equation588PieceLineToCandidateRaw_lineOccursAt sequence piece line
  · intro occurs
    apply equation588CandidateLineOccursAt_exists_pieceLine sequence piece rawLine
    exact ((equation588CandidateLayerData sequence).mem_linesOccurringAt
      (equation588CandidatePieceLayer (ell := ell) piece) rawLine).mp occurs

/-- Map a source-piece line into the exact candidate occurring-line
subtype at that piece layer. -/
def equation588PieceLineToCandidateOccurringLine
    (piece : PositiveCumulantLayerIndex ell.1) :
    (sequence.pieces piece).1.data.incidence.Line →
      {rawLine : (equation588CandidateRawIncidence sequence).Line //
        rawLine ∈ (equation588CandidateLayerData sequence).linesOccurringAt
          (equation588CandidatePieceLayer (ell := ell) piece)} :=
  fun line =>
    ⟨equation588PieceLineToCandidateRaw sequence piece line,
      ((equation588CandidateLayerData sequence).mem_linesOccurringAt
        (equation588CandidatePieceLayer (ell := ell) piece) _).mpr
          (equation588PieceLineToCandidateRaw_lineOccursAt sequence piece line)⟩

/-- The fixed-piece occurring-line subtype map is injective. -/
theorem equation588PieceLineToCandidateOccurringLine_injective
    (piece : PositiveCumulantLayerIndex ell.1) :
    Function.Injective (equation588PieceLineToCandidateOccurringLine sequence piece) := by
  intro first second equal
  apply equation588PieceLineToCandidateRaw_injective sequence piece
  exact congrArg Subtype.val equal

/-- The fixed-piece occurring-line subtype map is surjective. -/
theorem equation588PieceLineToCandidateOccurringLine_surjective
    (piece : PositiveCumulantLayerIndex ell.1) :
    Function.Surjective (equation588PieceLineToCandidateOccurringLine sequence piece) := by
  intro target
  obtain ⟨line, equal⟩ :=
    (equation588_exists_pieceLine_iff_mem_candidateLinesOccurringAt
      sequence piece target.1).mpr target.2
  refine ⟨line, ?_⟩
  apply Subtype.ext
  exact equal

/-- Explicit equivalence between one literal source-piece line carrier and
all candidate lines occurring in its exact physical layer. -/
def equation588PieceLineEquivCandidateLinesOccurringAt
    (piece : PositiveCumulantLayerIndex ell.1) :
    (sequence.pieces piece).1.data.incidence.Line ≃
      {rawLine : (equation588CandidateRawIncidence sequence).Line //
        rawLine ∈ (equation588CandidateLayerData sequence).linesOccurringAt
          (equation588CandidatePieceLayer (ell := ell) piece)} :=
  Equiv.ofBijective (equation588PieceLineToCandidateOccurringLine sequence piece)
    ⟨equation588PieceLineToCandidateOccurringLine_injective sequence piece,
      equation588PieceLineToCandidateOccurringLine_surjective sequence piece⟩

/-- Value naming law for the fixed-piece occurring-line equivalence. -/
@[simp] theorem equation588PieceLineEquivCandidateLinesOccurringAt_apply_val
    (piece : PositiveCumulantLayerIndex ell.1)
    (line : (sequence.pieces piece).1.data.incidence.Line) :
    (equation588PieceLineEquivCandidateLinesOccurringAt sequence piece line).1 =
      equation588PieceLineToCandidateRaw sequence piece line :=
  rfl

end

end Section15StructuralEngine

/-! The original regular API is retained with its literal public types.
Each wrapper reuses the structural proof above on the unchanged pieces. -/

open Boltzmann.Molecule

noncomputable abbrev equation588CandidatePieceLayer :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      PositiveCumulantLayerIndex (Subtype.val.{1} ell) →
        AtomLayer
          (@equation588CandidateLayerBounds parameters ell) :=
  @Section15StructuralEngine.equation588CandidatePieceLayer

theorem equation588LastOccurrence_piece_eq_terminal_of_rootSentinel :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence),
    (have lastOccurrence :=
        DFunLike.coe.{1, 1, 1}
          (Equiv.symm.{1, 1}
            (@equation588PushoutLineOccurrenceEquivIndex parameters ell H
              sequence owner))
          (@equation588LastOccurrenceIndex parameters ell H
            sequence owner);
      Eq.{1}
        (LayerData.finishLayer
          (MoleculeData.layers
            (LabeledMolecule.data
              (Subtype.val.{1}
                (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                  sequence
                  (Sigma.fst.{0, 0} (Subtype.val.{1} lastOccurrence))))))
          (Sigma.snd.{0, 0} (Subtype.val.{1} lastOccurrence)))
        FinishLayer.rootSentinel) →
      have lastOccurrence :=
        DFunLike.coe.{1, 1, 1}
          (Equiv.symm.{1, 1}
            (@equation588PushoutLineOccurrenceEquivIndex parameters ell H
              sequence owner))
          (@equation588LastOccurrenceIndex parameters ell H
            sequence owner);
      Eq.{1} (Sigma.fst.{0, 0} (Subtype.val.{1} lastOccurrence))
        (@equation587TerminalPositiveLayer parameters ell) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588LastOccurrence_piece_eq_terminal_of_rootSentinel parameters
      ell H (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588PieceLineEquivCandidateLinesOccurringAt :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)) →
            Equiv.{1, 1}
              (RawIncidence.Line
                (MoleculeData.incidence
                  (LabeledMolecule.data
                    (Subtype.val.{1}
                      (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                        sequence piece)))))
              (Subtype.{1}
                fun
                  (rawLine :
                    RawIncidence.Line
                      (@equation588CandidateRawIncidence parameters ell H
                        sequence)) =>
                Membership.mem.{0, 0}
                  (LayerData.linesOccurringAt
                    (@equation588CandidateLayerData parameters ell H
                      sequence)
                    (@equation588CandidatePieceLayer parameters ell piece))
                  rawLine) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588PieceLineEquivCandidateLinesOccurringAt parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588PieceLineToCandidateOccurringLine :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)) →
            RawIncidence.Line
                (MoleculeData.incidence
                  (LabeledMolecule.data
                    (Subtype.val.{1}
                      (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                        sequence
                        piece)))) →
              Subtype.{1}
                fun
                  (rawLine :
                    RawIncidence.Line
                      (@equation588CandidateRawIncidence parameters ell H
                        sequence)) =>
                Membership.mem.{0, 0}
                  (LayerData.linesOccurringAt
                    (@equation588CandidateLayerData parameters ell H
                      sequence)
                    (@equation588CandidatePieceLayer parameters ell piece))
                  rawLine :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588PieceLineToCandidateOccurringLine parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588PieceLineToCandidateOccurringLine_injective :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)),
    Function.Injective.{1, 1}
      (@equation588PieceLineToCandidateOccurringLine parameters ell H
        sequence piece) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588PieceLineToCandidateOccurringLine_injective parameters ell
      H (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588PieceLineToCandidateOccurringLine_surjective :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)),
    Function.Surjective.{1, 1}
      (@equation588PieceLineToCandidateOccurringLine parameters ell H
        sequence piece) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588PieceLineToCandidateOccurringLine_surjective parameters ell
      H (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable def equation588PieceLineToCandidateRaw
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (line : (sequence.pieces piece).1.data.incidence.Line) :
    (equation588CandidateRawIncidence sequence).Line :=
  equation588PushoutLineEquivIdentity sequence
    (equation588PushoutLineMk sequence ⟨piece, line⟩)


theorem equation588CandidateLineOccursAt_exists_pieceLine :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell))
    (rawLine :
      RawIncidence.Line
        (@equation588CandidateRawIncidence parameters ell H
          sequence)),
    LayerData.LineOccursAt
        (@equation588CandidateLayerData parameters ell H
          sequence)
        rawLine (@equation588CandidatePieceLayer parameters ell piece) →
      Exists.{1}
        fun
          (line :
            RawIncidence.Line
              (MoleculeData.incidence
                (LabeledMolecule.data
                  (Subtype.val.{1}
                    (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                      sequence
                      piece))))) =>
        Eq.{1}
          (@equation588PieceLineToCandidateRaw parameters ell H
            sequence piece line)
          rawLine :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateLineOccursAt_exists_pieceLine parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588PieceLineEquivCandidateLinesOccurringAt_apply_val :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell))
    (line :
      RawIncidence.Line
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))),
    Eq.{1}
      (Subtype.val.{1}
        (DFunLike.coe.{1, 1, 1}
          (@equation588PieceLineEquivCandidateLinesOccurringAt parameters
            ell H sequence piece)
          line))
      (@equation588PieceLineToCandidateRaw parameters ell H
        sequence piece line) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588PieceLineEquivCandidateLinesOccurringAt_apply_val
      parameters ell H (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588PieceLineToCandidateRaw_injective :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)),
    Function.Injective.{1, 1}
      (@equation588PieceLineToCandidateRaw parameters ell H
        sequence piece) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588PieceLineToCandidateRaw_injective parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588PieceLineToCandidateRaw_lineOccursAt :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell))
    (line :
      RawIncidence.Line
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))),
    LayerData.LineOccursAt
      (@equation588CandidateLayerData parameters ell H
        sequence)
      (@equation588PieceLineToCandidateRaw parameters ell H
        sequence piece line)
      (@equation588CandidatePieceLayer parameters ell piece) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588PieceLineToCandidateRaw_lineOccursAt parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588_exists_pieceLine_iff_mem_candidateLinesOccurringAt :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell))
    (rawLine :
      RawIncidence.Line
        (@equation588CandidateRawIncidence parameters ell H
          sequence)),
    (Exists.{1}
        fun
          (line :
            RawIncidence.Line
              (MoleculeData.incidence
                (LabeledMolecule.data
                  (Subtype.val.{1}
                    (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                      sequence
                      piece))))) =>
        Eq.{1}
          (@equation588PieceLineToCandidateRaw parameters ell H
            sequence piece line)
          rawLine) ↔
      Membership.mem.{0, 0}
        (LayerData.linesOccurringAt
          (@equation588CandidateLayerData parameters ell H
            sequence)
          (@equation588CandidatePieceLayer parameters ell piece))
        rawLine :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588_exists_pieceLine_iff_mem_candidateLinesOccurringAt
      parameters ell H (@Section15StructuralSequence.ofRegular parameters ell H sequence)

end Boltzmann.HardSphere
