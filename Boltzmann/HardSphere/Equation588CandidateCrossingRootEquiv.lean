module

public import Boltzmann.HardSphere.Equation588CandidateLabeledMolecule
public import Boltzmann.HardSphere.Equation588CandidateOccurringLineEquiv

/-!
# Candidate crossing lines, terminal roots, and the prescribed root fiber

This module restricts the exact fixed-piece occurrence bridge to root lines
and candidate crossing lines.  A line continuing past a source piece is shown
root by recovering the literal interface occurrence at that cut.  The
pointwise crossing/root characterization is packaged as an explicit carrier
equivalence.

At the terminal piece, the generic crossing carrier is transported to the
candidate root-line carrier.  Under the explicit inherited-label kernel, the
registered candidate labeling preserves the terminal source labels and the
candidate root-label set is proved exactly equal to the prescribed finset
`H`.  No Definition 3.20 component, cluster, forest, or particle-cap clause
is proved here, and equation (5.88) is not claimed.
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

/-- Naming law for the piece of the candidate's greatest literal occurrence
of an explicitly encoded pushout owner. -/
@[simp] theorem equation588CandidateLastOccurrence_owner_piece
    (sequence :
      Section15StructuralSequence parameters ell H)
    (owner : Equation588PushoutLine sequence) :
    (equation588CandidateLastOccurrence sequence
      (equation588PushoutLineEquivIdentity sequence owner)).1.1 =
        (equation588LastOccurrenceIndex sequence owner).1 := by
  rw [equation588CandidateLastOccurrence,
    (equation588PushoutLineEquivIdentity sequence).symm_apply_apply]
  exact congrArg Subtype.val
    ((equation588PushoutLineOccurrenceEquivIndex sequence owner).apply_symm_apply
      (equation588LastOccurrenceIndex sequence owner))

/-- An explicitly encoded pushout owner occurs at a fixed candidate layer
exactly when it has a literal source line in that piece. -/
theorem equation588CandidateOwner_lineOccursAt_iff_exists_pieceLine
    (sequence :
      Section15StructuralSequence parameters ell H)
    (owner : Equation588PushoutLine sequence)
    (piece : PositiveCumulantLayerIndex ell.1) :
    (equation588CandidateLayerData sequence).LineOccursAt
        (equation588PushoutLineEquivIdentity sequence owner)
        (equation588CandidatePieceLayer (ell := ell) piece) ↔
      ∃ line : (sequence.pieces piece).1.data.incidence.Line,
        equation588PushoutLineMk sequence ⟨piece, line⟩ = owner := by
  constructor
  · intro occurs
    obtain ⟨line, lineName⟩ :=
      equation588CandidateLineOccursAt_exists_pieceLine sequence piece
        (equation588PushoutLineEquivIdentity sequence owner) occurs
    refine ⟨line, ?_⟩
    apply (equation588PushoutLineEquivIdentity sequence).injective
    change equation588PieceLineToCandidateRaw sequence piece line =
      equation588PushoutLineEquivIdentity sequence owner
    exact lineName
  · rintro ⟨line, ownerName⟩
    have occurs :=
      equation588PieceLineToCandidateRaw_lineOccursAt sequence piece line
    change (equation588CandidateLayerData sequence).LineOccursAt
      (equation588PushoutLineEquivIdentity sequence
        (equation588PushoutLineMk sequence ⟨piece, line⟩))
      (equation588CandidatePieceLayer (ell := ell) piece) at occurs
    rw [ownerName] at occurs
    exact occurs

/-- If a fixed-piece source line has a later literal occurrence with the same
pushout owner, then it is a root line of the fixed source piece. -/
theorem equation588SourceLine_isRoot_of_laterOccurrence
    (sequence :
      Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (line : (sequence.pieces piece).1.data.incidence.Line)
    (owner : Equation588PushoutLine sequence)
    (howner : equation588PushoutLineMk sequence ⟨piece, line⟩ = owner)
    (later : Equation588PushoutLineOccurrence sequence owner)
    (hlater : piece.1 < later.1.1.1) :
    (sequence.pieces piece).1.data.layers.IsRootLine line := by
  let lower : Equation588PushoutLineOccurrence sequence owner :=
    ⟨⟨piece, line⟩, howner⟩
  have hpieceLtTerminal : piece.1 < ell.1 := by
    exact hlater.trans_le (Finset.mem_Icc.mp later.1.1.2).2
  let interface : Equation588AdjacentInterfaceIndex ell :=
    ⟨piece, hpieceLtTerminal⟩
  have hlowerBefore : lower.1.1.1 ≤ interface.1.1 := by
    exact le_rfl
  have hlaterAfter :
      (equation588AdjacentInterfaceNext interface).1 ≤ later.1.1.1 := by
    change piece.1 + 1 ≤ later.1.1.1
    omega
  obtain ⟨cut, hcutInterface⟩ :=
    equation588PushoutLine_exists_interface_at_cut
      lower later interface hlowerBefore hlaterAfter
  rcases cut with ⟨⟨cutInterface, cutRoot⟩, hcutOwner⟩
  change cutInterface = interface at hcutInterface
  subst cutInterface
  change equation588PushoutLineMk sequence
      ⟨piece, cutRoot.1⟩ = owner at hcutOwner
  have hline : cutRoot.1 = line :=
    equation588PushoutLineMk_injective_at_piece (sequence := sequence) piece
      (hcutOwner.trans howner.symm)
  rw [← hline]
  exact cutRoot.2

/-- Root status is identical for two occurrences of one owner in the same
source piece. -/
theorem equation588Occurrence_isRoot_iff_of_piece_eq
    (sequence :
      Section15StructuralSequence parameters ell H)
    (owner : Equation588PushoutLine sequence)
    (first second : Equation588PushoutLineOccurrence sequence owner)
    (hpiece : first.1.1 = second.1.1) :
    (sequence.pieces first.1.1).1.data.layers.IsRootLine first.1.2 ↔
      (sequence.pieces second.1.1).1.data.layers.IsRootLine second.1.2 := by
  have hoccurrence : first = second :=
    equation588PushoutLineOccurrencePiece_injective hpiece
  subst second
  rfl

/-- An encoded source-piece line crosses its exact candidate layer exactly
when it is a source root line. -/
theorem equation588PieceLineToCandidateRaw_crosses_iff_isRoot
    (sequence :
      Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (line : (sequence.pieces piece).1.data.incidence.Line) :
    (equation588CandidateLayerData sequence).LineCrossesAt
        (equation588PieceLineToCandidateRaw sequence piece line)
        (equation588CandidatePieceLayer (ell := ell) piece) ↔
      (sequence.pieces piece).1.data.layers.IsRootLine line := by
  let owner := equation588PushoutLineMk sequence ⟨piece, line⟩
  change (equation588CandidateLayerData sequence).LineCrossesAt
      (equation588PushoutLineEquivIdentity sequence owner)
      (equation588CandidatePieceLayer (ell := ell) piece) ↔ _
  let last := equation588CandidateLastOccurrence sequence
    (equation588PushoutLineEquivIdentity sequence owner)
  have hlastOwner : equation588PushoutLineMk sequence last.1 = owner := by
    exact last.2.trans
      ((equation588PushoutLineEquivIdentity sequence).symm_apply_apply owner)
  let current : Equation588PushoutLineOccurrence sequence owner :=
    ⟨⟨piece, line⟩, rfl⟩
  let lastOwner : Equation588PushoutLineOccurrence sequence owner :=
    ⟨last.1, hlastOwner⟩
  have hcurrentLeLast : piece.1 ≤ last.1.1.1 := by
    let currentIndex : Equation588PushoutLineOccurrenceIndex sequence owner :=
      ⟨piece, line, rfl⟩
    have hle := equation588LastOccurrenceIndex_ge sequence owner currentIndex
    change piece.1 ≤
      (equation588LastOccurrenceIndex sequence owner).1.1 at hle
    have hlastPieceValue := congrArg Subtype.val
      (equation588CandidateLastOccurrence_owner_piece sequence owner)
    exact hle.trans_eq hlastPieceValue.symm
  constructor
  · intro hcrosses
    cases hsourceFinish :
        (sequence.pieces last.1.1).1.data.layers.finishLayer last.1.2 with
    | physical sourceFinish =>
        have hstrict := hcrosses.2
        simp only [equation588CandidateLayerData,
          equation588CandidateFinishLayer, last, hsourceFinish] at hstrict
        change piece.1 < last.1.1.1 at hstrict
        exact equation588SourceLine_isRoot_of_laterOccurrence
          sequence piece line owner rfl lastOwner hstrict
    | rootSentinel =>
        by_cases hlater : piece.1 < last.1.1.1
        · exact equation588SourceLine_isRoot_of_laterOccurrence
            sequence piece line owner rfl lastOwner hlater
        · have hpieceValue : last.1.1.1 = piece.1 := by omega
          have hpiece : current.1.1 = lastOwner.1.1 :=
            Subtype.ext hpieceValue.symm
          apply (equation588Occurrence_isRoot_iff_of_piece_eq
            sequence owner current lastOwner hpiece).2
          exact hsourceFinish
  · intro hroot
    have hoccurs :
        (equation588CandidateLayerData sequence).LineOccursAt
          (equation588PushoutLineEquivIdentity sequence owner)
          (equation588CandidatePieceLayer (ell := ell) piece) :=
      (equation588CandidateOwner_lineOccursAt_iff_exists_pieceLine
        sequence owner piece).2 ⟨line, rfl⟩
    constructor
    · exact hoccurs.1
    · cases hsourceFinish :
          (sequence.pieces last.1.1).1.data.layers.finishLayer last.1.2 with
      | rootSentinel =>
          simp only [equation588CandidateLayerData,
            equation588CandidateFinishLayer, last, hsourceFinish]
          trivial
      | physical sourceFinish =>
          have hstrict : piece.1 < last.1.1.1 := by
            by_contra hnot
            have hpieceValue : last.1.1.1 = piece.1 := by omega
            have hpiece : current.1.1 = lastOwner.1.1 :=
              Subtype.ext hpieceValue.symm
            have hlastRoot :=
              (equation588Occurrence_isRoot_iff_of_piece_eq
                sequence owner current lastOwner hpiece).1 hroot
            unfold LayerData.IsRootLine at hlastRoot
            rw [hsourceFinish] at hlastRoot
            cases hlastRoot
          simp only [equation588CandidateLayerData,
            equation588CandidateFinishLayer, last, hsourceFinish]
          exact hstrict

/-- Map a fixed-piece source root line into the exact candidate crossing-line
subtype. -/
def equation588RootLineToCandidateCrossing
    (sequence :
      Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (root : RootLine (sequence.pieces piece).1.data.layers) :
    {rawLine : (equation588CandidateRawIncidence sequence).Line //
      rawLine ∈ (equation588CandidateLayerData sequence).linesCrossingAt
        (equation588CandidatePieceLayer (ell := ell) piece)} :=
  ⟨equation588PieceLineToCandidateRaw sequence piece root.1,
    (equation588CandidateLayerData sequence).mem_linesCrossingAt
      (equation588CandidatePieceLayer (ell := ell) piece) _ |>.2
        ((equation588PieceLineToCandidateRaw_crosses_iff_isRoot
          sequence piece root.1).2 root.2)⟩

/-- The fixed-piece root-to-crossing map is injective pointwise. -/
theorem equation588RootLineToCandidateCrossing_injective
    (sequence :
      Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1) :
    Function.Injective
      (equation588RootLineToCandidateCrossing sequence piece) := by
  intro first second hequal
  apply Subtype.ext
  apply equation588PushoutLineMk_injective_at_piece
    (sequence := sequence) piece
  apply (equation588PushoutLineEquivIdentity sequence).injective
  exact congrArg Subtype.val hequal

/-- Every candidate line crossing a fixed piece layer comes from a source root
line in that piece. -/
theorem equation588RootLineToCandidateCrossing_surjective
    (sequence :
      Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1) :
    Function.Surjective
      (equation588RootLineToCandidateCrossing sequence piece) := by
  intro target
  let owner :=
    (equation588PushoutLineEquivIdentity sequence).symm target.1
  have hownerName :
      equation588PushoutLineEquivIdentity sequence owner = target.1 :=
    (equation588PushoutLineEquivIdentity sequence).apply_symm_apply target.1
  have hcrossesTarget :
      (equation588CandidateLayerData sequence).LineCrossesAt target.1
        (equation588CandidatePieceLayer (ell := ell) piece) :=
    ((equation588CandidateLayerData sequence).mem_linesCrossingAt
      (equation588CandidatePieceLayer (ell := ell) piece) target.1).1
        target.2
  have hoccursOwner :
      (equation588CandidateLayerData sequence).LineOccursAt
        (equation588PushoutLineEquivIdentity sequence owner)
        (equation588CandidatePieceLayer (ell := ell) piece) := by
    rw [hownerName]
    exact (equation588CandidateLayerData sequence).lineCrossesAt_imp_lineOccursAt
      hcrossesTarget
  obtain ⟨line, hlineOwner⟩ :=
    (equation588CandidateOwner_lineOccursAt_iff_exists_pieceLine
      sequence owner piece).1 hoccursOwner
  have hlineName :
      equation588PieceLineToCandidateRaw sequence piece line = target.1 := by
    unfold equation588PieceLineToCandidateRaw
    rw [hlineOwner, hownerName]
  have hlineCrosses :
      (equation588CandidateLayerData sequence).LineCrossesAt
        (equation588PieceLineToCandidateRaw sequence piece line)
        (equation588CandidatePieceLayer (ell := ell) piece) := by
    rw [hlineName]
    exact hcrossesTarget
  let root : RootLine (sequence.pieces piece).1.data.layers :=
    ⟨line, (equation588PieceLineToCandidateRaw_crosses_iff_isRoot
      sequence piece line).1 hlineCrosses⟩
  refine ⟨root, Subtype.ext ?_⟩
  exact hlineName

/-- Explicit representation bridge between the source root-line
carrier in a fixed piece and the candidate crossing-line carrier at the same
absolute layer. -/
def equation588RootLineEquivCandidateLinesCrossingAt
    (sequence :
      Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1) :
    RootLine (sequence.pieces piece).1.data.layers ≃
      {rawLine : (equation588CandidateRawIncidence sequence).Line //
        rawLine ∈ (equation588CandidateLayerData sequence).linesCrossingAt
          (equation588CandidatePieceLayer (ell := ell) piece)} :=
  Equiv.ofBijective
    (equation588RootLineToCandidateCrossing sequence piece)
    ⟨equation588RootLineToCandidateCrossing_injective sequence piece,
      equation588RootLineToCandidateCrossing_surjective sequence piece⟩

/-- Value naming law for the fixed-piece root/crossing equivalence. -/
@[simp] theorem equation588RootLineEquivCandidateLinesCrossingAt_apply
    (sequence :
      Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (root : RootLine (sequence.pieces piece).1.data.layers) :
    (equation588RootLineEquivCandidateLinesCrossingAt
      sequence piece root).1 =
        equation588PieceLineToCandidateRaw sequence piece root.1 :=
  rfl

/-- The terminal selected piece occupies exactly the top candidate layer. -/
theorem equation588CandidateTerminalPieceLayer_eq_top
    (sequence :
      Section15StructuralSequence parameters ell H) :
    equation588CandidatePieceLayer (ell := ell)
        (equation587TerminalPositiveLayer ell) =
      (equation588CandidateLayerData sequence).bounds.top := by
  apply Subtype.ext
  rfl

/-- Candidate lines crossing the terminal piece layer are exactly the global
candidate root lines. -/
theorem equation588CandidateTerminalLinesCrossing_eq_rootLines
    (sequence :
      Section15StructuralSequence parameters ell H) :
    (equation588CandidateLayerData sequence).linesCrossingAt
        (equation588CandidatePieceLayer (ell := ell)
          (equation587TerminalPositiveLayer ell)) =
      (equation588CandidateLayerData sequence).rootLines := by
  rw [equation588CandidateTerminalPieceLayer_eq_top]
  exact (equation588CandidateLayerData sequence).linesCrossingAt_top_eq_rootLines

/-- Explicit subtype equivalence from terminal crossing lines to candidate
root lines. -/
def equation588CandidateTerminalCrossingEquivRootLines
    (sequence :
      Section15StructuralSequence parameters ell H) :
    {rawLine : (equation588CandidateRawIncidence sequence).Line //
      rawLine ∈ (equation588CandidateLayerData sequence).linesCrossingAt
        (equation588CandidatePieceLayer (ell := ell)
          (equation587TerminalPositiveLayer ell))} ≃
    {rawLine : (equation588CandidateRawIncidence sequence).Line //
      rawLine ∈ (equation588CandidateLayerData sequence).rootLines} :=
  Equiv.subtypeEquivRight fun rawLine => by
    rw [equation588CandidateTerminalLinesCrossing_eq_rootLines]

/-- Explicit terminal representation bridge: root lines of the
terminal source representative are exactly the implemented candidate root
lines. -/
def equation588TerminalRootLineEquivCandidateRootLines
    (sequence :
      Section15StructuralSequence parameters ell H) :
    RootLine
        (sequence.pieces (equation587TerminalPositiveLayer ell)).1.data.layers ≃
      {rawLine : (equation588CandidateRawIncidence sequence).Line //
        rawLine ∈ (equation588CandidateLayerData sequence).rootLines} :=
  (equation588RootLineEquivCandidateLinesCrossingAt sequence
    (equation587TerminalPositiveLayer ell)).trans
      (equation588CandidateTerminalCrossingEquivRootLines sequence)

/-- Value naming law for the terminal source-root/candidate-root equivalence. -/
@[simp] theorem equation588TerminalRootLineEquivCandidateRootLines_apply
    (sequence :
      Section15StructuralSequence parameters ell H)
    (root : RootLine
      (sequence.pieces (equation587TerminalPositiveLayer ell)).1.data.layers) :
    (equation588TerminalRootLineEquivCandidateRootLines
      sequence root).1 =
      equation588PieceLineToCandidateRaw sequence
        (equation587TerminalPositiveLayer ell) root.1 :=
  rfl


end
end Section15StructuralEngine

/-! The original regular API is retained with its literal public types.
Each wrapper reuses the structural proof above on the unchanged pieces. -/

open Boltzmann.Molecule

@[simp] theorem equation588CandidateLastOccurrence_owner_piece :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence),
    Eq.{1}
      (Sigma.fst.{0, 0}
        (Subtype.val.{1}
          (@equation588CandidateLastOccurrence parameters ell H
            sequence
            (DFunLike.coe.{1, 1, 1}
              (@equation588PushoutLineEquivIdentity parameters ell H
                sequence)
              owner))))
      (Subtype.val.{1}
        (@equation588LastOccurrenceIndex parameters ell H
          sequence owner)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateLastOccurrence_owner_piece parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateOwner_lineOccursAt_iff_exists_pieceLine :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)),
    LayerData.LineOccursAt
        (@equation588CandidateLayerData parameters ell H
          sequence)
        (DFunLike.coe.{1, 1, 1}
          (@equation588PushoutLineEquivIdentity parameters ell H
            sequence)
          owner)
        (@equation588CandidatePieceLayer parameters ell piece) ↔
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
          (@equation588PushoutLineMk parameters ell H
            sequence
            (Sigma.mk.{0, 0} piece line))
          owner :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateOwner_lineOccursAt_iff_exists_pieceLine parameters
      ell H (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588CandidateTerminalCrossingEquivRootLines :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          Equiv.{1, 1}
            (Subtype.{1}
              fun
                (rawLine :
                  RawIncidence.Line
                    (@equation588CandidateRawIncidence parameters ell H
                      sequence)) =>
              Membership.mem.{0, 0}
                (LayerData.linesCrossingAt
                  (@equation588CandidateLayerData parameters ell H
                    sequence)
                  (@equation588CandidatePieceLayer parameters ell
                    (@equation587TerminalPositiveLayer parameters ell)))
                rawLine)
            (Subtype.{1}
              fun
                (rawLine :
                  RawIncidence.Line
                    (@equation588CandidateRawIncidence parameters ell H
                      sequence)) =>
              Membership.mem.{0, 0}
                (LayerData.rootLines
                  (@equation588CandidateLayerData parameters ell H
                    sequence))
                rawLine) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateTerminalCrossingEquivRootLines parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateTerminalLinesCrossing_eq_rootLines :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H),
    Eq.{1}
      (LayerData.linesCrossingAt
        (@equation588CandidateLayerData parameters ell H
          sequence)
        (@equation588CandidatePieceLayer parameters ell
          (@equation587TerminalPositiveLayer parameters ell)))
      (LayerData.rootLines
        (@equation588CandidateLayerData parameters ell H
          sequence)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateTerminalLinesCrossing_eq_rootLines parameters ell
      H (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateTerminalPieceLayer_eq_top :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H),
    Eq.{1}
      (@equation588CandidatePieceLayer parameters ell
        (@equation587TerminalPositiveLayer parameters ell))
      (LayerBounds.top
        (LayerData.bounds
          (@equation588CandidateLayerData parameters ell H
            sequence))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateTerminalPieceLayer_eq_top parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588Occurrence_isRoot_iff_of_piece_eq :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (first second :
      @Equation588PushoutLineOccurrence parameters ell H
        sequence owner),
    Eq.{1} (Sigma.fst.{0, 0} (Subtype.val.{1} first)) (Sigma.fst.{0, 0} (Subtype.val.{1} second)) →
      (LayerData.IsRootLine
          (MoleculeData.layers
            (LabeledMolecule.data
              (Subtype.val.{1}
                (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                  sequence
                  (Sigma.fst.{0, 0} (Subtype.val.{1} first))))))
          (Sigma.snd.{0, 0} (Subtype.val.{1} first)) ↔
        LayerData.IsRootLine
          (MoleculeData.layers
            (LabeledMolecule.data
              (Subtype.val.{1}
                (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                  sequence
                  (Sigma.fst.{0, 0} (Subtype.val.{1} second))))))
          (Sigma.snd.{0, 0} (Subtype.val.{1} second))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588Occurrence_isRoot_iff_of_piece_eq parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588PieceLineToCandidateRaw_crosses_iff_isRoot :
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
    LayerData.LineCrossesAt
        (@equation588CandidateLayerData parameters ell H
          sequence)
        (@equation588PieceLineToCandidateRaw parameters ell H
          sequence piece line)
        (@equation588CandidatePieceLayer parameters ell piece) ↔
      LayerData.IsRootLine
        (MoleculeData.layers
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))
        line :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588PieceLineToCandidateRaw_crosses_iff_isRoot parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588RootLineEquivCandidateLinesCrossingAt :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)) →
            Equiv.{1, 1}
              (RootLine
                (MoleculeData.layers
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
                  (LayerData.linesCrossingAt
                    (@equation588CandidateLayerData parameters ell H
                      sequence)
                    (@equation588CandidatePieceLayer parameters ell piece))
                  rawLine) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588RootLineEquivCandidateLinesCrossingAt parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588RootLineEquivCandidateLinesCrossingAt_apply :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell))
    (root :
      RootLine
        (MoleculeData.layers
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))),
    Eq.{1}
      (Subtype.val.{1}
        (DFunLike.coe.{1, 1, 1}
          (@equation588RootLineEquivCandidateLinesCrossingAt parameters ell
            H sequence piece)
          root))
      (@equation588PieceLineToCandidateRaw parameters ell H
        sequence piece
        (Subtype.val.{1} root)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588RootLineEquivCandidateLinesCrossingAt_apply parameters ell
      H (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588RootLineToCandidateCrossing :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)) →
            RootLine
                (MoleculeData.layers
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
                  (LayerData.linesCrossingAt
                    (@equation588CandidateLayerData parameters ell H
                      sequence)
                    (@equation588CandidatePieceLayer parameters ell piece))
                  rawLine :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588RootLineToCandidateCrossing parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588RootLineToCandidateCrossing_injective :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)),
    Function.Injective.{1, 1}
      (@equation588RootLineToCandidateCrossing parameters ell H
        sequence piece) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588RootLineToCandidateCrossing_injective parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588RootLineToCandidateCrossing_surjective :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)),
    Function.Surjective.{1, 1}
      (@equation588RootLineToCandidateCrossing parameters ell H
        sequence piece) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588RootLineToCandidateCrossing_surjective parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588SourceLine_isRoot_of_laterOccurrence :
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
                sequence piece)))))
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence),
    Eq.{1}
        (@equation588PushoutLineMk parameters ell H
          sequence
          (Sigma.mk.{0, 0} piece line))
        owner →
      ∀
        (later :
          @Equation588PushoutLineOccurrence parameters ell H
            sequence owner),
        LT.lt.{0} (Subtype.val.{1} piece) (Subtype.val.{1} (Sigma.fst.{0, 0} (Subtype.val.{1} later))) →
          LayerData.IsRootLine
            (MoleculeData.layers
              (LabeledMolecule.data
                (Subtype.val.{1}
                  (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                    sequence piece))))
            line :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588SourceLine_isRoot_of_laterOccurrence parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588TerminalRootLineEquivCandidateRootLines :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          Equiv.{1, 1}
            (RootLine
              (MoleculeData.layers
                (LabeledMolecule.data
                  (Subtype.val.{1}
                    (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                      sequence
                      (@equation587TerminalPositiveLayer parameters ell))))))
            (Subtype.{1}
              fun
                (rawLine :
                  RawIncidence.Line
                    (@equation588CandidateRawIncidence parameters ell H
                      sequence)) =>
              Membership.mem.{0, 0}
                (LayerData.rootLines
                  (@equation588CandidateLayerData parameters ell H
                    sequence))
                rawLine) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588TerminalRootLineEquivCandidateRootLines parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588TerminalRootLineEquivCandidateRootLines_apply :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (root :
      RootLine
        (MoleculeData.layers
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence
                (@equation587TerminalPositiveLayer parameters ell)))))),
    Eq.{1}
      (Subtype.val.{1}
        (DFunLike.coe.{1, 1, 1}
          (@equation588TerminalRootLineEquivCandidateRootLines parameters
            ell H sequence)
          root))
      (@equation588PieceLineToCandidateRaw parameters ell H
        sequence
        (@equation587TerminalPositiveLayer parameters ell) (Subtype.val.{1} root)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588TerminalRootLineEquivCandidateRootLines_apply parameters
      ell H (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable section
variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- The conditional candidate labeling preserves each terminal source root's
literal natural label. -/
@[simp] theorem equation588TerminalRootLineEquivCandidateRootLines_label
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588InheritedLabelKernelExact sequence)
    (root : RootLine
      (sequence.pieces (equation587TerminalPositiveLayer ell)).1.data.layers) :
    equation588CandidateLineLabeling sequence hkernel
        (equation588TerminalRootLineEquivCandidateRootLines
          sequence root).1 =
      (sequence.pieces
        (equation587TerminalPositiveLayer ell)).1.labels root.1 := by
  simp [equation588PieceLineToCandidateRaw,
    equation588TaggedLineLabel]

/-- Under the explicit inherited-label kernel, the candidate root-label set is
exactly the terminal prescribed root set `H`. -/
theorem equation588CandidateRootLabelSet_eq
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588InheritedLabelKernelExact sequence) :
    (equation588CandidateLineLabeling sequence hkernel).rootLabelSet
        (equation588CandidateLayerData sequence) = H := by
  ext label
  constructor
  · intro hcandidate
    obtain ⟨rawLine, hrawRoot, hrawLabel⟩ :=
      ((equation588CandidateLineLabeling sequence hkernel).mem_rootLabelSet
        (equation588CandidateLayerData sequence) label).1 hcandidate
    let targetRoot :
        {candidateLine : (equation588CandidateRawIncidence sequence).Line //
          candidateLine ∈
            (equation588CandidateLayerData sequence).rootLines} :=
      ⟨rawLine,
        ((equation588CandidateLayerData sequence).mem_rootLines rawLine).2
          hrawRoot⟩
    let sourceRoot :=
      (equation588TerminalRootLineEquivCandidateRootLines
        sequence).symm targetRoot
    have hmap :
        equation588TerminalRootLineEquivCandidateRootLines
            sequence sourceRoot = targetRoot :=
      (equation588TerminalRootLineEquivCandidateRootLines
        sequence).apply_symm_apply targetRoot
    have hsourceLabel :
        (sequence.pieces
          (equation587TerminalPositiveLayer ell)).1.labels sourceRoot.1 =
          label := by
      have hpreserved :=
        equation588TerminalRootLineEquivCandidateRootLines_label
          sequence hkernel sourceRoot
      have hrawName := congrArg Subtype.val hmap
      rw [hrawName] at hpreserved
      exact hpreserved.symm.trans hrawLabel
    have hsourceMem : label ∈
        (sequence.pieces
          (equation587TerminalPositiveLayer ell)).1.labels.rootLabelSet
            (sequence.pieces
              (equation587TerminalPositiveLayer ell)).1.data.layers :=
      ((sequence.pieces
        (equation587TerminalPositiveLayer ell)).1.labels.mem_rootLabelSet
          (sequence.pieces
            (equation587TerminalPositiveLayer ell)).1.data.layers label).2
        ⟨sourceRoot.1, sourceRoot.2, hsourceLabel⟩
    rw [sequence.terminalPiece_rootLabelSet_eq] at hsourceMem
    exact hsourceMem
  · intro hlabel
    have hsourceMem : label ∈
        (sequence.pieces
          (equation587TerminalPositiveLayer ell)).1.labels.rootLabelSet
            (sequence.pieces
              (equation587TerminalPositiveLayer ell)).1.data.layers := by
      rw [sequence.terminalPiece_rootLabelSet_eq]
      exact hlabel
    obtain ⟨sourceLine, hsourceRoot, hsourceLabel⟩ :=
      ((sequence.pieces
        (equation587TerminalPositiveLayer ell)).1.labels.mem_rootLabelSet
          (sequence.pieces
            (equation587TerminalPositiveLayer ell)).1.data.layers label).1
        hsourceMem
    let sourceRoot : RootLine
        (sequence.pieces
          (equation587TerminalPositiveLayer ell)).1.data.layers :=
      ⟨sourceLine, hsourceRoot⟩
    let targetRoot :=
      equation588TerminalRootLineEquivCandidateRootLines
        sequence sourceRoot
    apply ((equation588CandidateLineLabeling sequence hkernel).mem_rootLabelSet
      (equation588CandidateLayerData sequence) label).2
    refine ⟨targetRoot.1,
      ((equation588CandidateLayerData sequence).mem_rootLines
        targetRoot.1).1 targetRoot.2, ?_⟩
    exact (equation588TerminalRootLineEquivCandidateRootLines_label
      sequence hkernel sourceRoot).trans hsourceLabel

/-- The conditional candidate `LabeledMolecule` lies in the exact root-label
fiber `H`. -/
theorem equation588CandidateLabeledMolecule_rootLabelSet_eq
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588InheritedLabelKernelExact sequence) :
    (equation588CandidateLabeledMolecule sequence hkernel).labels.rootLabelSet
        (equation588CandidateLabeledMolecule sequence hkernel).data.layers = H :=
  equation588CandidateRootLabelSet_eq sequence hkernel

end

end Boltzmann.HardSphere
