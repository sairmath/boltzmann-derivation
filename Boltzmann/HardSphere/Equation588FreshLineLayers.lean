module

public import Boltzmann.HardSphere.Equation588FreshPushoutLineEquiv
public import Boltzmann.HardSphere.Equation588CandidateCrossingRootEquiv
public import Boltzmann.HardSphere.Equation588CandidateLifespanCoverage

/-!
# Exact fresh candidate lifespans and literal root labels

Source: particle-line lifespans and roots in Definitions 3.1(2) and 3.3,
printed page 26; the source-piece merge before (5.88), printed pages
57--58, of the locked arXiv:2408.07818v3 paper.

Actual fixed-piece line witnesses prove occurring and crossing equivalence
at every physical layer. The separately proved nonempty lifespan of each
candidate line recovers both exact endpoints; the root sentinel is handled
as a separate constructor. This is not an assertion that arbitrary
molecules have nonempty lifespans, nor an inference from aggregate counts.

The required-label kernel suffices for these structural laws. Literal root
label equality additionally supplies the original full inherited-label
kernel, since the original labeled candidate must genuinely be defined.
Arbitrary non-root labels and general source-class choices are not fixed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

theorem equation588FreshCandidate_lineOccursAt_iff
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (line : (equation588CandidateRawIncidence
      (equation588FreshSequence sequence hkernel)).Line)
    (layer : AtomLayer (equation588CandidateLayerBounds (ell := ell))) :
    (equation588CandidateLayerData (equation588FreshSequence sequence hkernel)).LineOccursAt
        line layer ↔
      (equation588CandidateLayerData sequence).LineOccursAt
        (equation588FreshCandidateRawLineEquiv sequence hkernel line) layer := by
  let piece : PositiveCumulantLayerIndex ell.1 := ⟨layer.1, layer.2⟩
  change (equation588CandidateLayerData
      (equation588FreshSequence sequence hkernel)).LineOccursAt line
        (equation588CandidatePieceLayer (ell := ell) piece) ↔
    (equation588CandidateLayerData sequence).LineOccursAt
      (equation588FreshCandidateRawLineEquiv sequence hkernel line)
      (equation588CandidatePieceLayer (ell := ell) piece)
  rw [← (equation588CandidateLayerData sequence).mem_linesOccurringAt,
    ← equation588_exists_pieceLine_iff_mem_candidateLinesOccurringAt]
  rw [← (equation588CandidateLayerData
    (equation588FreshSequence sequence hkernel)).mem_linesOccurringAt
      (equation588CandidatePieceLayer (ell := ell) piece) line,
    ← equation588_exists_pieceLine_iff_mem_candidateLinesOccurringAt]
  constructor
  · rintro ⟨sourceLine, equal⟩
    refine ⟨sourceLine, ?_⟩
    rw [← equation588FreshCandidateRawLineEquiv_pieceLine sequence hkernel piece]
    exact congrArg (equation588FreshCandidateRawLineEquiv sequence hkernel) equal
  · rintro ⟨sourceLine, equal⟩
    refine ⟨sourceLine, ?_⟩
    apply (equation588FreshCandidateRawLineEquiv sequence hkernel).injective
    rw [equation588FreshCandidateRawLineEquiv_pieceLine]
    exact equal

theorem equation588FreshCandidate_lineCrossesAt_iff
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (line : (equation588CandidateRawIncidence
      (equation588FreshSequence sequence hkernel)).Line)
    (layer : AtomLayer (equation588CandidateLayerBounds (ell := ell))) :
    (equation588CandidateLayerData (equation588FreshSequence sequence hkernel)).LineCrossesAt
        line layer ↔
      (equation588CandidateLayerData sequence).LineCrossesAt
        (equation588FreshCandidateRawLineEquiv sequence hkernel line) layer := by
  let piece : PositiveCumulantLayerIndex ell.1 := ⟨layer.1, layer.2⟩
  constructor
  · intro crosses
    have occurs := (equation588CandidateLayerData
      (equation588FreshSequence sequence hkernel)).lineCrossesAt_imp_lineOccursAt crosses
    obtain ⟨sourceLine, equal⟩ := equation588CandidateLineOccursAt_exists_pieceLine
      (equation588FreshSequence sequence hkernel) piece line occurs
    rw [← equal] at crosses ⊢
    rw [equation588FreshCandidateRawLineEquiv_pieceLine]
    exact (equation588PieceLineToCandidateRaw_crosses_iff_isRoot
      sequence piece sourceLine).mpr
        ((equation588PieceLineToCandidateRaw_crosses_iff_isRoot
          (equation588FreshSequence sequence hkernel) piece sourceLine).mp crosses)
  · intro crosses
    have occurs := (equation588FreshCandidate_lineOccursAt_iff
      sequence hkernel line layer).mpr
        ((equation588CandidateLayerData sequence).lineCrossesAt_imp_lineOccursAt crosses)
    obtain ⟨sourceLine, equal⟩ := equation588CandidateLineOccursAt_exists_pieceLine
      (equation588FreshSequence sequence hkernel) piece line occurs
    rw [← equal, equation588FreshCandidateRawLineEquiv_pieceLine] at crosses
    rw [← equal]
    exact (equation588PieceLineToCandidateRaw_crosses_iff_isRoot
      (equation588FreshSequence sequence hkernel) piece sourceLine).mpr
        ((equation588PieceLineToCandidateRaw_crosses_iff_isRoot
          sequence piece sourceLine).mp crosses)

theorem equation588FreshCandidate_isRootLine_iff
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (line : (equation588CandidateRawIncidence
      (equation588FreshSequence sequence hkernel)).Line) :
    (equation588CandidateLayerData (equation588FreshSequence sequence hkernel)).IsRootLine
        line ↔
      (equation588CandidateLayerData sequence).IsRootLine
        (equation588FreshCandidateRawLineEquiv sequence hkernel line) := by
  rw [← LayerData.lineCrossesAt_top_iff_isRootLine,
    ← LayerData.lineCrossesAt_top_iff_isRootLine]
  exact equation588FreshCandidate_lineCrossesAt_iff sequence hkernel line _

theorem equation588FreshCandidate_startLayer
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (line : (equation588CandidateRawIncidence
      (equation588FreshSequence sequence hkernel)).Line) :
    (equation588CandidateLayerData (equation588FreshSequence sequence hkernel)).startLayer line =
      (equation588CandidateLayerData sequence).startLayer
        (equation588FreshCandidateRawLineEquiv sequence hkernel line) := by
  let fresh := equation588CandidateLayerData (equation588FreshSequence sequence hkernel)
  let original := equation588CandidateLayerData sequence
  let targetLine := equation588FreshCandidateRawLineEquiv sequence hkernel line
  have freshOccurs : fresh.LineOccursAt line (fresh.startLayer line) :=
    ⟨le_rfl, equation588CandidateFinishLayer_contains_startLayer
      (equation588FreshSequence sequence hkernel) line⟩
  have originalOccurs : original.LineOccursAt targetLine (original.startLayer targetLine) :=
    ⟨le_rfl, equation588CandidateFinishLayer_contains_startLayer sequence targetLine⟩
  have originalLe := ((equation588FreshCandidate_lineOccursAt_iff
    sequence hkernel line (fresh.startLayer line)).mp freshOccurs).1
  have freshLe := ((equation588FreshCandidate_lineOccursAt_iff
    sequence hkernel line (original.startLayer targetLine)).mpr originalOccurs).1
  exact Subtype.ext (Nat.le_antisymm freshLe originalLe)

/-- Complete endpoint transport follows from actual pointwise occurring
and crossing witnesses, with the root sentinel distinguished explicitly.
Every candidate line has its separately proved nonempty lifespan. -/
theorem equation588FreshCandidate_finishLayer
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (line : (equation588CandidateRawIncidence
      (equation588FreshSequence sequence hkernel)).Line) :
    (equation588CandidateLayerData (equation588FreshSequence sequence hkernel)).finishLayer line =
      (equation588CandidateLayerData sequence).finishLayer
        (equation588FreshCandidateRawLineEquiv sequence hkernel line) := by
  let fresh := equation588CandidateLayerData (equation588FreshSequence sequence hkernel)
  let original := equation588CandidateLayerData sequence
  let targetLine := equation588FreshCandidateRawLineEquiv sequence hkernel line
  have rootIff := equation588FreshCandidate_isRootLine_iff sequence hkernel line
  change fresh.finishLayer line = .rootSentinel ↔
    original.finishLayer targetLine = .rootSentinel at rootIff
  change fresh.finishLayer line = original.finishLayer targetLine
  cases freshFinish : fresh.finishLayer line with
  | rootSentinel => exact (rootIff.mp freshFinish).symm
  | physical first =>
    cases originalFinish : original.finishLayer targetLine with
    | rootSentinel =>
      have impossible := rootIff.mpr originalFinish
      rw [freshFinish] at impossible
      cases impossible
    | physical last =>
      have freshCoverage := equation588CandidateFinishLayer_contains_startLayer
        (equation588FreshSequence sequence hkernel) line
      change (fresh.finishLayer line).Contains (fresh.startLayer line) at freshCoverage
      rw [freshFinish] at freshCoverage
      have originalCoverage := equation588CandidateFinishLayer_contains_startLayer
        sequence targetLine
      change (original.finishLayer targetLine).Contains
        (original.startLayer targetLine) at originalCoverage
      rw [originalFinish] at originalCoverage
      have freshOccurs : fresh.LineOccursAt line first := by
        refine ⟨freshCoverage, ?_⟩
        rw [freshFinish]
        exact le_rfl
      have originalOccurs : original.LineOccursAt targetLine last := by
        refine ⟨originalCoverage, ?_⟩
        rw [originalFinish]
        exact le_rfl
      have firstLe := ((equation588FreshCandidate_lineOccursAt_iff
        sequence hkernel line first).mp freshOccurs).2
      change (original.finishLayer targetLine).Contains first at firstLe
      rw [originalFinish] at firstLe
      have lastLe := ((equation588FreshCandidate_lineOccursAt_iff
        sequence hkernel line last).mpr originalOccurs).2
      change (fresh.finishLayer line).Contains last at lastLe
      rw [freshFinish] at lastLe
      exact congrArg FinishLayer.physical (Subtype.ext (Nat.le_antisymm firstLe lastLe))

theorem equation588FreshCandidate_finishLayer_exactCode
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (line : (equation588CandidateRawIncidence
      (equation588FreshSequence sequence hkernel)).Line) :
    ((equation588CandidateLayerData (equation588FreshSequence sequence hkernel)).finishLayer
        line).exactCode =
      ((equation588CandidateLayerData sequence).finishLayer
        (equation588FreshCandidateRawLineEquiv sequence hkernel line)).exactCode :=
  congrArg FinishLayer.exactCode
    (equation588FreshCandidate_finishLayer sequence hkernel line)

/-- Literal root labels agree through the implemented line equivalence
when the original candidate is also supplied its required full inherited
label kernel. Arbitrary non-root labels need not agree. -/
theorem equation588FreshCandidate_rootLabel
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (originalKernel : Equation588InheritedLabelKernelExact sequence)
    (line : (equation588CandidateRawIncidence
      (equation588FreshSequence sequence hkernel)).Line)
    (hroot : (equation588CandidateLayerData
      (equation588FreshSequence sequence hkernel)).IsRootLine line) :
    equation588CandidateLineLabeling (equation588FreshSequence sequence hkernel)
        (equation588FreshSequence_inheritedLabelKernelExact sequence hkernel) line =
      equation588CandidateLineLabeling sequence originalKernel
        (equation588FreshCandidateRawLineEquiv sequence hkernel line) := by
  obtain ⟨root, rootName⟩ :=
    (equation588TerminalRootLineEquivCandidateRootLines
      (equation588FreshSequence sequence hkernel)).surjective
        ⟨line, ((equation588CandidateLayerData
          (equation588FreshSequence sequence hkernel)).mem_rootLines line).mpr hroot⟩
  have lineName : equation588PieceLineToCandidateRaw
      (equation588FreshSequence sequence hkernel)
      (equation587TerminalPositiveLayer ell) root.1 = line :=
    congrArg Subtype.val rootName
  rw [← lineName, equation588FreshCandidateRawLineEquiv_pieceLine]
  simp only [equation588PieceLineToCandidateRaw, equation588CandidateLineLabeling_mk]
  exact equation588FreshPieceLabeling_apply_root sequence hkernel
    (equation587TerminalPositiveLayer ell) root.1 root.2

end

end Boltzmann.HardSphere
