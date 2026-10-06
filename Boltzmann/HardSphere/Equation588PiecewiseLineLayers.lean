module

public import Boltzmann.HardSphere.Equation588PiecewiseRawLineEquiv
public import Boltzmann.HardSphere.Equation588CandidateCrossingRootEquiv
public import Boltzmann.HardSphere.Equation588CandidateLifespanCoverage

/-!
# Complete candidate line-layer transport under compatible piece maps

Source: particle-line lifespans and root sentinels in Definitions 3.1(2)
and 3.3, printed page 26; the multi-layer merge before (5.88), printed
pages 57--58, of the locked arXiv:2408.07818v3 paper.

Actual fixed-piece projections give both directions of occurring-line
transport. Piecewise root-state transport gives crossing equivalence
and the candidate root-state iff. The separately established nonempty
lifespan of EACH CANDIDATE line then recovers exact start and finish layers
by antisymmetry. The finish sentinel is a separate constructor; its exact
code is preserved too. This is not a nonempty-lifespan assertion for
arbitrary molecule data or a conclusion from aggregate counts.

Only actual piece MoleculeDataIso maps and forward interface compatibility
are supplied. No extra label law, label kernel, forest, global incidence
isomorphism, or desired layer equality is assumed. Complete line and
lifespan compatibility is not full molecule gluing naturality, root-label
transport, source-class descent, reverse coverage, or the (5.88) identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
variable (source target :
  Equation587ExactRegularRepresentativeSequence parameters ell H)
variable (pieceIso : ∀ piece : PositiveCumulantLayerIndex ell.1,
  MoleculeDataIso (source.pieces piece).1.data (target.pieces piece).1.data)
variable (hcompatible : Equation588PiecewiseInterfaceCompatible source target pieceIso)

theorem equation588Candidate_lineOccursAt_iff_of_pieceIso
    (line : (equation588CandidateRawIncidence source).Line)
    (layer : AtomLayer (equation588CandidateLayerBounds (ell := ell))) :
    (equation588CandidateLayerData source).LineOccursAt line layer ↔
      (equation588CandidateLayerData target).LineOccursAt
        (equation588CandidateRawLineEquivOfPieceIso
          source target pieceIso hcompatible line) layer := by
  let piece : PositiveCumulantLayerIndex ell.1 := ⟨layer.1, layer.2⟩
  change (equation588CandidateLayerData source).LineOccursAt line
      (equation588CandidatePieceLayer (ell := ell) piece) ↔
    (equation588CandidateLayerData target).LineOccursAt
      (equation588CandidateRawLineEquivOfPieceIso
        source target pieceIso hcompatible line)
      (equation588CandidatePieceLayer (ell := ell) piece)
  rw [← (equation588CandidateLayerData target).mem_linesOccurringAt,
    ← equation588_exists_pieceLine_iff_mem_candidateLinesOccurringAt]
  rw [← (equation588CandidateLayerData source).mem_linesOccurringAt
      (equation588CandidatePieceLayer (ell := ell) piece) line,
    ← equation588_exists_pieceLine_iff_mem_candidateLinesOccurringAt]
  constructor
  · rintro ⟨sourceLine, equal⟩
    refine ⟨(pieceIso piece).incidenceIso.lineEquiv sourceLine, ?_⟩
    rw [← equation588CandidateRawLineEquivOfPieceIso_pieceLine
      source target pieceIso hcompatible piece]
    exact congrArg (equation588CandidateRawLineEquivOfPieceIso
      source target pieceIso hcompatible) equal
  · rintro ⟨targetLine, equal⟩
    refine ⟨(pieceIso piece).incidenceIso.lineEquiv.symm targetLine, ?_⟩
    apply (equation588CandidateRawLineEquivOfPieceIso
      source target pieceIso hcompatible).injective
    rw [equation588CandidateRawLineEquivOfPieceIso_pieceLine,
      Equiv.apply_symm_apply]
    exact equal

theorem equation588Candidate_lineCrossesAt_iff_of_pieceIso
    (line : (equation588CandidateRawIncidence source).Line)
    (layer : AtomLayer (equation588CandidateLayerBounds (ell := ell))) :
    (equation588CandidateLayerData source).LineCrossesAt line layer ↔
      (equation588CandidateLayerData target).LineCrossesAt
        (equation588CandidateRawLineEquivOfPieceIso
          source target pieceIso hcompatible line) layer := by
  let piece : PositiveCumulantLayerIndex ell.1 := ⟨layer.1, layer.2⟩
  constructor
  · intro crosses
    have occurs := (equation588CandidateLayerData source).lineCrossesAt_imp_lineOccursAt
      crosses
    obtain ⟨sourceLine, equal⟩ := equation588CandidateLineOccursAt_exists_pieceLine
      source piece line occurs
    rw [← equal] at crosses ⊢
    rw [equation588CandidateRawLineEquivOfPieceIso_pieceLine]
    exact (equation588PieceLineToCandidateRaw_crosses_iff_isRoot
      target piece ((pieceIso piece).incidenceIso.lineEquiv sourceLine)).mpr
        (((pieceIso piece).isRootLine_iff sourceLine).mpr
          ((equation588PieceLineToCandidateRaw_crosses_iff_isRoot
            source piece sourceLine).mp crosses))
  · intro crosses
    have occurs := (equation588Candidate_lineOccursAt_iff_of_pieceIso
      source target pieceIso hcompatible line layer).mpr
        ((equation588CandidateLayerData target).lineCrossesAt_imp_lineOccursAt crosses)
    obtain ⟨sourceLine, equal⟩ := equation588CandidateLineOccursAt_exists_pieceLine
      source piece line occurs
    rw [← equal, equation588CandidateRawLineEquivOfPieceIso_pieceLine] at crosses
    rw [← equal]
    exact (equation588PieceLineToCandidateRaw_crosses_iff_isRoot
      source piece sourceLine).mpr
        (((pieceIso piece).isRootLine_iff sourceLine).mp
          ((equation588PieceLineToCandidateRaw_crosses_iff_isRoot
            target piece ((pieceIso piece).incidenceIso.lineEquiv sourceLine)).mp crosses))

theorem equation588Candidate_isRootLine_iff_of_pieceIso
    (line : (equation588CandidateRawIncidence source).Line) :
    (equation588CandidateLayerData source).IsRootLine line ↔
      (equation588CandidateLayerData target).IsRootLine
        (equation588CandidateRawLineEquivOfPieceIso
          source target pieceIso hcompatible line) := by
  rw [← LayerData.lineCrossesAt_top_iff_isRootLine,
    ← LayerData.lineCrossesAt_top_iff_isRootLine]
  exact equation588Candidate_lineCrossesAt_iff_of_pieceIso
    source target pieceIso hcompatible line _

theorem equation588Candidate_startLayer_of_pieceIso
    (line : (equation588CandidateRawIncidence source).Line) :
    (equation588CandidateLayerData source).startLayer line =
      (equation588CandidateLayerData target).startLayer
        (equation588CandidateRawLineEquivOfPieceIso
          source target pieceIso hcompatible line) := by
  let sourceData := equation588CandidateLayerData source
  let targetData := equation588CandidateLayerData target
  let targetLine := equation588CandidateRawLineEquivOfPieceIso
    source target pieceIso hcompatible line
  have sourceOccurs : sourceData.LineOccursAt line (sourceData.startLayer line) :=
    ⟨le_rfl, equation588CandidateFinishLayer_contains_startLayer source line⟩
  have targetOccurs : targetData.LineOccursAt targetLine (targetData.startLayer targetLine) :=
    ⟨le_rfl, equation588CandidateFinishLayer_contains_startLayer target targetLine⟩
  have targetLe := ((equation588Candidate_lineOccursAt_iff_of_pieceIso
    source target pieceIso hcompatible line (sourceData.startLayer line)).mp sourceOccurs).1
  have sourceLe := ((equation588Candidate_lineOccursAt_iff_of_pieceIso
    source target pieceIso hcompatible line
      (targetData.startLayer targetLine)).mpr targetOccurs).1
  exact Subtype.ext (Nat.le_antisymm sourceLe targetLe)

/-- Exact finish transport distinguishes the root sentinel and compares
physical endpoints through actual occurring witnesses, not aggregate counts. -/
theorem equation588Candidate_finishLayer_of_pieceIso
    (line : (equation588CandidateRawIncidence source).Line) :
    (equation588CandidateLayerData source).finishLayer line =
      (equation588CandidateLayerData target).finishLayer
        (equation588CandidateRawLineEquivOfPieceIso
          source target pieceIso hcompatible line) := by
  let sourceData := equation588CandidateLayerData source
  let targetData := equation588CandidateLayerData target
  let targetLine := equation588CandidateRawLineEquivOfPieceIso
    source target pieceIso hcompatible line
  have rootIff := equation588Candidate_isRootLine_iff_of_pieceIso
    source target pieceIso hcompatible line
  change sourceData.finishLayer line = .rootSentinel ↔
    targetData.finishLayer targetLine = .rootSentinel at rootIff
  change sourceData.finishLayer line = targetData.finishLayer targetLine
  cases sourceFinish : sourceData.finishLayer line with
  | rootSentinel => exact (rootIff.mp sourceFinish).symm
  | physical first =>
    cases targetFinish : targetData.finishLayer targetLine with
    | rootSentinel =>
      have impossible := rootIff.mpr targetFinish
      rw [sourceFinish] at impossible
      cases impossible
    | physical last =>
      have sourceCoverage := equation588CandidateFinishLayer_contains_startLayer source line
      change (sourceData.finishLayer line).Contains (sourceData.startLayer line)
        at sourceCoverage
      rw [sourceFinish] at sourceCoverage
      have targetCoverage := equation588CandidateFinishLayer_contains_startLayer
        target targetLine
      change (targetData.finishLayer targetLine).Contains (targetData.startLayer targetLine)
        at targetCoverage
      rw [targetFinish] at targetCoverage
      have sourceOccurs : sourceData.LineOccursAt line first := by
        refine ⟨sourceCoverage, ?_⟩
        rw [sourceFinish]
        exact le_rfl
      have targetOccurs : targetData.LineOccursAt targetLine last := by
        refine ⟨targetCoverage, ?_⟩
        rw [targetFinish]
        exact le_rfl
      have firstLe := ((equation588Candidate_lineOccursAt_iff_of_pieceIso
        source target pieceIso hcompatible line first).mp sourceOccurs).2
      change (targetData.finishLayer targetLine).Contains first at firstLe
      rw [targetFinish] at firstLe
      have lastLe := ((equation588Candidate_lineOccursAt_iff_of_pieceIso
        source target pieceIso hcompatible line last).mpr targetOccurs).2
      change (sourceData.finishLayer line).Contains last at lastLe
      rw [sourceFinish] at lastLe
      exact congrArg FinishLayer.physical (Subtype.ext (Nat.le_antisymm firstLe lastLe))

theorem equation588Candidate_finishLayer_exactCode_of_pieceIso
    (line : (equation588CandidateRawIncidence source).Line) :
    ((equation588CandidateLayerData source).finishLayer line).exactCode =
      ((equation588CandidateLayerData target).finishLayer
        (equation588CandidateRawLineEquivOfPieceIso
          source target pieceIso hcompatible line)).exactCode :=
  congrArg FinishLayer.exactCode
    (equation588Candidate_finishLayer_of_pieceIso
      source target pieceIso hcompatible line)

end

end Boltzmann.HardSphere
