module

public import Boltzmann.HardSphere.Equation588CandidateCrossingRootEquiv
public import Boltzmann.HardSphere.ExactDefinition57Definition320Bridge
public import Boltzmann.HardSphere.Equation588CandidateLayerIncidenceEquiv

/-!
# Definition 3.20(1b) for the equation-(5.88) candidate

Source: Definition 3.20(1b), printed pages 31--32, and the correspondence
of source-piece conditions with the merged layers following equation (5.88),
printed pages 57--58, in the locked arXiv:2408.07818v3 paper.

Every source piece satisfies both line-to-root and component-to-root
requirements by the existing exact Definition 5.7/3.20 bridge.  Explicit
occurring-line, crossing-line, atom-bond component, and incidence transports
carry those requirements to each candidate layer.  An explicit index
representation bridge then quantifies over every physical candidate layer.
No inherited-label kernel, cluster transport, or additional condition on
the supplied sequence is required for this clause.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- Every exact equation-(5.87) source piece satisfies the complete corrected
Definition 3.20(1b) at its unique physical layer. -/
theorem equation588Piece_definition320ClauseBAt
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1) :
    (sequence.pieces piece).1.data.Definition320ClauseBAt
      (sequence.pieces piece).1.wellFormed
      (sequence.pieces piece).1.data.layers.bounds.top := by
  exact (definition57320ComponentsContainRoot_iff_clauseB
    (equation588Piece_singleLayerAt sequence piece)).mp
      (sequence.pieces piece).2.1.2.2.2.1

/-- A line crossing the unique source layer crosses the corresponding
candidate physical layer through the exact root/crossing equivalence. -/
theorem equation588PieceLine_mem_candidateCrossing_of_sourceCrossing
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (line : (sequence.pieces piece).1.data.incidence.Line)
    (hcrosses : line ∈ (sequence.pieces piece).1.data.layers.linesCrossingAt
      (sequence.pieces piece).1.data.layers.bounds.top) :
    equation588PieceLineToCandidateRaw sequence piece line ∈
      (equation588CandidateLayerData sequence).linesCrossingAt
        (equation588CandidatePieceLayer (ell := ell) piece) := by
  have hroot : (sequence.pieces piece).1.data.layers.IsRootLine line := by
    rw [(sequence.pieces piece).1.data.layers.linesCrossingAt_top_eq_rootLines,
      (sequence.pieces piece).1.data.layers.mem_rootLines] at hcrosses
    exact hcrosses
  exact (equation588RootLineEquivCandidateLinesCrossingAt
    sequence piece ⟨line, hroot⟩).2

/-- Explicit index representation bridge from selected source pieces to
the candidate's physical layer carrier. -/
def equation588PieceIndexEquivCandidateLayer :
    PositiveCumulantLayerIndex ell.1 ≃
      AtomLayer (equation588CandidateLayerBounds (ell := ell)) where
  toFun := equation588CandidatePieceLayer (ell := ell)
  invFun layer := ⟨layer.1, layer.2⟩
  left_inv piece := by rfl
  right_inv layer := by rfl

@[simp] theorem equation588PieceIndexEquivCandidateLayer_apply
    (piece : PositiveCumulantLayerIndex ell.1) :
    equation588PieceIndexEquivCandidateLayer piece =
      equation588CandidatePieceLayer (ell := ell) piece := rfl

/-- The complete corrected Definition 3.20(1b) holds at the candidate
physical layer of every selected source piece. -/
theorem equation588Candidate_definition320ClauseBAt_piece
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1) :
    (equation588CandidateMoleculeData sequence).Definition320ClauseBAt
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer (ell := ell) piece) := by
  have hsource := equation588Piece_definition320ClauseBAt sequence piece
  constructor
  · intro candidateLine hcandidateLine
    let sourceLine :=
      (equation588PieceLineEquivCandidateLinesOccurringAt
        sequence piece).symm ⟨candidateLine, hcandidateLine⟩
    have hsourceName :
        equation588PieceLineToCandidateRaw sequence piece sourceLine =
          candidateLine := by
      exact congrArg Subtype.val
        ((equation588PieceLineEquivCandidateLinesOccurringAt
          sequence piece).apply_symm_apply ⟨candidateLine, hcandidateLine⟩)
    have hsourceLine := definition57320_line_mem_top
      (equation588Piece_singleLayerAt sequence piece) sourceLine
    rcases hsource.1 sourceLine hsourceLine with hconnected | hcrosses
    · rcases hconnected with ⟨rootLine, hrootLine, hconnected⟩
      left
      refine ⟨equation588PieceLineToCandidateRaw sequence piece rootLine,
        equation588PieceLine_mem_candidateCrossing_of_sourceCrossing
          sequence piece rootLine hrootLine, ?_⟩
      rw [← hsourceName]
      exact (equation588LinesConnectedVia_iff
        sequence piece sourceLine rootLine).2 hconnected
    · right
      rw [← hsourceName]
      exact equation588PieceLine_mem_candidateCrossing_of_sourceCrossing
        sequence piece sourceLine hcrosses
  · intro candidateComponent
    let sourceComponent :=
      (equation588LayerComponentEquiv sequence piece).symm
        candidateComponent
    obtain ⟨rootLine, hrootLine, hmeets⟩ := hsource.2 sourceComponent
    refine ⟨equation588PieceLineToCandidateRaw sequence piece rootLine,
      equation588PieceLine_mem_candidateCrossing_of_sourceCrossing
        sequence piece rootLine hrootLine, ?_⟩
    have hcandidateMeets := (equation588LineMeetsLayerComponent_iff
      sequence piece sourceComponent rootLine).2 hmeets
    simpa only [sourceComponent, Equiv.apply_symm_apply] using hcandidateMeets

/-- Every candidate physical layer satisfies both quantified requirements
of corrected Definition 3.20(1b), with no extra label-kernel or cluster
transport assumptions. -/
theorem equation588Candidate_definition320ClauseBAt
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (layer : AtomLayer (equation588CandidateLayerBounds (ell := ell))) :
    (equation588CandidateMoleculeData sequence).Definition320ClauseBAt
      (equation588CandidateMoleculeData_wellFormed sequence) layer := by
  obtain ⟨piece, hpiece⟩ :=
    (equation588PieceIndexEquivCandidateLayer (ell := ell)).surjective layer
  rw [← hpiece]
  exact equation588Candidate_definition320ClauseBAt_piece sequence piece

end

end Boltzmann.HardSphere
