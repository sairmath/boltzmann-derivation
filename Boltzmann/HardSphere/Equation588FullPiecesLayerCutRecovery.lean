module

public import Boltzmann.HardSphere.Equation588CandidateLayerCutQualification
public import Boltzmann.HardSphere.Equation588ExactRegularIndexDatum

/-!
# Layer-cut recovery of full pieces in equation (5.88)

Locked source: arXiv:2408.07818v3, Definition 3.2, printed page 26;
Definition 5.7(3), printed pages 40-42; the merge before equation (5.88),
printed pages 57-58; Definition 8.1(3), printed pages 67-68.

The ordinary cut of the glued candidate returns a free end at every consumed
endpoint.  So the cut recovers a selected piece only when every endpoint that
piece contributes to a compression bond was free already, and
`Equation588FixedEndQualifiedCounterexample.lean` exhibits a piece with a
consumed fixed end where recovery fails.

Every molecule of a Section-5 family is full (Definition 3.2; fixed ends
first arise from cutting in Section 7).  This module proves that a consumed
endpoint is always a nonempty end, so on a full piece it is free, and
concludes that the layer cut of the candidate represents each full piece's
Definition-5.11 class with no consumed-end premise.  An index datum whose
pieces are full is recorded as `Equation588ExactRegularFullIndexDatum`.

Not claimed: equation (5.88) as a summation identity, or that the candidate
map is a bijection onto the layer-`ℓ` family.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true


namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- The top end of a nonempty occurrence is not an empty end. -/
theorem equation588PushoutLineOccurrenceTopEdge_form_ne_emptyEnd
    {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {owner : Equation588PushoutLine sequence}
    (occurrence : Equation588PushoutLineOccurrence sequence owner)
    (nonempty : ¬ Equation588PushoutLineOccurrenceIsEmpty occurrence) :
    equation588TaggedEdgeForm sequence
      (equation588PushoutLineOccurrenceTopEdge occurrence) ≠ .emptyEnd := by
  intro he
  apply nonempty
  apply equation588PushoutLineOccurrence_empty_of_topEdge_eq_bottomEdge
  exact Sigma.ext rfl (heq_of_eq
    ((sequence.pieces occurrence.1.1).1.wellFormed.lineEndWellFormed.topEndOf_eq_bottomEndOf_of_emptyEnd
      occurrence.1.2 he))

/-- A consumed endpoint is a nonempty end: it is the top end of the lower
nonempty occurrence or the bottom end of the upper nonempty occurrence of a
compression bond. -/
theorem equation588TaggedEdgeForm_nonemptyEnd_of_consumed
    {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (edge : Equation588TaggedEdge sequence)
    (consumed : Equation588TaggedEdgeConsumed edge) :
    ∃ status : EndStatus,
      equation588TaggedEdgeForm sequence edge = .nonemptyEnd status := by
  obtain ⟨bond, role, rfl⟩ := consumed
  cases role with
  | leftTop =>
      have hne := equation588PushoutLineOccurrenceTopEdge_form_ne_emptyEnd
        (equation588GlobalCompressionBondRun bond).lower
        (equation588GlobalCompressionBondRun bond).lower_nonempty
      have hend : ((sequence.pieces
          (equation588GlobalCompressionBondRun bond).lower.1.1).1.wellFormed.lineEndWellFormed.topEndOf
            (equation588GlobalCompressionBondRun bond).lower.1.2).1 ∈
          (sequence.pieces
            (equation588GlobalCompressionBondRun bond).lower.1.1).1.data.incidence.topEndEdges :=
        ((sequence.pieces
          (equation588GlobalCompressionBondRun bond).lower.1.1).1.wellFormed.lineEndWellFormed.topEndOf
            (equation588GlobalCompressionBondRun bond).lower.1.2).2
      rcases (RawIncidence.mem_endEdges _ _).1
          ((RawIncidence.mem_topEndEdges _ _).1 hend).1 with h | h | h
      · exact ⟨.free, h⟩
      · exact ⟨.fixed, h⟩
      · exact absurd h hne
  | rightBottom =>
      have hne : ¬ Equation588PushoutLineOccurrenceIsEmpty
          (equation588GlobalCompressionBondRun bond).upper :=
        (equation588GlobalCompressionBondRun bond).upper_nonempty
      have hend : ((sequence.pieces
          (equation588GlobalCompressionBondRun bond).upper.1.1).1.wellFormed.lineEndWellFormed.bottomEndOf
            (equation588GlobalCompressionBondRun bond).upper.1.2).1 ∈
          (sequence.pieces
            (equation588GlobalCompressionBondRun bond).upper.1.1).1.data.incidence.bottomEndEdges :=
        ((sequence.pieces
          (equation588GlobalCompressionBondRun bond).upper.1.1).1.wellFormed.lineEndWellFormed.bottomEndOf
            (equation588GlobalCompressionBondRun bond).upper.1.2).2
      rcases (RawIncidence.mem_endEdges _ _).1
          ((RawIncidence.mem_bottomEndEdges _ _).1 hend).1 with h | h | h
      · exact ⟨.free, h⟩
      · exact ⟨.fixed, h⟩
      · exact absurd h hne

/-- **On a full piece every consumed endpoint is free.**  This is the
consumed-end premise of the layer-cut recovery theorems, discharged by
Definition 3.2. -/
theorem equation588TaggedEdgeConsumed_free_of_isFull
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (hfull : (sequence.pieces piece).1.data.IsFull) :
    ∀ edge : (sequence.pieces piece).1.data.incidence.Edge,
      Equation588TaggedEdgeConsumed (sequence := sequence) ⟨piece, edge⟩ →
        (sequence.pieces piece).1.data.incidence.edgeForm edge =
          .nonemptyEnd .free := by
  intro edge consumed
  obtain ⟨status, hstatus⟩ :=
    equation588TaggedEdgeForm_nonemptyEnd_of_consumed ⟨piece, edge⟩ consumed
  cases status with
  | free => exact hstatus
  | fixed =>
      exact absurd hstatus
        ((RawIncidence.isFull_iff_no_fixedEnd _).1 hfull edge)

/-- The layer cut of the candidate at a full piece is a regular representative
at the piece's root set. -/
theorem equation588CandidateLayerCut_exactIsFRepresentative_of_isFull
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (hfull : (sequence.pieces piece).1.data.IsFull)
    (hkernel : Equation588InheritedLabelKernelExact sequence) :
    Definition57ExactIsFRepresentativeAtRoot
      (parameters.definition57ParametersAt (equation587AmbientPositiveLayer ell piece))
      piece.1 (sequence.roots (equation587CurrentRootIndex piece))
      ((equation588CandidateLabeledMolecule sequence hkernel).layerCut
        (equation588CandidatePieceLayer piece)) :=
  equation588CandidateLayerCut_exactIsFRepresentative_of_consumedFree
    sequence piece (equation588TaggedEdgeConsumed_free_of_isFull sequence piece hfull)
    hkernel

/-- The layer cut of the candidate at a full piece, as a member of the
displayed root carrier. -/
def equation588CandidateLayerCutExactFAtRootOfIsFull
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (hfull : (sequence.pieces piece).1.data.IsFull)
    (hkernel : Equation588InheritedLabelKernelExact sequence) :
    Definition57ExactFAtRoot
      (parameters.definition57ParametersAt (equation587AmbientPositiveLayer ell piece))
      piece.1 (sequence.roots (equation587CurrentRootIndex piece)) :=
  equation588CandidateLayerCutExactFAtRootOfConsumedFree
    sequence piece (equation588TaggedEdgeConsumed_free_of_isFull sequence piece hfull)
    hkernel

/-- **The layer cut recovers the class of a full piece.**  No consumed-end
premise remains. -/
theorem equation588CandidateLayerCut_pieceClass_of_isFull
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (hfull : (sequence.pieces piece).1.data.IsFull)
    (hkernel : Equation588InheritedLabelKernelExact sequence) :
    definition511FAtRootClass
      (parameters.definition57ParametersAt (equation587AmbientPositiveLayer ell piece))
      piece.1 (sequence.roots (equation587CurrentRootIndex piece))
      (equation588CandidateLayerCutExactFAtRootOfIsFull sequence piece hfull hkernel) =
      sequence.pieceClass piece :=
  equation588CandidateLayerCut_pieceClass_of_consumedFree
    sequence piece (equation588TaggedEdgeConsumed_free_of_isFull sequence piece hfull)
    hkernel

/-! ## Index data with full pieces -/

/-- An equation-(5.87) index datum whose pieces are full molecules, as every
member of a Section-5 family is (Definition 3.2). -/
structure Equation588ExactRegularFullIndexDatum
    (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (H : Finset ℕ)
    extends Equation588ExactRegularIndexDatum parameters ell H where
  /-- Definition 3.2: no piece has a fixed end. -/
  pieces_isFull : ∀ piece : PositiveCumulantLayerIndex ell.1,
    (pieces piece).1.data.IsFull

namespace Equation588ExactRegularFullIndexDatum

variable (datum : Equation588ExactRegularFullIndexDatum parameters ell H)

/-- The layer cut of the candidate at each piece, in the piece's root
carrier. -/
def layerCutExactFAtRoot (piece : PositiveCumulantLayerIndex ell.1) :
    Definition57ExactFAtRoot
      (parameters.definition57ParametersAt (equation587AmbientPositiveLayer ell piece))
      piece.1 (datum.roots (equation587CurrentRootIndex piece)) :=
  equation588CandidateLayerCutExactFAtRootOfIsFull datum.sequence piece
    (datum.pieces_isFull piece) datum.labelKernel

/-- **Every piece class of a full index datum is recovered from its
candidate by the layer cut.** -/
theorem layerCut_pieceClass (piece : PositiveCumulantLayerIndex ell.1) :
    definition511FAtRootClass
      (parameters.definition57ParametersAt (equation587AmbientPositiveLayer ell piece))
      piece.1 (datum.roots (equation587CurrentRootIndex piece))
      (datum.layerCutExactFAtRoot piece) =
      datum.sequence.pieceClass piece :=
  equation588CandidateLayerCut_pieceClass_of_isFull datum.sequence piece
    (datum.pieces_isFull piece) datum.labelKernel

end Equation588ExactRegularFullIndexDatum

end

end Boltzmann.HardSphere
