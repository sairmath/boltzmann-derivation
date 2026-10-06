module

public import Boltzmann.HardSphere.Equation588CandidateClauseB

/-!
# Exact root-set form of the candidate particle-cap conditions

Source: Definition 3.20(1a), printed pages 31--32, and the root-set
correspondence after equation (5.88), printed pages 57--58, in the locked
arXiv:2408.07818v3 paper.

An explicit equivalence sends each candidate crossing at a fixed piece to
that piece's literal prescribed root set.  Its label law uses the source
labeling; it asserts no unconditional global candidate labeling.  Crossing
cardinality and the complete family of particle-cap inequalities then
translate exactly to the source root-set cardinalities with the original
parameter A.  The source caps are not proved for an arbitrary sequence.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

def equation588CandidateCrossingEquivSourceRootSet
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1) :
    {line : (equation588CandidateRawIncidence sequence).Line //
      line ∈ (equation588CandidateLayerData sequence).linesCrossingAt
        (equation588CandidatePieceLayer (ell := ell) piece)} ≃
      {label // label ∈ sequence.roots (equation587CurrentRootIndex piece)} :=
  (equation588RootLineEquivCandidateLinesCrossingAt sequence piece).symm.trans
    ((LineLabeling.rootLineEquivRootLabelSet (sequence.pieces piece).1).trans
      (Equiv.subtypeEquiv (Equiv.refl ℕ) fun label => by
        change label ∈ (sequence.pieces piece).1.labels.rootLabelSet
            (sequence.pieces piece).1.data.layers ↔
          label ∈ sequence.roots (equation587CurrentRootIndex piece)
        rw [sequence.piece_rootLabelSet_eq piece]))

@[simp] theorem equation588CandidateCrossingEquivSourceRootSet_label
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (root : RootLine (sequence.pieces piece).1.data.layers) :
    (equation588CandidateCrossingEquivSourceRootSet sequence piece
        (equation588RootLineEquivCandidateLinesCrossingAt sequence piece root)).1 =
      (sequence.pieces piece).1.labels root.1 := by
  change (LineLabeling.rootLineEquivRootLabelSet (sequence.pieces piece).1
      ((equation588RootLineEquivCandidateLinesCrossingAt sequence piece).symm
        (equation588RootLineEquivCandidateLinesCrossingAt sequence piece root))).1 = _
  rw [Equiv.symm_apply_apply, LineLabeling.rootLineEquivRootLabelSet_apply_val]

theorem equation588Candidate_crossingCard_eq_sourceRootSetCard
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1) :
    ((equation588CandidateLayerData sequence).linesCrossingAt
        (equation588CandidatePieceLayer (ell := ell) piece)).card =
      (sequence.roots (equation587CurrentRootIndex piece)).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr
    (equation588CandidateCrossingEquivSourceRootSet sequence piece)

theorem equation588Candidate_particleCapAt_piece_iff
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1) :
    ((equation588CandidateMoleculeData sequence).layers.linesCrossingAt
        (equation588CandidatePieceLayer (ell := ell) piece)).card ≤
          (parameters.fParameters ell).particleCap
            (equation588CandidatePieceLayer (ell := ell) piece).1 ↔
      (sequence.roots (equation587CurrentRootIndex piece)).card ≤
        parameters.A piece.1 := by
  change ((equation588CandidateLayerData sequence).linesCrossingAt
      (equation588CandidatePieceLayer (ell := ell) piece)).card ≤
        parameters.A piece.1 ↔ _
  rw [equation588Candidate_crossingCard_eq_sourceRootSetCard]

theorem equation588Candidate_allParticleCaps_iff
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) :
    (∀ layer : AtomLayer (equation588CandidateLayerBounds (ell := ell)),
      ((equation588CandidateMoleculeData sequence).layers.linesCrossingAt layer).card ≤
        (parameters.fParameters ell).particleCap layer.1) ↔
      ∀ piece : PositiveCumulantLayerIndex ell.1,
        (sequence.roots (equation587CurrentRootIndex piece)).card ≤
          parameters.A piece.1 := by
  constructor
  · intro candidateCaps piece
    exact (equation588Candidate_particleCapAt_piece_iff sequence piece).1
      (candidateCaps (equation588CandidatePieceLayer (ell := ell) piece))
  · intro sourceCaps layer
    obtain ⟨piece, hpiece⟩ :=
      (equation588PieceIndexEquivCandidateLayer (ell := ell)).surjective layer
    rw [← hpiece]
    exact (equation588Candidate_particleCapAt_piece_iff sequence piece).2
      (sourceCaps piece)

end

end Boltzmann.HardSphere
