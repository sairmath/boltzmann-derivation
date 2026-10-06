module

public import Boltzmann.HardSphere.Equation588CandidateOccurringLineEquiv
public import Boltzmann.HardSphere.Equation588CandidateAtomLayerEquiv

/-!
# Exact layer connectivity for the equation-(5.88) candidate

Source: Definitions 3.18--3.20, printed pages 31--32, and the gluing
construction preceding equation (5.88), printed pages 57--58, in the locked
arXiv:2408.07818v3 paper.

At one fixed source piece, candidate parent adjacency is exactly source
parent adjacency: a compression bond between different pieces cannot join
two atoms in this fixed layer.  The explicit layer-atom equivalence then
transports bond connectivity in both directions and descends to an explicit
atom-bond component equivalence, with its component-of-atom naming law.

These are the atom components used by Definition 3.20(1b).  The separate
edge/line cluster carriers, skeleton graphs, forest conditions, and complete
representative predicate are not asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

theorem equation588CandidateRaw_parent_encoded_iff
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (parent child : (sequence.pieces piece).1.data.incidence.Atom) :
    (equation588CandidateRawIncidence sequence).Parent
        (equation588CandidateRawAtom piece parent)
        (equation588CandidateRawAtom piece child) ↔
      (sequence.pieces piece).1.data.incidence.Parent parent child := by
  constructor
  · intro candidateParent
    have mapped := equation588CandidateRaw_parent_mapsToLex
      sequence candidateParent
    rw [equation588CandidateRawAtomPSigma_source,
      equation588CandidateRawAtomPSigma_source] at mapped
    cases mapped with
    | left _ _ pieceStep =>
        exact False.elim (Nat.lt_irrefl piece.1 pieceStep)
    | right _ sourceStep =>
        exact sourceStep
  · rintro ⟨edge, parentVia⟩
    obtain ⟨bottomPort, _topPort, _bottomAtom, _bottomSide,
        _bottomEdge, _topAtom, _topSide, _topEdge, rawParentVia⟩ :=
      equation588CandidateRaw_exists_parentVia_of_local piece parentVia
    exact ⟨equation588CandidateRawPortTargetEdge piece bottomPort,
      rawParentVia⟩

theorem equation588CandidateRaw_bondAdjacent_encoded_iff
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (first second : (sequence.pieces piece).1.data.incidence.Atom) :
    (equation588CandidateRawIncidence sequence).BondAdjacent
        (equation588CandidateRawAtom piece first)
        (equation588CandidateRawAtom piece second) ↔
      (sequence.pieces piece).1.data.incidence.BondAdjacent first second := by
  exact or_congr
    (equation588CandidateRaw_parent_encoded_iff
      sequence piece first second)
    (equation588CandidateRaw_parent_encoded_iff
      sequence piece second first)

theorem equation588PieceAtom_mem_topLayer
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (atom : (sequence.pieces piece).1.data.incidence.Atom) :
    atom ∈ (sequence.pieces piece).1.data.layers.atomsAt
      (sequence.pieces piece).1.data.layers.bounds.top := by
  rw [LayerData.mem_atomsAt]
  apply Subtype.ext
  rcases equation588Piece_singleLayerAt sequence piece with
    ⟨hlowerEq, hupperEq⟩
  have hbounds :
      (sequence.pieces piece).1.data.layers.bounds.ellLo =
        (sequence.pieces piece).1.data.layers.bounds.ellHi :=
    hlowerEq.trans hupperEq.symm
  have hlower := AtomLayer.lower_le
    ((sequence.pieces piece).1.data.layers.atomLayer atom)
  have hupper := AtomLayer.le_upper
    ((sequence.pieces piece).1.data.layers.atomLayer atom)
  change ((sequence.pieces piece).1.data.layers.atomLayer atom).1 =
    (sequence.pieces piece).1.data.layers.bounds.ellHi
  omega

/-- Exact atom carrier bridge between the source piece's unique
physical layer and the corresponding candidate physical layer. -/
def equation588PieceLayerAtomEquiv
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1) :
    (sequence.pieces piece).1.data.incidence.AtomIn
        ((sequence.pieces piece).1.data.layers.atomsAt
          (sequence.pieces piece).1.data.layers.bounds.top) ≃
      (equation588CandidateRawIncidence sequence).AtomIn
        ((equation588CandidateLayerData sequence).atomsAt
          (equation588CandidatePieceLayer (ell := ell) piece)) where
  toFun atom := equation588PieceAtomEquivCandidateAtomsAt
    sequence piece atom.1
  invFun atom :=
    ⟨(equation588PieceAtomEquivCandidateAtomsAt
      sequence piece).symm atom,
      equation588PieceAtom_mem_topLayer sequence piece _⟩
  left_inv atom := by
    apply Subtype.ext
    exact (equation588PieceAtomEquivCandidateAtomsAt
      sequence piece).left_inv atom.1
  right_inv atom :=
    (equation588PieceAtomEquivCandidateAtomsAt
      sequence piece).right_inv atom

@[simp] theorem equation588PieceLayerAtomEquiv_value
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (atom : (sequence.pieces piece).1.data.incidence.AtomIn
      ((sequence.pieces piece).1.data.layers.atomsAt
        (sequence.pieces piece).1.data.layers.bounds.top)) :
    (equation588PieceLayerAtomEquiv sequence piece atom).1 =
      equation588CandidateRawAtom piece atom.1 :=
  rfl

theorem equation588PieceLayerAtom_bondAdjacent_iff
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (first second : (sequence.pieces piece).1.data.incidence.AtomIn
      ((sequence.pieces piece).1.data.layers.atomsAt
        (sequence.pieces piece).1.data.layers.bounds.top)) :
    (equation588CandidateRawIncidence sequence).BondAdjacent
        (equation588PieceLayerAtomEquiv sequence piece first).1
        (equation588PieceLayerAtomEquiv sequence piece second).1 ↔
      (sequence.pieces piece).1.data.incidence.BondAdjacent
        first.1 second.1 := by
  exact equation588CandidateRaw_bondAdjacent_encoded_iff
    sequence piece first.1 second.1

theorem equation588SameBondComponentWithin_toCandidate
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (first second : (sequence.pieces piece).1.data.incidence.AtomIn
      ((sequence.pieces piece).1.data.layers.atomsAt
        (sequence.pieces piece).1.data.layers.bounds.top))
    (hsame :
      (sequence.pieces piece).1.data.incidence.SameBondComponentWithin
        ((sequence.pieces piece).1.data.layers.atomsAt
          (sequence.pieces piece).1.data.layers.bounds.top) first second) :
    (equation588CandidateRawIncidence sequence).SameBondComponentWithin
      ((equation588CandidateLayerData sequence).atomsAt
        (equation588CandidatePieceLayer (ell := ell) piece))
      (equation588PieceLayerAtomEquiv sequence piece first)
      (equation588PieceLayerAtomEquiv sequence piece second) := by
  induction hsame with
  | rel first second adjacent =>
      exact Relation.EqvGen.rel _ _
        ((equation588PieceLayerAtom_bondAdjacent_iff
          sequence piece first second).2 adjacent)
  | refl atom => exact Relation.EqvGen.refl _
  | symm first second _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans first second third _ _ ihFirst ihSecond =>
      exact Relation.EqvGen.trans _ _ _ ihFirst ihSecond

theorem equation588SameBondComponentWithin_ofCandidate
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (first second : (equation588CandidateRawIncidence sequence).AtomIn
      ((equation588CandidateLayerData sequence).atomsAt
        (equation588CandidatePieceLayer (ell := ell) piece)))
    (hsame :
      (equation588CandidateRawIncidence sequence).SameBondComponentWithin
        ((equation588CandidateLayerData sequence).atomsAt
          (equation588CandidatePieceLayer (ell := ell) piece)) first second) :
    (sequence.pieces piece).1.data.incidence.SameBondComponentWithin
      ((sequence.pieces piece).1.data.layers.atomsAt
        (sequence.pieces piece).1.data.layers.bounds.top)
      ((equation588PieceLayerAtomEquiv sequence piece).symm first)
      ((equation588PieceLayerAtomEquiv sequence piece).symm second) := by
  induction hsame with
  | rel first second adjacent =>
      refine Relation.EqvGen.rel _ _ ?_
      apply (equation588PieceLayerAtom_bondAdjacent_iff sequence piece
        ((equation588PieceLayerAtomEquiv sequence piece).symm first)
        ((equation588PieceLayerAtomEquiv sequence piece).symm second)).1
      have hfirst := congrArg Subtype.val
        ((equation588PieceLayerAtomEquiv sequence piece).apply_symm_apply
          first)
      have hsecond := congrArg Subtype.val
        ((equation588PieceLayerAtomEquiv sequence piece).apply_symm_apply
          second)
      rw [hfirst, hsecond]
      exact adjacent
  | refl atom => exact Relation.EqvGen.refl _
  | symm first second _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans first second third _ _ ihFirst ihSecond =>
      exact Relation.EqvGen.trans _ _ _ ihFirst ihSecond

theorem equation588SameBondComponentWithin_iff
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (first second : (sequence.pieces piece).1.data.incidence.AtomIn
      ((sequence.pieces piece).1.data.layers.atomsAt
        (sequence.pieces piece).1.data.layers.bounds.top)) :
    (equation588CandidateRawIncidence sequence).SameBondComponentWithin
        ((equation588CandidateLayerData sequence).atomsAt
          (equation588CandidatePieceLayer (ell := ell) piece))
        (equation588PieceLayerAtomEquiv sequence piece first)
        (equation588PieceLayerAtomEquiv sequence piece second) ↔
      (sequence.pieces piece).1.data.incidence.SameBondComponentWithin
        ((sequence.pieces piece).1.data.layers.atomsAt
          (sequence.pieces piece).1.data.layers.bounds.top) first second := by
  constructor
  · intro candidateSame
    have sourceSame := equation588SameBondComponentWithin_ofCandidate
      sequence piece _ _ candidateSame
    rwa [(equation588PieceLayerAtomEquiv
      sequence piece).symm_apply_apply,
      (equation588PieceLayerAtomEquiv
        sequence piece).symm_apply_apply] at sourceSame
  · exact equation588SameBondComponentWithin_toCandidate
      sequence piece first second

/-- Explicit quotient bridge between the atom-bond components
of a source piece and those of the corresponding candidate layer. -/
noncomputable def equation588LayerComponentEquiv
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1) :
    (sequence.pieces piece).1.data.LayerComponent
        (sequence.pieces piece).1.data.layers.bounds.top ≃
      (equation588CandidateMoleculeData sequence).LayerComponent
        (equation588CandidatePieceLayer (ell := ell) piece) :=
  Quotient.congr (equation588PieceLayerAtomEquiv sequence piece)
    fun first second =>
      (equation588SameBondComponentWithin_iff
        sequence piece first second).symm

@[simp] theorem equation588LayerComponentEquiv_atomBondComponent
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (atom : (sequence.pieces piece).1.data.incidence.AtomIn
      ((sequence.pieces piece).1.data.layers.atomsAt
        (sequence.pieces piece).1.data.layers.bounds.top)) :
    equation588LayerComponentEquiv sequence piece
        ((sequence.pieces piece).1.data.incidence.atomBondComponent
          ((sequence.pieces piece).1.data.layers.atomsAt
            (sequence.pieces piece).1.data.layers.bounds.top) atom) =
      (equation588CandidateRawIncidence sequence).atomBondComponent
        ((equation588CandidateLayerData sequence).atomsAt
          (equation588CandidatePieceLayer (ell := ell) piece))
        (equation588PieceLayerAtomEquiv sequence piece atom) :=
  rfl

end

end Boltzmann.HardSphere
