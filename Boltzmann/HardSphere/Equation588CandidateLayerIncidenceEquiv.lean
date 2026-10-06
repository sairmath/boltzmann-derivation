module

public import Boltzmann.HardSphere.Equation588CandidateLayerComponentEquiv

/-!
# Exact layer incidence for the equation-(5.88) candidate

Source: Definition 3.19 and clause (1b) of Definition 3.20, printed pages
31--32, and the layer gluing preceding equation (5.88), printed pages 57--58,
in the locked arXiv:2408.07818v3 paper.

The encoded atom lies on the encoded line exactly when the source atom lies
on the source line.  The reverse proof decodes the actual candidate port,
recovers its dependent piece tag from its atom, and reflects its line owner
through fixed-piece injectivity.  The explicit layer-atom and component
bridges then transport both line connectivity and component intersection.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- The encoded atom/line incidence is exactly the literal source incidence. -/
theorem equation588CandidateRaw_atomOnLine_encoded_iff
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (atom : (sequence.pieces piece).1.data.incidence.Atom)
    (line : (sequence.pieces piece).1.data.incidence.Line) :
    (equation588CandidateRawIncidence sequence).AtomOnLine
        (equation588CandidateRawAtom piece atom)
        (equation588PieceLineToCandidateRaw sequence piece line) ↔
      (sequence.pieces piece).1.data.incidence.AtomOnLine atom line := by
  constructor
  · rintro ⟨rawPort, rawAtomEqual, rawOwnerEqual⟩
    obtain ⟨⟨sourcePiece, sourcePort⟩, rfl⟩ :=
      (equation588TaggedPortEquivIdentity sequence).surjective rawPort
    change (equation588CandidateRawIncidence sequence).portAtom
      (equation588CandidateRawPort sourcePiece sourcePort) =
      equation588CandidateRawAtom piece atom at rawAtomEqual
    rw [equation588CandidateRawPort_atom] at rawAtomEqual
    have taggedAtomEqual :=
      (equation588TaggedAtomEquivIdentity sequence).injective rawAtomEqual
    have sourcePieceEqual := congrArg Sigma.fst taggedAtomEqual
    dsimp at sourcePieceEqual
    subst sourcePiece
    have sourceAtomEqual :
        (sequence.pieces piece).1.data.incidence.portAtom sourcePort = atom := by
      exact eq_of_heq (Sigma.mk.inj_iff.mp taggedAtomEqual).2
    refine ⟨sourcePort, sourceAtomEqual, ?_⟩
    apply equation588PieceLineToCandidateRaw_injective sequence piece
    change (equation588CandidateRawIncidence sequence).lineOfEdge
      ((equation588CandidateRawIncidence sequence).portEdge
        (equation588CandidateRawPort piece sourcePort)) =
      equation588PieceLineToCandidateRaw sequence piece line at rawOwnerEqual
    rw [equation588CandidateRawPort_edge,
      equation588CandidateRawPortTargetEdge_owner] at rawOwnerEqual
    exact rawOwnerEqual
  · rintro ⟨port, portAtomEqual, portOwnerEqual⟩
    refine ⟨equation588CandidateRawPort piece port, ?_, ?_⟩
    · rw [equation588CandidateRawPort_atom, portAtomEqual]
    · rw [equation588CandidateRawPort_edge,
        equation588CandidateRawPortTargetEdge_owner, portOwnerEqual]
      rfl

/-- The two encoded lines are connected through the candidate layer exactly
when their source lines are connected through the source top layer. -/
theorem equation588LinesConnectedVia_iff
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (first second : (sequence.pieces piece).1.data.incidence.Line) :
    (equation588CandidateRawIncidence sequence).LinesConnectedVia
        ((equation588CandidateLayerData sequence).atomsAt
          (equation588CandidatePieceLayer (ell := ell) piece))
        (equation588PieceLineToCandidateRaw sequence piece first)
        (equation588PieceLineToCandidateRaw sequence piece second) ↔
      (sequence.pieces piece).1.data.incidence.LinesConnectedVia
        ((sequence.pieces piece).1.data.layers.atomsAt
          (sequence.pieces piece).1.data.layers.bounds.top) first second := by
  constructor
  · rintro ⟨firstAtom, secondAtom, hfirst, hsecond,
      firstOnLine, secondOnLine, sameComponent⟩
    let sourceFirst := (equation588PieceLayerAtomEquiv sequence piece).symm
      ⟨firstAtom, hfirst⟩
    let sourceSecond := (equation588PieceLayerAtomEquiv sequence piece).symm
      ⟨secondAtom, hsecond⟩
    have firstName : equation588CandidateRawAtom piece sourceFirst.1 =
        firstAtom := congrArg Subtype.val
      ((equation588PieceLayerAtomEquiv sequence piece).apply_symm_apply
        ⟨firstAtom, hfirst⟩)
    have secondName : equation588CandidateRawAtom piece sourceSecond.1 =
        secondAtom := congrArg Subtype.val
      ((equation588PieceLayerAtomEquiv sequence piece).apply_symm_apply
        ⟨secondAtom, hsecond⟩)
    refine ⟨sourceFirst.1, sourceSecond.1, sourceFirst.2, sourceSecond.2,
      ?_, ?_, ?_⟩
    · apply (equation588CandidateRaw_atomOnLine_encoded_iff
        sequence piece sourceFirst.1 first).1
      rwa [firstName]
    · apply (equation588CandidateRaw_atomOnLine_encoded_iff
        sequence piece sourceSecond.1 second).1
      rwa [secondName]
    · exact equation588SameBondComponentWithin_ofCandidate
        sequence piece _ _ sameComponent
  · rintro ⟨firstAtom, secondAtom, hfirst, hsecond,
      firstOnLine, secondOnLine, sameComponent⟩
    let candidateFirst := equation588PieceLayerAtomEquiv sequence piece
      ⟨firstAtom, hfirst⟩
    let candidateSecond := equation588PieceLayerAtomEquiv sequence piece
      ⟨secondAtom, hsecond⟩
    refine ⟨candidateFirst.1, candidateSecond.1,
      candidateFirst.2, candidateSecond.2, ?_, ?_, ?_⟩
    · exact (equation588CandidateRaw_atomOnLine_encoded_iff
        sequence piece firstAtom first).2 firstOnLine
    · exact (equation588CandidateRaw_atomOnLine_encoded_iff
        sequence piece secondAtom second).2 secondOnLine
    · exact equation588SameBondComponentWithin_toCandidate
        sequence piece _ _ sameComponent

/-- The encoded line meets the mapped atom-bond component exactly when the
source line meets the original component. -/
theorem equation588LineMeetsLayerComponent_iff
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (component : (sequence.pieces piece).1.data.LayerComponent
      (sequence.pieces piece).1.data.layers.bounds.top)
    (line : (sequence.pieces piece).1.data.incidence.Line) :
    (equation588CandidateMoleculeData sequence).LineMeetsLayerComponent
        (equation588CandidatePieceLayer (ell := ell) piece)
        (equation588LayerComponentEquiv sequence piece component)
        (equation588PieceLineToCandidateRaw sequence piece line) ↔
      (sequence.pieces piece).1.data.LineMeetsLayerComponent
        (sequence.pieces piece).1.data.layers.bounds.top component line := by
  constructor
  · rintro ⟨atom, ⟨hatom, componentEqual⟩, onLine⟩
    let sourceAtom := (equation588PieceLayerAtomEquiv sequence piece).symm
      ⟨atom, hatom⟩
    have atomName : equation588PieceLayerAtomEquiv sequence piece
        sourceAtom = ⟨atom, hatom⟩ :=
      (equation588PieceLayerAtomEquiv sequence piece).apply_symm_apply _
    refine ⟨sourceAtom.1, ⟨sourceAtom.2, ?_⟩, ?_⟩
    · apply (equation588LayerComponentEquiv sequence piece).injective
      rw [equation588LayerComponentEquiv_atomBondComponent, atomName]
      exact componentEqual
    · apply (equation588CandidateRaw_atomOnLine_encoded_iff
        sequence piece sourceAtom.1 line).1
      have atomNameValue := congrArg Subtype.val atomName
      change equation588CandidateRawAtom piece sourceAtom.1 = atom at atomNameValue
      rwa [atomNameValue]
  · rintro ⟨atom, ⟨hatom, componentEqual⟩, onLine⟩
    let candidateAtom := equation588PieceLayerAtomEquiv sequence piece
      ⟨atom, hatom⟩
    refine ⟨candidateAtom.1, ⟨candidateAtom.2, ?_⟩, ?_⟩
    · exact congrArg (equation588LayerComponentEquiv sequence piece)
        componentEqual
    · exact (equation588CandidateRaw_atomOnLine_encoded_iff
        sequence piece atom line).2 onLine

end

end Boltzmann.HardSphere
