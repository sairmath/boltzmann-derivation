module

public import Boltzmann.HardSphere.Equation588CandidateAtomLayerEquiv
public import Boltzmann.HardSphere.Equation588CandidateMoleculeData
public import Boltzmann.HardSphere.Equation588CandidateSourceEdgeNodup
public import Boltzmann.HardSphere.Equation588CandidateOccurringLineEquiv
public import Boltzmann.Molecule.AllODeletionLayerParent

/-!
# Actual C-parent correspondence after deleting O-atoms from a structural splice

The original source piece and its occurrence in the global structural splice
have exactly corresponding O-serial paths within their physical layer. The
private carrier argument below is reused from the structural error splice.
The complete deletion sequences convert those actual paths to C-parent bonds.
Consumed fixed ends and exceptional terminals remain allowed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5PieceAllO
open Classical Boltzmann.Molecule
noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

private theorem equation588CandidateRaw_edgeAtAtomOnSide_iff_of_represents
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (atom : (sequence.pieces piece).1.data.incidence.Atom)
    (side : Side)
    (localEdge : (sequence.pieces piece).1.data.incidence.Edge)
    (rawEdge : (equation588CandidateRawIncidence sequence).Edge)
    (represents : Equation588CandidateRawEdgeRepresentsLocal piece localEdge rawEdge) :
    (equation588CandidateRawIncidence sequence).EdgeAtAtomOnSide
        (equation588CandidateRawAtom piece atom) side rawEdge ↔
      (sequence.pieces piece).1.data.incidence.EdgeAtAtomOnSide atom side localEdge := by
  rcases represents with ⟨representingPort, representingEdge, representingTarget⟩
  rw [(equation588CandidateRawIncidence sequence).edgeAtAtomOnSide_iff,
    (sequence.pieces piece).1.data.incidence.edgeAtAtomOnSide_iff]
  constructor
  · rintro ⟨rawPort, rawAtomEqual, rawSideEqual, rawEdgeEqual⟩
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
        (sequence.pieces piece).1.data.incidence.portAtom sourcePort = atom :=
      eq_of_heq (Sigma.mk.inj_iff.mp taggedAtomEqual).2
    change (equation588CandidateRawIncidence sequence).portSide
      (equation588CandidateRawPort piece sourcePort) = side at rawSideEqual
    rw [equation588CandidateRawPort_side] at rawSideEqual
    change (equation588CandidateRawIncidence sequence).portEdge
      (equation588CandidateRawPort piece sourcePort) = rawEdge at rawEdgeEqual
    rw [equation588CandidateRawPort_edge] at rawEdgeEqual
    refine ⟨sourcePort, sourceAtomEqual, rawSideEqual, ?_⟩
    have portEdgesEqual :=
      (equation588CandidateRawPortTargetEdge_eq_iff_localPortEdge_eq
        piece sourcePort representingPort).mp
        (rawEdgeEqual.trans representingTarget)
    exact portEdgesEqual.trans representingEdge
  · rintro ⟨sourcePort, sourceAtomEqual, sourceSideEqual, sourceEdgeEqual⟩
    refine ⟨equation588CandidateRawPort piece sourcePort, ?_, ?_, ?_⟩
    · rw [equation588CandidateRawPort_atom, sourceAtomEqual]
    · rw [equation588CandidateRawPort_side, sourceSideEqual]
    · rw [equation588CandidateRawPort_edge]
      have portTargetsEqual :=
        (equation588CandidateRawPortTargetEdge_eq_iff_localPortEdge_eq
          piece sourcePort representingPort).mpr
          (sourceEdgeEqual.trans representingEdge.symm)
      exact portTargetsEqual.trans representingTarget.symm

private theorem equation588CandidateRaw_lineOwner_of_represents
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (localEdge : (sequence.pieces piece).1.data.incidence.Edge)
    (rawEdge : (equation588CandidateRawIncidence sequence).Edge)
    (represents : Equation588CandidateRawEdgeRepresentsLocal piece localEdge rawEdge) :
    (equation588CandidateRawIncidence sequence).lineOfEdge rawEdge =
      equation588PieceLineToCandidateRaw sequence piece
        ((sequence.pieces piece).1.data.incidence.lineOfEdge localEdge) := by
  change ∃ port : (sequence.pieces piece).1.data.incidence.Port,
    (sequence.pieces piece).1.data.incidence.portEdge port = localEdge ∧
      rawEdge = equation588CandidateRawPortTargetEdge piece port at represents
  rcases represents with ⟨port, portEdge, rawTarget⟩
  rw [rawTarget, equation588CandidateRawPortTargetEdge_owner, portEdge]
  rfl

private theorem equation588CandidateRaw_serialAt_iff_of_represents
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (atom : (sequence.pieces piece).1.data.incidence.Atom)
    (first second : (sequence.pieces piece).1.data.incidence.Edge)
    (rawFirst rawSecond : (equation588CandidateRawIncidence sequence).Edge)
    (firstRep : Equation588CandidateRawEdgeRepresentsLocal piece first rawFirst)
    (secondRep : Equation588CandidateRawEdgeRepresentsLocal piece second rawSecond) :
    (equation588CandidateRawIncidence sequence).SerialAt
        (equation588CandidateRawAtom piece atom) rawFirst rawSecond ↔
      (sequence.pieces piece).1.data.incidence.SerialAt atom first second := by
  unfold RawIncidence.SerialAt
  rw [equation588CandidateRaw_edgeAtAtomOnSide_iff_of_represents
      sequence piece atom .bottom first rawFirst firstRep,
    equation588CandidateRaw_edgeAtAtomOnSide_iff_of_represents
      sequence piece atom .top second rawSecond secondRep,
    equation588CandidateRaw_lineOwner_of_represents
      sequence piece first rawFirst firstRep,
    equation588CandidateRaw_lineOwner_of_represents
      sequence piece second rawSecond secondRep]
  rw [(equation588PieceLineToCandidateRaw_injective sequence piece).eq_iff]

private theorem equation588CandidateLayerOSerialAdjacent_iff_of_represents
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (first second : (sequence.pieces piece).1.data.incidence.Edge)
    (rawFirst rawSecond : (equation588CandidateRawIncidence sequence).Edge)
    (firstRep : Equation588CandidateRawEdgeRepresentsLocal piece first rawFirst)
    (secondRep : Equation588CandidateRawEdgeRepresentsLocal piece second rawSecond) :
    (equation588CandidateMoleculeData sequence).LayerOSerialAdjacent
        (equation588CandidatePieceLayer (ell := ell) piece) rawFirst rawSecond ↔
      (sequence.pieces piece).1.data.incidence.OSerialAdjacent first second := by
  constructor
  · rintro ⟨rawAtom, layerEqual, kindEqual, serial⟩
    obtain ⟨atom, atomEqual⟩ :=
      (equation588PieceAtomEquivCandidateAtomsAt sequence piece).surjective
        ⟨rawAtom, (LayerData.mem_atomsAt _ _ _).mpr layerEqual⟩
    have atomName : equation588CandidateRawAtom piece atom = rawAtom :=
      congrArg Subtype.val atomEqual
    have sourceKind : (sequence.pieces piece).1.data.incidence.atomKind atom = .O := by
      have naming := equation588CandidateRawIncidence_atomKind_naming sequence ⟨piece, atom⟩
      change (equation588CandidateRawIncidence sequence).atomKind
        (equation588CandidateRawAtom piece atom) = _ at naming
      rw [atomName] at naming
      exact naming.symm.trans kindEqual
    rw [← atomName] at serial
    rcases serial with forward | backward
    · exact Or.inl ⟨atom, sourceKind,
        (equation588CandidateRaw_serialAt_iff_of_represents
          sequence piece atom first second rawFirst rawSecond firstRep secondRep).mp forward⟩
    · exact Or.inr ⟨atom, sourceKind,
        (equation588CandidateRaw_serialAt_iff_of_represents
          sequence piece atom second first rawSecond rawFirst secondRep firstRep).mp backward⟩
  · rintro (⟨atom, kind, serial⟩ | ⟨atom, kind, serial⟩)
    · refine ⟨equation588CandidateRawAtom piece atom,
        equation588PieceAtomEquivCandidateAtomsAt_layer sequence piece atom, ?_, Or.inl ?_⟩
      · exact (equation588CandidateRawIncidence_atomKind_naming
          sequence ⟨piece, atom⟩).trans kind
      · exact (equation588CandidateRaw_serialAt_iff_of_represents
          sequence piece atom first second rawFirst rawSecond firstRep secondRep).mpr serial
    · refine ⟨equation588CandidateRawAtom piece atom,
        equation588PieceAtomEquivCandidateAtomsAt_layer sequence piece atom, ?_, Or.inr ?_⟩
      · exact (equation588CandidateRawIncidence_atomKind_naming
          sequence ⟨piece, atom⟩).trans kind
      · exact (equation588CandidateRaw_serialAt_iff_of_represents
          sequence piece atom second first rawSecond rawFirst secondRep firstRep).mpr serial

private theorem equation588CandidateRaw_represents_of_local_incidence
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    {atom : (sequence.pieces piece).1.data.incidence.Atom}
    {side : Side} {edge : (sequence.pieces piece).1.data.incidence.Edge}
    (incidence : (sequence.pieces piece).1.data.incidence.EdgeAtAtomOnSide atom side edge) :
    ∃ rawEdge, Equation588CandidateRawEdgeRepresentsLocal
      (sequence := sequence) piece edge rawEdge := by
  obtain ⟨port, _atom, _side, portEdge⟩ :=
    ((sequence.pieces piece).1.data.incidence.edgeAtAtomOnSide_iff atom side edge).mp incidence
  exact ⟨equation588CandidateRawPortTargetEdge piece port, port, portEdge, rfl⟩

private theorem equation588CandidateRaw_represents_of_layer_incidence
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    {atom : (equation588CandidateRawIncidence sequence).Atom}
    {side : Side} {edge : (equation588CandidateRawIncidence sequence).Edge}
    (atomLayer : (equation588CandidateLayerData sequence).atomLayer atom =
      equation588CandidatePieceLayer (ell := ell) piece)
    (incidence : (equation588CandidateRawIncidence sequence).EdgeAtAtomOnSide atom side edge) :
    ∃ localEdge, Equation588CandidateRawEdgeRepresentsLocal
      (sequence := sequence) piece localEdge edge := by
  obtain ⟨sourceAtom, atomEqual⟩ :=
    (equation588PieceAtomEquivCandidateAtomsAt sequence piece).surjective
      ⟨atom, (LayerData.mem_atomsAt _ _ _).mpr atomLayer⟩
  have atomName : equation588CandidateRawAtom piece sourceAtom = atom :=
    congrArg Subtype.val atomEqual
  obtain ⟨⟨sourcePiece, sourcePort⟩, rawAtomEqual, _sideEqual, edgeEqual⟩ :=
    equation588CandidateRaw_edgeAtAtomOnSide_exists_taggedPort sequence incidence
  rw [← atomName] at rawAtomEqual
  have taggedEqual := (equation588TaggedAtomEquivIdentity sequence).injective rawAtomEqual
  have pieceEqual : piece = sourcePiece := congrArg Sigma.fst taggedEqual
  subst sourcePiece
  exact ⟨(sequence.pieces piece).1.data.incidence.portEdge sourcePort,
    sourcePort, rfl, edgeEqual⟩

private theorem equation588CandidateLayerOSerialAdjacent_represents
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    {first second : (equation588CandidateRawIncidence sequence).Edge}
    (adjacent : (equation588CandidateMoleculeData sequence).LayerOSerialAdjacent
      (equation588CandidatePieceLayer (ell := ell) piece) first second) :
    (∃ localEdge, Equation588CandidateRawEdgeRepresentsLocal
      (sequence := sequence) piece localEdge first) ∧
    (∃ localEdge, Equation588CandidateRawEdgeRepresentsLocal
      (sequence := sequence) piece localEdge second) := by
  rcases adjacent with ⟨atom, atomLayer, _kind, forward | backward⟩
  · exact ⟨equation588CandidateRaw_represents_of_layer_incidence
      sequence piece atomLayer forward.1,
      equation588CandidateRaw_represents_of_layer_incidence
        sequence piece atomLayer forward.2.1⟩
  · exact ⟨equation588CandidateRaw_represents_of_layer_incidence
      sequence piece atomLayer backward.2.1,
      equation588CandidateRaw_represents_of_layer_incidence
        sequence piece atomLayer backward.1⟩

private theorem equation588SameLayerOvSegment_represents_iff
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    {first second : (equation588CandidateRawIncidence sequence).Edge}
    (same : (equation588CandidateMoleculeData sequence).SameLayerOvSegment
      (equation588CandidatePieceLayer (ell := ell) piece) first second) :
    (∃ localEdge, Equation588CandidateRawEdgeRepresentsLocal
      (sequence := sequence) piece localEdge first) ↔
    (∃ localEdge, Equation588CandidateRawEdgeRepresentsLocal
      (sequence := sequence) piece localEdge second) := by
  induction same with
  | rel first second adjacent =>
      have both := equation588CandidateLayerOSerialAdjacent_represents
        sequence piece adjacent
      exact ⟨fun _ => both.2, fun _ => both.1⟩
  | refl => exact Iff.rfl
  | symm first second _ ih => exact ih.symm
  | trans first second third _ _ ihFirst ihSecond => exact ihFirst.trans ihSecond

private theorem equation588SameLayerOvSegment_of_source
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    {first second : (sequence.pieces piece).1.data.incidence.Edge}
    (same : (sequence.pieces piece).1.data.incidence.SameMaximalOvSegment first second)
    (rawFirst rawSecond : (equation588CandidateRawIncidence sequence).Edge)
    (firstRep : Equation588CandidateRawEdgeRepresentsLocal piece first rawFirst)
    (secondRep : Equation588CandidateRawEdgeRepresentsLocal piece second rawSecond) :
    (equation588CandidateMoleculeData sequence).SameLayerOvSegment
      (equation588CandidatePieceLayer (ell := ell) piece) rawFirst rawSecond := by
  induction same generalizing rawSecond with
  | refl =>
      have equal := (equation588CandidateRawEdgeRepresentsLocal_biUnique piece).2
        firstRep secondRep
      rw [equal]
      exact Relation.EqvGen.refl _
  | @tail middle last prior adjacent ih =>
      have represented : ∃ rawMiddle,
          Equation588CandidateRawEdgeRepresentsLocal
            (sequence := sequence) piece middle rawMiddle := by
        rcases adjacent with ⟨atom, _kind, serial⟩ | ⟨atom, _kind, serial⟩
        · exact equation588CandidateRaw_represents_of_local_incidence
            sequence piece serial.1
        · exact equation588CandidateRaw_represents_of_local_incidence
            sequence piece serial.2.1
      obtain ⟨rawMiddle, middleRep⟩ := represented
      exact Relation.EqvGen.trans _ _ _ (ih rawMiddle middleRep)
        (Relation.EqvGen.rel _ _
          ((equation588CandidateLayerOSerialAdjacent_iff_of_represents
            sequence piece middle last rawMiddle rawSecond middleRep secondRep).mpr adjacent))

private theorem equation588SameLayerOvSegment_to_source
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    {rawFirst rawSecond : (equation588CandidateRawIncidence sequence).Edge}
    (same : (equation588CandidateMoleculeData sequence).SameLayerOvSegment
      (equation588CandidatePieceLayer (ell := ell) piece) rawFirst rawSecond)
    (first second : (sequence.pieces piece).1.data.incidence.Edge)
    (firstRep : Equation588CandidateRawEdgeRepresentsLocal piece first rawFirst)
    (secondRep : Equation588CandidateRawEdgeRepresentsLocal piece second rawSecond) :
    (sequence.pieces piece).1.data.incidence.SameMaximalOvSegment first second := by
  induction same generalizing first second with
  | rel rawFirst rawSecond adjacent =>
      exact (sequence.pieces piece).1.data.incidence.sameMaximalOvSegment_of_oSerialAdjacent
        ((equation588CandidateLayerOSerialAdjacent_iff_of_represents
          sequence piece first second rawFirst rawSecond firstRep secondRep).mp adjacent)
  | refl raw =>
      have equal := (equation588CandidateRawEdgeRepresentsLocal_biUnique piece).1
        firstRep secondRep
      rw [equal]
      exact (sequence.pieces piece).1.data.incidence.sameMaximalOvSegment_refl _
  | symm rawFirst rawSecond _ ih =>
      exact (sequence.pieces piece).1.data.incidence.sameMaximalOvSegment_symm
        (ih second first secondRep firstRep)
  | trans rawFirst rawMiddle rawLast firstSame _ ihFirst ihSecond =>
      obtain ⟨middle, middleRep⟩ :=
        (equation588SameLayerOvSegment_represents_iff
          sequence piece firstSame).mp ⟨first, firstRep⟩
      exact (sequence.pieces piece).1.data.incidence.sameMaximalOvSegment_trans
        (ihFirst first middle firstRep middleRep)
        (ihSecond middle second middleRep secondRep)

private theorem equation588SameLayerOvSegment_iff_of_represents
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (first second : (sequence.pieces piece).1.data.incidence.Edge)
    (rawFirst rawSecond : (equation588CandidateRawIncidence sequence).Edge)
    (firstRep : Equation588CandidateRawEdgeRepresentsLocal piece first rawFirst)
    (secondRep : Equation588CandidateRawEdgeRepresentsLocal piece second rawSecond) :
    (equation588CandidateMoleculeData sequence).SameLayerOvSegment
        (equation588CandidatePieceLayer (ell := ell) piece) rawFirst rawSecond ↔
      (sequence.pieces piece).1.data.incidence.SameMaximalOvSegment first second :=
  ⟨fun same => equation588SameLayerOvSegment_to_source
      sequence piece same first second firstRep secondRep,
    fun same => equation588SameLayerOvSegment_of_source
      sequence piece same rawFirst rawSecond firstRep secondRep⟩

private theorem source_sameLayer_iff
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (first last : (sequence.pieces piece).1.data.incidence.Edge) :
    (sequence.pieces piece).1.data.SameLayerOvSegment
      (sequence.pieces piece).1.data.layers.bounds.top first last ↔
    (sequence.pieces piece).1.data.incidence.SameMaximalOvSegment first last := by
  constructor
  · exact (sequence.pieces piece).1.data.sameMaximalOvSegment_of_sameLayerOvSegment _
  · intro path
    induction path with
    | refl => exact Relation.EqvGen.refl _
    | @tail middle last _ adjacent ih =>
        refine Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ ?_)
        rcases adjacent with ⟨atom, kind, serial⟩ | ⟨atom, kind, serial⟩
        · exact ⟨atom, definition57320_atomLayer_eq_top
            (equation588Piece_singleLayerAt sequence piece) atom, kind, Or.inl serial⟩
        · exact ⟨atom, definition57320_atomLayer_eq_top
            (equation588Piece_singleLayerAt sequence piece) atom, kind, Or.inr serial⟩

/-- Deleting every O-atom from the actual global structural splice and from
one of its original pieces gives exactly the same parent relation on that
piece's retained C-atoms. This applies to exceptional terminal pieces and
does not require preservation of consumed end marks. -/
theorem actual_allO_parent_iff_sourcePiece
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    {globalTarget pieceTarget : MoleculeData}
    (globalDeletion : AllODeletion (equation588CandidateMoleculeData sequence) globalTarget)
    (pieceDeletion : AllODeletion (sequence.pieces piece).1.data pieceTarget)
    (parent child : (sequence.pieces piece).1.data.incidence.CAtom) :
    globalTarget.incidence.Parent
      (globalDeletion.cAtomEquiv ⟨equation588CandidateRawAtom piece parent.1,
        (equation588CandidateRawIncidence_atomKind_naming sequence ⟨piece, parent.1⟩).trans parent.2⟩).1
      (globalDeletion.cAtomEquiv ⟨equation588CandidateRawAtom piece child.1,
        (equation588CandidateRawIncidence_atomKind_naming sequence ⟨piece, child.1⟩).trans child.2⟩).1 ↔
    pieceTarget.incidence.Parent (pieceDeletion.cAtomEquiv parent).1 (pieceDeletion.cAtomEquiv child).1 := by
  let globalParent : (equation588CandidateMoleculeData sequence).LayerCAtom
      (equation588CandidatePieceLayer piece) :=
    ⟨⟨equation588CandidateRawAtom piece parent.1,
      (equation588CandidateRawIncidence_atomKind_naming sequence ⟨piece, parent.1⟩).trans parent.2⟩,
      equation588PieceAtomEquivCandidateAtomsAt_layer sequence piece parent.1⟩
  let globalChild : (equation588CandidateMoleculeData sequence).LayerCAtom
      (equation588CandidatePieceLayer piece) :=
    ⟨⟨equation588CandidateRawAtom piece child.1,
      (equation588CandidateRawIncidence_atomKind_naming sequence ⟨piece, child.1⟩).trans child.2⟩,
      equation588PieceAtomEquivCandidateAtomsAt_layer sequence piece child.1⟩
  let localParent : (sequence.pieces piece).1.data.LayerCAtom
      (sequence.pieces piece).1.data.layers.bounds.top :=
    ⟨parent, definition57320_atomLayer_eq_top (equation588Piece_singleLayerAt sequence piece) parent.1⟩
  let localChild : (sequence.pieces piece).1.data.LayerCAtom
      (sequence.pieces piece).1.data.layers.bounds.top :=
    ⟨child, definition57320_atomLayer_eq_top (equation588Piece_singleLayerAt sequence piece) child.1⟩
  rw [globalDeletion.parent_iff_original_sameLayerOvSegment
    (equation588CandidatePieceLayer piece) globalParent globalChild,
    pieceDeletion.parent_iff_original_sameLayerOvSegment _ localParent localChild]
  constructor
  · rintro ⟨rawFirst, rawLast, bottom, top, same⟩
    obtain ⟨first, firstRep⟩ := equation588CandidateRaw_represents_of_layer_incidence
      sequence piece globalParent.2 bottom
    obtain ⟨last, lastRep⟩ := equation588CandidateRaw_represents_of_layer_incidence
      sequence piece globalChild.2 top
    exact ⟨first, last,
      (equation588CandidateRaw_edgeAtAtomOnSide_iff_of_represents
        sequence piece parent.1 .bottom first rawFirst firstRep).mp bottom,
      (equation588CandidateRaw_edgeAtAtomOnSide_iff_of_represents
        sequence piece child.1 .top last rawLast lastRep).mp top,
      (source_sameLayer_iff sequence piece first last).mpr
        (equation588SameLayerOvSegment_to_source sequence piece same first last firstRep lastRep)⟩
  · rintro ⟨first, last, bottom, top, same⟩
    obtain ⟨rawFirst, firstRep⟩ := equation588CandidateRaw_represents_of_local_incidence sequence piece bottom
    obtain ⟨rawLast, lastRep⟩ := equation588CandidateRaw_represents_of_local_incidence sequence piece top
    exact ⟨rawFirst, rawLast,
      (equation588CandidateRaw_edgeAtAtomOnSide_iff_of_represents
        sequence piece parent.1 .bottom first rawFirst firstRep).mpr bottom,
      (equation588CandidateRaw_edgeAtAtomOnSide_iff_of_represents
        sequence piece child.1 .top last rawLast lastRep).mpr top,
      equation588SameLayerOvSegment_of_source sequence piece
        ((source_sameLayer_iff sequence piece first last).mp same) rawFirst rawLast firstRep lastRep⟩

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5PieceAllO
