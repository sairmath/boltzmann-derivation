module

public import Boltzmann.HardSphere.Equation588CandidateLayerIncidenceEquiv
public import Boltzmann.HardSphere.Equation588CandidateSourceEdgeNodup
public import Boltzmann.HardSphere.ExactDefinition57Definition320Bridge
public import Boltzmann.Molecule.LayerCSkeletonBondCAnchors

/-!
# Exact C-skeleton transport for the equation-(5.88) candidate

Source: Definitions 3.5--3.13 and 3.18, printed pages 26--31, and the
gluing correspondence following equation (5.88), printed pages 57--58,
of the locked arXiv:2408.07818v3 paper.

Literal raw/local edge representations preserve side incidence and serial
adjacency. They transport precisely candidate layer-restricted O-serial
reachability and source one-layer maximal-segment reachability. C-atom
anchors then recover the ordered skeleton boundary edges on both sides,
giving an explicit layer C-atom equivalence, an actual skeleton-bond
equivalence, and a literal multigraph isomorphism with both endpoint laws.
All loops and parallel bonds are retained. No arbitrary ambient candidate
segment transport, graph hypothesis, or inherited-label kernel is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

theorem equation588CandidateRaw_edgeAtAtomOnSide_iff_of_represents
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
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

theorem equation588CandidateRaw_lineOwner_of_represents
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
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

theorem equation588CandidateRaw_serialAt_iff_of_represents
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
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

theorem equation588CandidateLayerOSerialAdjacent_iff_of_represents
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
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

theorem equation588CandidateRaw_represents_of_local_incidence
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    {atom : (sequence.pieces piece).1.data.incidence.Atom}
    {side : Side} {edge : (sequence.pieces piece).1.data.incidence.Edge}
    (incidence : (sequence.pieces piece).1.data.incidence.EdgeAtAtomOnSide atom side edge) :
    ∃ rawEdge, Equation588CandidateRawEdgeRepresentsLocal
      (sequence := sequence) piece edge rawEdge := by
  obtain ⟨port, _atom, _side, portEdge⟩ :=
    ((sequence.pieces piece).1.data.incidence.edgeAtAtomOnSide_iff atom side edge).mp incidence
  exact ⟨equation588CandidateRawPortTargetEdge piece port, port, portEdge, rfl⟩

theorem equation588CandidateRaw_represents_of_layer_incidence
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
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

theorem equation588CandidateLayerOSerialAdjacent_represents
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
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

theorem equation588SameLayerOvSegment_represents_iff
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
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

theorem equation588SameLayerOvSegment_of_source
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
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

theorem equation588SameLayerOvSegment_to_source
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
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

theorem equation588SameLayerOvSegment_iff_of_represents
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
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

def equation588PieceLayerCAtomToCandidate
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (atom : (sequence.pieces piece).1.data.LayerCAtom
      (sequence.pieces piece).1.data.layers.bounds.top) :
    (equation588CandidateMoleculeData sequence).LayerCAtom
      (equation588CandidatePieceLayer (ell := ell) piece) :=
  ⟨⟨equation588CandidateRawAtom piece atom.1.1,
    (equation588CandidateRawIncidence_atomKind_naming sequence ⟨piece, atom.1.1⟩).trans
      atom.1.2⟩,
    equation588PieceAtomEquivCandidateAtomsAt_layer sequence piece atom.1.1⟩

def equation588PieceLayerCAtomEquiv
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1) :
    (sequence.pieces piece).1.data.LayerCAtom
        (sequence.pieces piece).1.data.layers.bounds.top ≃
      (equation588CandidateMoleculeData sequence).LayerCAtom
        (equation588CandidatePieceLayer (ell := ell) piece) :=
  Equiv.ofBijective (equation588PieceLayerCAtomToCandidate sequence piece)
    ⟨by
      intro first second equal
      apply Subtype.ext
      apply Subtype.ext
      have rawEqual := congrArg (fun atom => atom.1.1) equal
      have taggedEqual :=
        (equation588TaggedAtomEquivIdentity sequence).injective rawEqual
      exact eq_of_heq (Sigma.mk.inj_iff.mp taggedEqual).2,
      by
      intro atom
      obtain ⟨sourceAtom, equal⟩ :=
        (equation588PieceAtomEquivCandidateAtomsAt sequence piece).surjective
          ⟨atom.1.1, (LayerData.mem_atomsAt _ _ _).mpr atom.2⟩
      have atomName : equation588CandidateRawAtom piece sourceAtom = atom.1.1 :=
        congrArg Subtype.val equal
      have kind : (sequence.pieces piece).1.data.incidence.atomKind sourceAtom = .C := by
        have naming := equation588CandidateRawIncidence_atomKind_naming
          sequence ⟨piece, sourceAtom⟩
        change (equation588CandidateRawIncidence sequence).atomKind
          (equation588CandidateRawAtom piece sourceAtom) = _ at naming
        rw [atomName] at naming
        exact naming.symm.trans atom.1.2
      refine ⟨⟨⟨sourceAtom, kind⟩,
        definition57320_atomLayer_eq_top
          (equation588Piece_singleLayerAt sequence piece) sourceAtom⟩, ?_⟩
      exact Subtype.ext (Subtype.ext atomName)⟩

@[simp] theorem equation588PieceLayerCAtomEquiv_value
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (atom : (sequence.pieces piece).1.data.LayerCAtom
      (sequence.pieces piece).1.data.layers.bounds.top) :
    (equation588PieceLayerCAtomEquiv sequence piece atom).1.1 =
      equation588CandidateRawAtom piece atom.1.1 := rfl

theorem equation588LayerCSkeletonBond_forward_exists
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (bond : (sequence.pieces piece).1.data.LayerCSkeletonBond
      (sequence.pieces piece).1.wellFormed
      (sequence.pieces piece).1.data.layers.bounds.top) :
    ∃ candidateBond : (equation588CandidateMoleculeData sequence).LayerCSkeletonBond
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer (ell := ell) piece),
      Equation588CandidateRawEdgeRepresentsLocal piece
        ((sequence.pieces piece).1.data.incidence.orientedCSkeletonEdge
          (sequence.pieces piece).1.wellFormed.linePathWellFormed bond.1.1).firstEdge
        ((equation588CandidateRawIncidence sequence).orientedCSkeletonEdge
          (equation588CandidateMoleculeData_wellFormed sequence).linePathWellFormed
            candidateBond.1.1).firstEdge ∧
      Equation588CandidateRawEdgeRepresentsLocal piece
        ((sequence.pieces piece).1.data.incidence.orientedCSkeletonEdge
          (sequence.pieces piece).1.wellFormed.linePathWellFormed bond.1.1).lastEdge
        ((equation588CandidateRawIncidence sequence).orientedCSkeletonEdge
          (equation588CandidateMoleculeData_wellFormed sequence).linePathWellFormed
            candidateBond.1.1).lastEdge ∧
      (equation588CandidateMoleculeData sequence).layerCSkeletonBondLowerEndpoint
          (equation588CandidateMoleculeData_wellFormed sequence)
          (equation588CandidatePieceLayer (ell := ell) piece) candidateBond =
        equation588PieceLayerCAtomEquiv sequence piece
          ((sequence.pieces piece).1.data.layerCSkeletonBondLowerEndpoint
            (sequence.pieces piece).1.wellFormed
            (sequence.pieces piece).1.data.layers.bounds.top bond) ∧
      (equation588CandidateMoleculeData sequence).layerCSkeletonBondUpperEndpoint
          (equation588CandidateMoleculeData_wellFormed sequence)
          (equation588CandidatePieceLayer (ell := ell) piece) candidateBond =
        equation588PieceLayerCAtomEquiv sequence piece
          ((sequence.pieces piece).1.data.layerCSkeletonBondUpperEndpoint
            (sequence.pieces piece).1.wellFormed
            (sequence.pieces piece).1.data.layers.bounds.top bond) := by
  let data := (sequence.pieces piece).1.data
  let h := (sequence.pieces piece).1.wellFormed
  let top := data.layers.bounds.top
  let lower := data.layerCSkeletonBondLowerEndpoint h top bond
  let upper := data.layerCSkeletonBondUpperEndpoint h top bond
  let segment := data.incidence.orientedCSkeletonEdge h.linePathWellFormed bond.1.1
  have firstInc : data.incidence.EdgeAtAtomOnSide lower.1.1 .top segment.firstEdge :=
    (data.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
      (data.layerCSkeletonBondLowerCAtom_mem h top bond)
  have lastInc : data.incidence.EdgeAtAtomOnSide upper.1.1 .bottom segment.lastEdge :=
    (data.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
      (data.layerCSkeletonBondUpperCAtom_mem h top bond)
  obtain ⟨rawFirst, firstRep⟩ :=
    equation588CandidateRaw_represents_of_local_incidence sequence piece firstInc
  obtain ⟨rawLast, lastRep⟩ :=
    equation588CandidateRaw_represents_of_local_incidence sequence piece lastInc
  have rawFirstInc :=
    (equation588CandidateRaw_edgeAtAtomOnSide_iff_of_represents
      sequence piece lower.1.1 .top segment.firstEdge rawFirst firstRep).mpr firstInc
  have rawLastInc :=
    (equation588CandidateRaw_edgeAtAtomOnSide_iff_of_represents
      sequence piece upper.1.1 .bottom segment.lastEdge rawLast lastRep).mpr lastInc
  have same := equation588SameLayerOvSegment_of_source sequence piece
    (MoleculeData.sameMaximalOvSegment_of_sameLayerOvSegment data top bond.2.2)
    rawFirst rawLast firstRep lastRep
  let candidateBond := MoleculeData.layerCSkeletonBondOfCAnchors
    (equation588CandidateMoleculeData sequence)
    (equation588CandidateMoleculeData_wellFormed sequence)
    (equation588CandidatePieceLayer (ell := ell) piece)
    (equation588PieceLayerCAtomEquiv sequence piece lower)
    (equation588PieceLayerCAtomEquiv sequence piece upper)
    rawFirst rawLast rawFirstInc rawLastInc same
  refine ⟨candidateBond, ?_, ?_, ?_, ?_⟩
  · have firstName := MoleculeData.layerCSkeletonBondOfCAnchors_firstEdge
      (equation588CandidateMoleculeData sequence)
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer (ell := ell) piece)
      (equation588PieceLayerCAtomEquiv sequence piece lower)
      (equation588PieceLayerCAtomEquiv sequence piece upper)
      rawFirst rawLast rawFirstInc rawLastInc same
    change ((equation588CandidateRawIncidence sequence).orientedCSkeletonEdge
      (equation588CandidateMoleculeData_wellFormed sequence).linePathWellFormed
      candidateBond.1.1).firstEdge = rawFirst at firstName
    rw [firstName]
    exact firstRep
  · have lastName := MoleculeData.layerCSkeletonBondOfCAnchors_lastEdge
      (equation588CandidateMoleculeData sequence)
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer (ell := ell) piece)
      (equation588PieceLayerCAtomEquiv sequence piece lower)
      (equation588PieceLayerCAtomEquiv sequence piece upper)
      rawFirst rawLast rawFirstInc rawLastInc same
    change ((equation588CandidateRawIncidence sequence).orientedCSkeletonEdge
      (equation588CandidateMoleculeData_wellFormed sequence).linePathWellFormed
      candidateBond.1.1).lastEdge = rawLast at lastName
    rw [lastName]
    exact lastRep
  · exact MoleculeData.layerCSkeletonBondOfCAnchors_lowerEndpoint _ _ _ _ _ _ _ _ _ _
  · exact MoleculeData.layerCSkeletonBondOfCAnchors_upperEndpoint _ _ _ _ _ _ _ _ _ _

theorem equation588LayerCSkeletonBond_reverse_exists
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (candidateBond : (equation588CandidateMoleculeData sequence).LayerCSkeletonBond
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer (ell := ell) piece)) :
    ∃ bond : (sequence.pieces piece).1.data.LayerCSkeletonBond
        (sequence.pieces piece).1.wellFormed
        (sequence.pieces piece).1.data.layers.bounds.top,
      Equation588CandidateRawEdgeRepresentsLocal piece
        ((sequence.pieces piece).1.data.incidence.orientedCSkeletonEdge
          (sequence.pieces piece).1.wellFormed.linePathWellFormed bond.1.1).firstEdge
        ((equation588CandidateRawIncidence sequence).orientedCSkeletonEdge
          (equation588CandidateMoleculeData_wellFormed sequence).linePathWellFormed
            candidateBond.1.1).firstEdge := by
  let data := equation588CandidateMoleculeData sequence
  let h := equation588CandidateMoleculeData_wellFormed sequence
  let layer := equation588CandidatePieceLayer (ell := ell) piece
  let lower := data.layerCSkeletonBondLowerEndpoint h layer candidateBond
  let upper := data.layerCSkeletonBondUpperEndpoint h layer candidateBond
  let segment := data.incidence.orientedCSkeletonEdge h.linePathWellFormed candidateBond.1.1
  have firstInc : data.incidence.EdgeAtAtomOnSide lower.1.1 .top segment.firstEdge :=
    (data.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
      (data.layerCSkeletonBondLowerCAtom_mem h layer candidateBond)
  have lastInc : data.incidence.EdgeAtAtomOnSide upper.1.1 .bottom segment.lastEdge :=
    (data.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
      (data.layerCSkeletonBondUpperCAtom_mem h layer candidateBond)
  obtain ⟨sourceLower, lowerEqual⟩ :=
    (equation588PieceLayerCAtomEquiv sequence piece).surjective lower
  obtain ⟨sourceUpper, upperEqual⟩ :=
    (equation588PieceLayerCAtomEquiv sequence piece).surjective upper
  have lowerName : equation588CandidateRawAtom piece sourceLower.1.1 = lower.1.1 :=
    congrArg (fun atom => atom.1.1) lowerEqual
  have upperName : equation588CandidateRawAtom piece sourceUpper.1.1 = upper.1.1 :=
    congrArg (fun atom => atom.1.1) upperEqual
  obtain ⟨first, firstRep⟩ :=
    equation588CandidateRaw_represents_of_layer_incidence
      sequence piece lower.2 firstInc
  obtain ⟨last, lastRep⟩ :=
    equation588CandidateRaw_represents_of_layer_incidence
      sequence piece upper.2 lastInc
  have sourceFirstInc :=
    (equation588CandidateRaw_edgeAtAtomOnSide_iff_of_represents
      sequence piece sourceLower.1.1 .top first segment.firstEdge firstRep).mp
        (by rw [lowerName]; exact firstInc)
  have sourceLastInc :=
    (equation588CandidateRaw_edgeAtAtomOnSide_iff_of_represents
      sequence piece sourceUpper.1.1 .bottom last segment.lastEdge lastRep).mp
        (by rw [upperName]; exact lastInc)
  have same := definition57320_sameLayerOvSegment_of_sameMaximalOvSegment
    (equation588Piece_singleLayerAt sequence piece)
    (equation588SameLayerOvSegment_to_source sequence piece candidateBond.2.2
      first last firstRep lastRep)
  let bond := MoleculeData.layerCSkeletonBondOfCAnchors
    (sequence.pieces piece).1.data (sequence.pieces piece).1.wellFormed
    (sequence.pieces piece).1.data.layers.bounds.top
    sourceLower sourceUpper first last sourceFirstInc sourceLastInc same
  refine ⟨bond, ?_⟩
  have firstName := MoleculeData.layerCSkeletonBondOfCAnchors_firstEdge
    (sequence.pieces piece).1.data (sequence.pieces piece).1.wellFormed
    (sequence.pieces piece).1.data.layers.bounds.top
    sourceLower sourceUpper first last sourceFirstInc sourceLastInc same
  change ((sequence.pieces piece).1.data.incidence.orientedCSkeletonEdge
    (sequence.pieces piece).1.wellFormed.linePathWellFormed bond.1.1).firstEdge = first at firstName
  rw [firstName]
  exact firstRep

def equation588LayerCSkeletonBondToCandidate
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (bond : (sequence.pieces piece).1.data.LayerCSkeletonBond
      (sequence.pieces piece).1.wellFormed
      (sequence.pieces piece).1.data.layers.bounds.top) :
    (equation588CandidateMoleculeData sequence).LayerCSkeletonBond
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer (ell := ell) piece) :=
  Classical.choose (equation588LayerCSkeletonBond_forward_exists sequence piece bond)

theorem equation588LayerCSkeletonBondToCandidate_firstEdge_represents
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (bond : (sequence.pieces piece).1.data.LayerCSkeletonBond
      (sequence.pieces piece).1.wellFormed
      (sequence.pieces piece).1.data.layers.bounds.top) :
    Equation588CandidateRawEdgeRepresentsLocal piece
      ((sequence.pieces piece).1.data.incidence.orientedCSkeletonEdge
        (sequence.pieces piece).1.wellFormed.linePathWellFormed bond.1.1).firstEdge
      ((equation588CandidateRawIncidence sequence).orientedCSkeletonEdge
        (equation588CandidateMoleculeData_wellFormed sequence).linePathWellFormed
          (equation588LayerCSkeletonBondToCandidate sequence piece bond).1.1).firstEdge :=
  (Classical.choose_spec
    (equation588LayerCSkeletonBond_forward_exists sequence piece bond)).1

theorem equation588LayerCSkeletonBondToCandidate_lastEdge_represents
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (bond : (sequence.pieces piece).1.data.LayerCSkeletonBond
      (sequence.pieces piece).1.wellFormed
      (sequence.pieces piece).1.data.layers.bounds.top) :
    Equation588CandidateRawEdgeRepresentsLocal piece
      ((sequence.pieces piece).1.data.incidence.orientedCSkeletonEdge
        (sequence.pieces piece).1.wellFormed.linePathWellFormed bond.1.1).lastEdge
      ((equation588CandidateRawIncidence sequence).orientedCSkeletonEdge
        (equation588CandidateMoleculeData_wellFormed sequence).linePathWellFormed
          (equation588LayerCSkeletonBondToCandidate sequence piece bond).1.1).lastEdge :=
  (Classical.choose_spec
    (equation588LayerCSkeletonBond_forward_exists sequence piece bond)).2.1

def equation588LayerCSkeletonBondEquiv
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1) :
    (sequence.pieces piece).1.data.LayerCSkeletonBond
        (sequence.pieces piece).1.wellFormed
        (sequence.pieces piece).1.data.layers.bounds.top ≃
      (equation588CandidateMoleculeData sequence).LayerCSkeletonBond
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer (ell := ell) piece) :=
  Equiv.ofBijective (equation588LayerCSkeletonBondToCandidate sequence piece)
    ⟨by
      intro first second equal
      apply MoleculeData.layerCSkeletonBond_eq_of_firstEdge_eq
      have firstRep := equation588LayerCSkeletonBondToCandidate_firstEdge_represents
        sequence piece first
      have secondRep := equation588LayerCSkeletonBondToCandidate_firstEdge_represents
        sequence piece second
      rw [equal] at firstRep
      exact (equation588CandidateRawEdgeRepresentsLocal_biUnique piece).1 firstRep secondRep,
      by
      intro candidateBond
      obtain ⟨bond, bondRep⟩ :=
        equation588LayerCSkeletonBond_reverse_exists sequence piece candidateBond
      refine ⟨bond, ?_⟩
      apply MoleculeData.layerCSkeletonBond_eq_of_firstEdge_eq
      exact (equation588CandidateRawEdgeRepresentsLocal_biUnique piece).2
        (equation588LayerCSkeletonBondToCandidate_firstEdge_represents sequence piece bond)
        bondRep⟩

@[simp] theorem equation588LayerCSkeletonBondEquiv_lowerEndpoint
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (bond : (sequence.pieces piece).1.data.LayerCSkeletonBond
      (sequence.pieces piece).1.wellFormed
      (sequence.pieces piece).1.data.layers.bounds.top) :
    (equation588CandidateMoleculeData sequence).layerCSkeletonBondLowerEndpoint
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer (ell := ell) piece)
        (equation588LayerCSkeletonBondEquiv sequence piece bond) =
      equation588PieceLayerCAtomEquiv sequence piece
        ((sequence.pieces piece).1.data.layerCSkeletonBondLowerEndpoint
          (sequence.pieces piece).1.wellFormed
          (sequence.pieces piece).1.data.layers.bounds.top bond) :=
  (Classical.choose_spec
    (equation588LayerCSkeletonBond_forward_exists sequence piece bond)).2.2.1

@[simp] theorem equation588LayerCSkeletonBondEquiv_upperEndpoint
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (bond : (sequence.pieces piece).1.data.LayerCSkeletonBond
      (sequence.pieces piece).1.wellFormed
      (sequence.pieces piece).1.data.layers.bounds.top) :
    (equation588CandidateMoleculeData sequence).layerCSkeletonBondUpperEndpoint
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer (ell := ell) piece)
        (equation588LayerCSkeletonBondEquiv sequence piece bond) =
      equation588PieceLayerCAtomEquiv sequence piece
        ((sequence.pieces piece).1.data.layerCSkeletonBondUpperEndpoint
          (sequence.pieces piece).1.wellFormed
          (sequence.pieces piece).1.data.layers.bounds.top bond) :=
  (Classical.choose_spec
    (equation588LayerCSkeletonBond_forward_exists sequence piece bond)).2.2.2

def equation588LayerCSkeletonMultigraphIso
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1) :
    Boltzmann.Combinatorics.FiniteUndirectedMultigraphIso
      ((sequence.pieces piece).1.data.layerCSkeletonMultigraph
        (sequence.pieces piece).1.wellFormed
        (sequence.pieces piece).1.data.layers.bounds.top)
      ((equation588CandidateMoleculeData sequence).layerCSkeletonMultigraph
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer (ell := ell) piece)) where
  vertexEquiv := equation588PieceLayerCAtomEquiv sequence piece
  edgeEquiv := equation588LayerCSkeletonBondEquiv sequence piece
  endpoints_map bond := by
    change Sym2.mk
        ((equation588CandidateMoleculeData sequence).layerCSkeletonBondLowerEndpoint
          (equation588CandidateMoleculeData_wellFormed sequence)
          (equation588CandidatePieceLayer (ell := ell) piece)
          (equation588LayerCSkeletonBondEquiv sequence piece bond))
        ((equation588CandidateMoleculeData sequence).layerCSkeletonBondUpperEndpoint
          (equation588CandidateMoleculeData_wellFormed sequence)
          (equation588CandidatePieceLayer (ell := ell) piece)
          (equation588LayerCSkeletonBondEquiv sequence piece bond)) =
      Sym2.map (equation588PieceLayerCAtomEquiv sequence piece)
        (Sym2.mk
          ((sequence.pieces piece).1.data.layerCSkeletonBondLowerEndpoint
            (sequence.pieces piece).1.wellFormed
            (sequence.pieces piece).1.data.layers.bounds.top bond)
          ((sequence.pieces piece).1.data.layerCSkeletonBondUpperEndpoint
            (sequence.pieces piece).1.wellFormed
            (sequence.pieces piece).1.data.layers.bounds.top bond))
    rw [Sym2.map_mk, equation588LayerCSkeletonBondEquiv_lowerEndpoint,
      equation588LayerCSkeletonBondEquiv_upperEndpoint]

end

end Boltzmann.HardSphere
