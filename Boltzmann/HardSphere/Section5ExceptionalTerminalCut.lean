module

public import Boltzmann.HardSphere.Section5StructuralPieceReplay
public import Boltzmann.HardSphere.Equation588CandidateCrossingRootEquiv
public import Boltzmann.HardSphere.OriginalAtomFreeEdgeEquiv
public import Boltzmann.Molecule.EdgeEquivOfPortKernel
public import Boltzmann.Molecule.FullIncidenceReconstructionWithLinks
public import Boltzmann.Molecule.InitialLinkEndpointIsomorphism
public import Boltzmann.Molecule.LayerCutInitialLinkEndpoints
public import Boltzmann.Molecule.Cutting.ToyLayerCutStructure

/-!
# The complete original cut for full exceptional-terminal sources

The existing structural atom/port/line construction supplies its already
proved incidence squares. Full incidence reconstruction supplies edge
forms, while the actual tagged links and crossing-root reader supply all
original link endpoints and exact finish constructors. This works on the
same structural splice used by an actual error terminal, without requiring
terminal regularity or terminal root descent. Its consumer is the forward
geometric support proof needed for the original Chapter-5 error bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5ExceptionalTerminalCut
open Classical Boltzmann.Molecule
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (sequence : Section15StructuralSequence parameters ell H)
  (piece : PositiveCumulantLayerIndex ell.1)

private abbrev cut := (equation588CandidateMoleculeData sequence).layerCutMoleculeData
  (equation588CandidateMoleculeData_wellFormed sequence) (equation588CandidatePieceLayer piece)

private def equation588CandidateLayerCutLineEquiv :
    (cut sequence piece).incidence.Line ≃ (sequence.pieces piece).1.data.incidence.Line :=
  ((equation588CandidateMoleculeData sequence).layerCutLineEquivIdentity
    (equation588CandidatePieceLayer piece)).symm.trans
      (equation588PieceLineEquivCandidateLinesOccurringAt sequence piece).symm

private theorem equation588CandidateLayerCutLineEquiv_symm
    (line : (sequence.pieces piece).1.data.incidence.Line) :
    (equation588CandidateLayerCutLineEquiv sequence piece).symm line =
      (equation588CandidateMoleculeData sequence).layerCutLineEquivIdentity
        (equation588CandidatePieceLayer piece)
        (equation588PieceLineEquivCandidateLinesOccurringAt sequence piece line) := rfl

private theorem equation588Candidate_linkLines
    (sequence : Section15StructuralSequence parameters ell H)
    (link : (equation588CandidateRawIncidence sequence).Link) :
    (equation588CandidateMoleculeData sequence).links.linkLines
        (equation588CandidateMoleculeData_wellFormed sequence).lineEndWellFormed
        link =
      Sym2.map (equation588FirstPieceLineToCandidateRaw sequence)
        ((sequence.pieces (equation588FirstPositiveLayer ell)).1.data.links.linkLines
          (sequence.pieces (equation588FirstPositiveLayer ell)).1.wellFormed.lineEndWellFormed
          (equation588CandidateRawLinkEquivFirstPieceLink sequence link)) := by
  unfold InitialLinkData.linkLines
  change (equation588CandidateMoleculeData_wellFormed sequence).lineEndWellFormed.bottomEndPairEquivLinePair
      (Sym2.map (equation588FirstPieceBottomEndToCandidateRaw sequence)
      ((sequence.pieces (equation588FirstPositiveLayer ell)).1.data.links.linkEnds
        (equation588CandidateRawLinkEquivFirstPieceLink sequence link))) = _
  generalize (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.links.linkEnds
    (equation588CandidateRawLinkEquivFirstPieceLink sequence link) = pair
  induction pair using Sym2.inductionOn with
  | _ first second =>
      change Sym2.mk
          ((equation588CandidateRawIncidence sequence).lineOfEdge
            (equation588FirstPieceBottomEndToCandidateRaw sequence first).1)
          ((equation588CandidateRawIncidence sequence).lineOfEdge
            (equation588FirstPieceBottomEndToCandidateRaw sequence second).1) =
        Sym2.mk
          (equation588FirstPieceLineToCandidateRaw sequence
            ((sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.lineOfEdge first.1))
          (equation588FirstPieceLineToCandidateRaw sequence
            ((sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.lineOfEdge second.1))
      rw [equation588FirstPieceBottomEndToCandidateRaw_lineOfEdge,
        equation588FirstPieceBottomEndToCandidateRaw_lineOfEdge]


/-- All and only the selected piece's links give actual retained candidate
link identities. A real link itself supplies the required physical index. -/
private def equation588PieceLinkEquivCandidateLayerLink :
    (sequence.pieces piece).1.data.incidence.Link ≃
      (equation588CandidateMoleculeData sequence).LayerCutInitialLink
        (equation588CandidatePieceLayer piece) :=
  Equiv.ofBijective
    (fun link => ⟨equation588TaggedLinkEquivIdentity sequence ⟨piece, link⟩, by
      have first := equation588TaggedLink_piece_eq_first
        (sequence := sequence) ⟨piece, link⟩
      exact congrArg Subtype.val first⟩)
    ⟨by
      intro first second equal
      have taggedEqual : (⟨piece, first⟩ : Equation588TaggedLink sequence) =
          ⟨piece, second⟩ :=
        (equation588TaggedLinkEquivIdentity sequence).injective
          (congrArg Subtype.val equal)
      have same : first = second := by
        exact Sigma.mk.inj_iff.mp taggedEqual |>.2 |> eq_of_heq
      exact same,
    by
      intro target
      let tagged := (equation588TaggedLinkEquivIdentity sequence).symm target.1
      have rawName : equation588TaggedLinkEquivIdentity sequence tagged = target.1 :=
        (equation588TaggedLinkEquivIdentity sequence).apply_symm_apply target.1
      have taggedFirst := equation588TaggedLink_piece_eq_first tagged
      have pieceFirst : piece = equation588FirstPositiveLayer ell :=
        Subtype.ext target.2
      rcases tagged with ⟨taggedPiece, taggedLink⟩
      have samePiece : taggedPiece = piece := taggedFirst.trans pieceFirst.symm
      subst taggedPiece
      exact ⟨taggedLink, Subtype.ext rawName⟩⟩

/-- The restricted link map retains its complete tagged raw identity. -/
private theorem equation588PieceLinkEquivCandidateLayerLink_val
    (link : (sequence.pieces piece).1.data.incidence.Link) :
    (equation588PieceLinkEquivCandidateLayerLink sequence piece link).1 =
      equation588TaggedLinkEquivIdentity sequence ⟨piece, link⟩ := rfl

/-- Complete actual cut links recover all selected source-piece links. -/
private def equation588CandidateLayerCutLinkEquiv :
    ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.Link ≃
        (sequence.pieces piece).1.data.incidence.Link :=
  ((equation588CandidateMoleculeData sequence).layerCutInitialLinkEquivIdentity
    (equation588CandidatePieceLayer piece)).symm.trans
      (equation588PieceLinkEquivCandidateLayerLink sequence piece).symm

/-- The inverse link map preserves both exact finite identity namings. -/
private theorem equation588CandidateLayerCutLinkEquiv_symm
    (link : (sequence.pieces piece).1.data.incidence.Link) :
    (equation588CandidateLayerCutLinkEquiv sequence piece).symm link =
      (equation588CandidateMoleculeData sequence).layerCutInitialLinkEquivIdentity
        (equation588CandidatePieceLayer piece)
        (equation588PieceLinkEquivCandidateLayerLink sequence piece link) := rfl


/-- Decoding an actual cut line and then re-encoding its source piece
recovers the complete original candidate raw-line name. -/
private theorem equation588CandidateLayerCutLineEquiv_encoded
    (line : ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.Line) :
    equation588PieceLineToCandidateRaw sequence piece
        (equation588CandidateLayerCutLineEquiv sequence piece line) =
      (((equation588CandidateMoleculeData sequence).layerCutLineEquivIdentity
        (equation588CandidatePieceLayer piece)).symm line).1 := by
  obtain ⟨source, rfl⟩ :=
    (equation588CandidateLayerCutLineEquiv sequence piece).symm.surjective line
  rw [Equiv.apply_symm_apply, equation588CandidateLayerCutLineEquiv_symm,
    Equiv.symm_apply_apply]
  rfl

/-- Every actual cut initial-link identity has the exact source-piece
unordered LINE pair under the same complete Link and Line equivalences. -/
private theorem equation588CandidateLayerCut_linkLines
    (link : ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.Link) :
    (sequence.pieces piece).1.data.links.linkLines
        (sequence.pieces piece).1.wellFormed.lineEndWellFormed
        (equation588CandidateLayerCutLinkEquiv sequence piece link) =
      Sym2.map (equation588CandidateLayerCutLineEquiv sequence piece)
        (((equation588CandidateMoleculeData sequence).layerCutMoleculeData
          (equation588CandidateMoleculeData_wellFormed sequence)
          (equation588CandidatePieceLayer piece)).links.linkLines
          ((equation588CandidateMoleculeData sequence).layerCutMoleculeData_wellFormed
            (equation588CandidateMoleculeData_wellFormed sequence)
            (equation588CandidatePieceLayer piece)).lineEndWellFormed link) := by
  obtain ⟨source, rfl⟩ :=
    (equation588CandidateLayerCutLinkEquiv sequence piece).symm.surjective link
  rw [Equiv.apply_symm_apply, equation588CandidateLayerCutLinkEquiv_symm]
  have first := equation588TaggedLink_piece_eq_first
    (sequence := sequence) ⟨piece, source⟩
  change piece = equation588FirstPositiveLayer ell at first
  subst piece
  apply (Sym2.map.injective
    (equation588PieceLineToCandidateRaw_injective sequence
      (equation588FirstPositiveLayer ell)))
  rw [Sym2.map_map]
  have forgetting := (equation588CandidateMoleculeData sequence).layerCutInitialLinkData_linkLines_forget
    (equation588CandidateMoleculeData_wellFormed sequence)
    (equation588CandidatePieceLayer (equation588FirstPositiveLayer ell))
    (equation588PieceLinkEquivCandidateLayerLink sequence
      (equation588FirstPositiveLayer ell) source)
  have global := equation588Candidate_linkLines sequence
    (equation588TaggedLinkEquivIdentity sequence
      ⟨equation588FirstPositiveLayer ell, source⟩)
  have decoded : equation588CandidateRawLinkEquivFirstPieceLink sequence
      (equation588TaggedLinkEquivIdentity sequence
        ⟨equation588FirstPositiveLayer ell, source⟩) = source := by
    change equation588TaggedLinkEquivFirstPieceLink sequence
      ((equation588TaggedLinkEquivIdentity sequence).symm
        (equation588TaggedLinkEquivIdentity sequence
          ⟨equation588FirstPositiveLayer ell, source⟩)) = source
    rw [Equiv.symm_apply_apply]
    rfl
  rw [decoded] at global
  have erase : (fun line => equation588PieceLineToCandidateRaw sequence
      (equation588FirstPositiveLayer ell)
      (equation588CandidateLayerCutLineEquiv sequence
        (equation588FirstPositiveLayer ell) line)) =
      (fun line => (((equation588CandidateMoleculeData sequence).layerCutLineEquivIdentity
        (equation588CandidatePieceLayer (equation588FirstPositiveLayer ell))).symm line).1) :=
    funext (equation588CandidateLayerCutLineEquiv_encoded sequence
      (equation588FirstPositiveLayer ell))
  change Sym2.map (equation588PieceLineToCandidateRaw sequence
      (equation588FirstPositiveLayer ell)) _ =
    Sym2.map (fun line => equation588PieceLineToCandidateRaw sequence
      (equation588FirstPositiveLayer ell)
      (equation588CandidateLayerCutLineEquiv sequence
        (equation588FirstPositiveLayer ell) line)) _
  rw [erase]
  exact global.symm.trans forgetting.symm


/-- The complete stored physical bounds agree, not merely their lengths. -/
private theorem equation588CandidateLayerCut_bounds :
    ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).layers.bounds =
        (sequence.pieces piece).1.data.layers.bounds := by
  have single := equation588Piece_singleLayerAt sequence piece
  cases boundsEq : (sequence.pieces piece).1.data.layers.bounds with
  | mk lower upper interval =>
      have lowerEq : lower = piece.1 := by simpa only [boundsEq] using single.1
      have upperEq : upper = piece.1 := by simpa only [boundsEq] using single.2
      subst lower
      subst upper
      rfl

/-- Every actual local line retains its source's stored start layer. -/
private theorem equation588CandidateLayerCut_startLayer
    (line : ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.Line) :
    ((sequence.pieces piece).1.data.layers.startLayer
        (equation588CandidateLayerCutLineEquiv sequence piece line)).1 =
      (((equation588CandidateMoleculeData sequence).layerCutMoleculeData
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer piece)).layers.startLayer line).1 := by
  rcases equation588Piece_singleLayerAt sequence piece with ⟨lowest, highest⟩
  have lower := AtomLayer.lower_le ((sequence.pieces piece).1.data.layers.startLayer
    (equation588CandidateLayerCutLineEquiv sequence piece line))
  have upper := AtomLayer.le_upper ((sequence.pieces piece).1.data.layers.startLayer
    (equation588CandidateLayerCutLineEquiv sequence piece line))
  change _ = piece.1
  omega

/-- The local root predicate is exactly the source piece's root predicate. -/
private theorem equation588CandidateLayerCut_isRootLine_iff
    (line : ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.Line) :
    ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).layers.IsRootLine line ↔
        (sequence.pieces piece).1.data.layers.IsRootLine
          (equation588CandidateLayerCutLineEquiv sequence piece line) := by
  obtain ⟨sourceLine, rfl⟩ :=
    (equation588CandidateLayerCutLineEquiv sequence piece).symm.surjective line
  rw [Equiv.apply_symm_apply, equation588CandidateLayerCutLineEquiv_symm]
  change ((equation588CandidateMoleculeData sequence).layerCutLayerData
    (equation588CandidateMoleculeData_wellFormed sequence)
    (equation588CandidatePieceLayer piece)
    ((equation588CandidateMoleculeData sequence).layerCutInitialLinkCount
      (equation588CandidatePieceLayer piece))).IsRootLine _ ↔ _
  rw [MoleculeData.layerCutLayerData_isRootLine_naming_iff]
  exact equation588PieceLineToCandidateRaw_crosses_iff_isRoot sequence piece sourceLine

/-- The full finish constructor and physical index are preserved. Together
with the proved bounds equality this is exact stored finish preservation. -/
private theorem equation588CandidateLayerCut_finishLayer
    (line : ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.Line) :
    FinishLayer.exactCode ((sequence.pieces piece).1.data.layers.finishLayer
        (equation588CandidateLayerCutLineEquiv sequence piece line)) =
      FinishLayer.exactCode
        (((equation588CandidateMoleculeData sequence).layerCutMoleculeData
          (equation588CandidateMoleculeData_wellFormed sequence)
          (equation588CandidatePieceLayer piece)).layers.finishLayer line) := by
  obtain ⟨sourceLine, rfl⟩ :=
    (equation588CandidateLayerCutLineEquiv sequence piece).symm.surjective line
  rw [Equiv.apply_symm_apply, equation588CandidateLayerCutLineEquiv_symm]
  change _ = FinishLayer.exactCode
    (((equation588CandidateMoleculeData sequence).layerCutLayerData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)
      ((equation588CandidateMoleculeData sequence).layerCutInitialLinkCount
        (equation588CandidatePieceLayer piece))).finishLayer _)
  rw [MoleculeData.layerCutLayerData_finishLayer_naming]
  change _ = FinishLayer.exactCode
    (if (equation588CandidateLayerData sequence).LineCrossesAt
        (equation588PieceLineToCandidateRaw sequence piece sourceLine)
        (equation588CandidatePieceLayer piece) then FinishLayer.rootSentinel
      else FinishLayer.physical _)
  cases sourceFinish : (sequence.pieces piece).1.data.layers.finishLayer sourceLine with
  | physical last =>
      have notCrossing : ¬ (equation588CandidateLayerData sequence).LineCrossesAt
          (equation588PieceLineToCandidateRaw sequence piece sourceLine)
          (equation588CandidatePieceLayer piece) := by
        intro crossing
        have root := (equation588PieceLineToCandidateRaw_crosses_iff_isRoot
          sequence piece sourceLine).mp crossing
        change (sequence.pieces piece).1.data.layers.finishLayer sourceLine = .rootSentinel at root
        rw [sourceFinish] at root
        cases root
      rw [ite_eq_right notCrossing]
      change some last.1 = some piece.1
      rcases equation588Piece_singleLayerAt sequence piece with ⟨lowest, highest⟩
      have lower := AtomLayer.lower_le last
      have upper := AtomLayer.le_upper last
      congr 1
      omega
  | rootSentinel =>
      have crossing := (equation588PieceLineToCandidateRaw_crosses_iff_isRoot
        sequence piece sourceLine).mpr sourceFinish
      rw [ite_eq_left crossing]
      rfl

private theorem candidate_full
    (full : ∀ piece, (sequence.pieces piece).1.data.IsFull) :
    (equation588CandidateMoleculeData sequence).IsFull := by
  apply (equation588CandidateRawIncidence sequence).isFull_iff_no_fixedEnd.mpr
  intro edge
  obtain ⟨slot, rfl⟩ := (equation588GlobalEdgeSlotEquivIdentity sequence).surjective edge
  rw [equation588CandidateRawIncidence_edgeForm_naming]
  rcases slot with source | bond | empty
  · exact ((sequence.pieces source.1.1).1.data.incidence.isFull_iff_no_fixedEnd.mp
      (full source.1.1)) source.1.2
  · simp only [equation588GlobalEdgeSlotForm_bond, ne_eq, reduceCtorEq, not_false_eq_true]
  · simp only [equation588GlobalEdgeSlotForm_allEmpty, ne_eq, reduceCtorEq, not_false_eq_true]

private theorem rawIso
    (full : ∀ piece, (sequence.pieces piece).1.data.IsFull) :
    ∃ raw : RawIncidenceIso (cut sequence piece).incidence (sequence.pieces piece).1.data.incidence,
      raw.lineEquiv = equation588CandidateLayerCutLineEquiv sequence piece ∧
      raw.linkEquiv = equation588CandidateLayerCutLinkEquiv sequence piece := by
  let source := cut sequence piece
  let target := (sequence.pieces piece).1.data
  have sourceWF := (equation588CandidateMoleculeData sequence).layerCutMoleculeData_wellFormed
    (equation588CandidateMoleculeData_wellFormed sequence) (equation588CandidatePieceLayer piece)
  have targetWF := (sequence.pieces piece).1.wellFormed
  obtain ⟨atoms, ports, lines, kinds, sides, portAtoms, sameEdges, portOwners, onLine, linesEq⟩ :=
    Section5PieceReplay.nativeCut_sourcePiece_carriers sequence piece
  change lines = equation588CandidateLayerCutLineEquiv sequence piece at linesEq
  subst lines
  let lines := equation588CandidateLayerCutLineEquiv sequence piece
  have freeLines (line : source.incidence.Line) :
      (¬ ∃ atom, source.incidence.AtomOnLine atom line) ↔
        ¬ ∃ atom, target.incidence.AtomOnLine atom (lines line) := by
    constructor
    · intro absent present
      obtain ⟨atom, incident⟩ := present
      obtain ⟨original, rfl⟩ := atoms.surjective atom
      exact absent ⟨original, (onLine original line).mp incident⟩
    · intro absent present
      obtain ⟨atom, incident⟩ := present
      exact absent ⟨atoms atom, (onLine atom line).mpr incident⟩
  let emptyLines := Equiv.subtypeEquiv
    (p := fun line : source.incidence.Line => ¬ ∃ atom, source.incidence.AtomOnLine atom line)
    (q := fun line : target.incidence.Line => ¬ ∃ atom, target.incidence.AtomOnLine atom line)
    lines freeLines
  let emptyEdges := (originalAtomFreeLineEquivEmptyEdge _ sourceWF.linePathWellFormed).symm.trans
    (emptyLines.trans (originalAtomFreeLineEquivEmptyEdge _ targetWF.linePathWellFormed))
  let edges := RawIncidence.edgeEquivOfPortKernelAndEmptyEdges _ _
    sourceWF.linePathWellFormed targetWF.linePathWellFormed ports sameEdges emptyEdges
  have edgeAt (port : source.incidence.Port) :
      edges (source.incidence.portEdge port) = target.incidence.portEdge (ports port) :=
    RawIncidence.edgeEquivOfPortKernelAndEmptyEdges_portEdge _ _
      sourceWF.linePathWellFormed targetWF.linePathWellFormed ports sameEdges emptyEdges port
  have owners (edge : source.incidence.Edge) :
      target.incidence.lineOfEdge (edges edge) = lines (source.incidence.lineOfEdge edge) := by
    by_cases empty : source.incidence.edgeForm edge = .emptyEnd
    · have read := RawIncidence.edgeEquivOfPortKernelAndEmptyEdges_empty _ _
        sourceWF.linePathWellFormed targetWF.linePathWellFormed ports sameEdges emptyEdges ⟨edge, empty⟩
      change edges edge = (emptyEdges ⟨edge, empty⟩).1 at read
      rw [read]
      change target.incidence.lineOfEdge
        (originalAtomFreeLineEquivEmptyEdge _ targetWF.linePathWellFormed
          ⟨lines (source.incidence.lineOfEdge edge), _⟩).1 = _
      exact originalAtomFreeLineEquivEmptyEdge_owner _ targetWF.linePathWellFormed _
    · obtain ⟨port, rfl⟩ := (RawIncidence.edge_ne_emptyEnd_iff_exists_port _
        sourceWF.linePathWellFormed edge).mp empty
      rw [edgeAt]
      exact portOwners port
  have incident (atom : source.incidence.Atom) (edge : source.incidence.Edge) (side : Side) :
      source.incidence.EdgeAtAtomOnSide atom side edge ↔
        target.incidence.EdgeAtAtomOnSide (atoms atom) side (edges edge) := by
    rw [source.incidence.edgeAtAtomOnSide_iff, target.incidence.edgeAtAtomOnSide_iff]
    constructor
    · rintro ⟨port, atomEq, sideEq, edgeEq⟩
      exact ⟨ports port, (portAtoms port).trans (congrArg atoms atomEq),
        (sides port).trans sideEq, (edgeAt port).symm.trans (congrArg edges edgeEq)⟩
    · rintro ⟨port, atomEq, sideEq, edgeEq⟩
      obtain ⟨port, rfl⟩ := ports.surjective port
      exact ⟨port, atoms.injective ((portAtoms port).symm.trans atomEq),
        (sides port).symm.trans sideEq, edges.injective ((edgeAt port).trans edgeEq)⟩
  let raw := fullRawIncidenceIsoOfIncidenceWithLinks sourceWF targetWF
    ((equation588CandidateMoleculeData sequence).toy_layerCut_isFull
      (equation588CandidateMoleculeData_wellFormed sequence) (candidate_full sequence full)
      (equation588CandidatePieceLayer piece)) (full piece)
    atoms edges lines (equation588CandidateLayerCutLinkEquiv sequence piece) kinds owners incident
  exact ⟨raw, rfl, rfl⟩

/-- The original full structural source, including its genuine exceptional
terminal, has a COMPLETE cut/piece isomorphism. The constructed map retains
the original line embeddings and every original tagged initial-link identity;
no regular terminal, target isomorphism or geometric gate is assumed. -/
theorem full_nativeCut_sourcePiece_dataIso
    (full : ∀ piece, (sequence.pieces piece).1.data.IsFull) :
    ∃ iso : MoleculeDataIso
      ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
        (equation588CandidateMoleculeData_wellFormed sequence) (equation588CandidatePieceLayer piece))
      (sequence.pieces piece).1.data,
      (∀ line, equation588PieceLineToCandidateRaw sequence piece (iso.incidenceIso.lineEquiv line) =
        (((equation588CandidateMoleculeData sequence).layerCutLineEquivIdentity
          (equation588CandidatePieceLayer piece)).symm line).1) ∧
      (∀ link, equation588TaggedLinkEquivIdentity sequence ⟨piece, iso.incidenceIso.linkEquiv link⟩ =
        (((equation588CandidateMoleculeData sequence).layerCutInitialLinkEquivIdentity
          (equation588CandidatePieceLayer piece)).symm link).1) := by
  obtain ⟨raw, lineEq, linkEq⟩ := rawIso sequence piece full
  let iso : MoleculeDataIso (cut sequence piece) (sequence.pieces piece).1.data := {
    incidenceIso := raw
    bounds_eq := equation588CandidateLayerCut_bounds sequence piece
    atomLayer_map := by
      intro atom
      rcases equation588Piece_singleLayerAt sequence piece with ⟨lowest, highest⟩
      have lower := AtomLayer.lower_le ((sequence.pieces piece).1.data.layers.atomLayer (raw.atomEquiv atom))
      have upper := AtomLayer.le_upper ((sequence.pieces piece).1.data.layers.atomLayer (raw.atomEquiv atom))
      change _ = piece.1
      omega
    startLayer_map := by
      intro line
      rw [lineEq]
      exact equation588CandidateLayerCut_startLayer sequence piece line
    finishLayer_map := by
      intro line
      rw [lineEq]
      exact equation588CandidateLayerCut_finishLayer sequence piece line
    linkEnds_map := by
      intro link
      apply (RawIncidenceIso.linkEnds_map_iff_linkLines_map raw _ _
        ((equation588CandidateMoleculeData sequence).layerCutMoleculeData_wellFormed
          (equation588CandidateMoleculeData_wellFormed sequence) (equation588CandidatePieceLayer piece)).lineEndWellFormed
        (sequence.pieces piece).1.wellFormed.lineEndWellFormed link).mpr
      rw [lineEq, linkEq]
      exact equation588CandidateLayerCut_linkLines sequence piece link }
  refine ⟨iso, ?_, ?_⟩
  · intro line
    change equation588PieceLineToCandidateRaw sequence piece (raw.lineEquiv line) = _
    rw [lineEq]
    exact equation588CandidateLayerCutLineEquiv_encoded sequence piece line
  · intro link
    change equation588TaggedLinkEquivIdentity sequence ⟨piece, raw.linkEquiv link⟩ = _
    rw [linkEq]
    obtain ⟨original, rfl⟩ := (equation588CandidateLayerCutLinkEquiv sequence piece).symm.surjective link
    rw [Equiv.apply_symm_apply, equation588CandidateLayerCutLinkEquiv_symm, Equiv.symm_apply_apply]
    rfl

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5ExceptionalTerminalCut

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5ExceptionalTerminalCut
open Boltzmann.Molecule

/-- Full actual pieces give the full original structural candidate used by
the gain-preserving error target. This is the existing edge-slot proof. -/
theorem full_structuralCandidate_isFull
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence : Section15StructuralSequence parameters ell H)
    (full : ∀ piece, (sequence.pieces piece).1.data.IsFull) :
    (equation588CandidateMoleculeData sequence).IsFull :=
  candidate_full sequence full

end Boltzmann.HardSphere.Section15StructuralEngine.Section5ExceptionalTerminalCut
