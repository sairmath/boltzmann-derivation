module

public import Boltzmann.HardSphere.Section5InitialGainStructuralGluing
public import Boltzmann.HardSphere.Section15ExceptionalSequenceSource
public import Boltzmann.HardSphere.Section15TerminalAnchoredRoots
public import Boltzmann.HardSphere.Equation588CandidateAtomLayerEquiv
public import Boltzmann.HardSphere.ExactDefinition57Definition320ErrorFBaseBridge
public import Boltzmann.Molecule.LayerCSkeletonBondCAnchors

/-!
# Actual error-terminal splice and complete error qualification

Locked source: Definition 5.7(3b), (5.88), and the error reconstruction
after (5.95), arXiv:2408.07818v3, printed pages 41, 57--59.
The existing structural splice inserts the supplied genuine error terminal
above the original regular lower pieces. Its source membership supplies
its layer and literal root labels internally; no terminal regularity,
terminal root-descent, final representative, or cut isomorphism is assumed.

Private carrier proofs decode the actual structural engine's ports and
atoms, derive adjacency in both directions, and construct complete
component and C-cluster equivalences including atom-free lines. The
existing terminal-anchored labeling preserves the literal terminal roots.
The actual top inherits unique component saturation and both cluster caps
from the source. Its C-skeleton multigraph is constructed with the exact
maximal-segment edges and both endpoint laws, preserving loops and parallel
bonds. The displayed root cardinality bound supplies the remaining retained
top cap. The complete multi-layer exact error predicate then follows from
the original lower source qualifications, lower root caps, and first-piece
initial-link forest/support conditions. Layer B, both forests, and strictly
lower layer D are transported through actual incidence and endpoint maps;
no target clause is supplied. Physical support, integral inequalities and
equality of the bounded and full error families are not asserted. The
engine is unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5ErrorSplice

open Boltzmann.Molecule Section15StructuralEngine
open Boltzmann.Combinatorics
noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

private theorem equation588CandidateRaw_atomOnLine_encoded_iff
    (sequence : Section15StructuralSequence parameters ell H)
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

private def equation588PieceExactLayerLineEquiv
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1) :
    (sequence.pieces piece).1.data.ExactLayerLine
        (sequence.pieces piece).1.data.layers.bounds.top ≃
      (equation588CandidateMoleculeData sequence).ExactLayerLine
        (equation588CandidatePieceLayer (ell := ell) piece) :=
  (definition57320LineEquiv
    (equation588Piece_singleLayerAt sequence piece)).symm.trans
      (equation588PieceLineEquivCandidateLinesOccurringAt sequence piece)

@[simp] private theorem equation588PieceExactLayerLineEquiv_value
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (line : (sequence.pieces piece).1.data.ExactLayerLine
      (sequence.pieces piece).1.data.layers.bounds.top) :
    (equation588PieceExactLayerLineEquiv sequence piece line).1 =
      equation588PieceLineToCandidateRaw sequence piece line.1 := rfl

@[simp] private theorem equation588CandidateRawAtom_kind
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (atom : (sequence.pieces piece).1.data.incidence.Atom) :
    (equation588CandidateRawIncidence sequence).atomKind
        (equation588CandidateRawAtom piece atom) =
      (sequence.pieces piece).1.data.incidence.atomKind atom := by
  exact equation588CandidateRawIncidence_atomKind_naming sequence ⟨piece, atom⟩

private theorem equation588ExactLayerAdjacent_iff
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (first second : (sequence.pieces piece).1.data.ExactLayerLine
      (sequence.pieces piece).1.data.layers.bounds.top) :
    (equation588CandidateMoleculeData sequence).ExactLayerAdjacent
        (equation588CandidatePieceLayer (ell := ell) piece)
        (equation588PieceExactLayerLineEquiv sequence piece first)
        (equation588PieceExactLayerLineEquiv sequence piece second) ↔
      (sequence.pieces piece).1.data.ExactLayerAdjacent
        (sequence.pieces piece).1.data.layers.bounds.top first second := by
  constructor
  · rintro ⟨atom, layerEqual, firstOnLine, secondOnLine⟩
    obtain ⟨sourceAtom, rawEqual⟩ :=
      (equation588PieceAtomEquivCandidateAtomsAt sequence piece).surjective
        ⟨atom, (LayerData.mem_atomsAt _ _ _).mpr layerEqual⟩
    have atomName : equation588CandidateRawAtom piece sourceAtom = atom :=
      congrArg Subtype.val rawEqual
    refine ⟨sourceAtom,
      definition57320_atomLayer_eq_top
        (equation588Piece_singleLayerAt sequence piece) sourceAtom, ?_, ?_⟩
    · apply (equation588CandidateRaw_atomOnLine_encoded_iff
        sequence piece sourceAtom first.1).mp
      rwa [atomName]
    · apply (equation588CandidateRaw_atomOnLine_encoded_iff
        sequence piece sourceAtom second.1).mp
      rwa [atomName]
  · rintro ⟨atom, _layerEqual, firstOnLine, secondOnLine⟩
    refine ⟨equation588CandidateRawAtom piece atom, ?_, ?_, ?_⟩
    · exact equation588PieceAtomEquivCandidateAtomsAt_layer sequence piece atom
    · exact (equation588CandidateRaw_atomOnLine_encoded_iff
        sequence piece atom first.1).mpr firstOnLine
    · exact (equation588CandidateRaw_atomOnLine_encoded_iff
        sequence piece atom second.1).mpr secondOnLine

private theorem equation588ExactLayerCAdjacent_iff
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (first second : (sequence.pieces piece).1.data.ExactLayerLine
      (sequence.pieces piece).1.data.layers.bounds.top) :
    (equation588CandidateMoleculeData sequence).ExactLayerCAdjacent
        (equation588CandidatePieceLayer (ell := ell) piece)
        (equation588PieceExactLayerLineEquiv sequence piece first)
        (equation588PieceExactLayerLineEquiv sequence piece second) ↔
      (sequence.pieces piece).1.data.ExactLayerCAdjacent
        (sequence.pieces piece).1.data.layers.bounds.top first second := by
  constructor
  · rintro ⟨atom, layerEqual, kindEqual, firstOnLine, secondOnLine⟩
    obtain ⟨sourceAtom, rawEqual⟩ :=
      (equation588PieceAtomEquivCandidateAtomsAt sequence piece).surjective
        ⟨atom, (LayerData.mem_atomsAt _ _ _).mpr layerEqual⟩
    have atomName : equation588CandidateRawAtom piece sourceAtom = atom :=
      congrArg Subtype.val rawEqual
    refine ⟨sourceAtom,
      definition57320_atomLayer_eq_top
        (equation588Piece_singleLayerAt sequence piece) sourceAtom, ?_, ?_, ?_⟩
    · rw [← equation588CandidateRawAtom_kind sequence piece, atomName]
      exact kindEqual
    · apply (equation588CandidateRaw_atomOnLine_encoded_iff
        sequence piece sourceAtom first.1).mp
      rwa [atomName]
    · apply (equation588CandidateRaw_atomOnLine_encoded_iff
        sequence piece sourceAtom second.1).mp
      rwa [atomName]
  · rintro ⟨atom, _layerEqual, kindEqual, firstOnLine, secondOnLine⟩
    refine ⟨equation588CandidateRawAtom piece atom, ?_, ?_, ?_, ?_⟩
    · exact equation588PieceAtomEquivCandidateAtomsAt_layer sequence piece atom
    · exact (equation588CandidateRawAtom_kind sequence piece atom).trans
        kindEqual
    · exact (equation588CandidateRaw_atomOnLine_encoded_iff
        sequence piece atom first.1).mpr firstOnLine
    · exact (equation588CandidateRaw_atomOnLine_encoded_iff
        sequence piece atom second.1).mpr secondOnLine

private theorem equation588EqvGen_map
    {source target : Type*}
    {sourceRelation : source → source → Prop}
    {targetRelation : target → target → Prop}
    (map : source → target)
    (preserves : ∀ first second,
      sourceRelation first second → targetRelation (map first) (map second))
    {first second : source}
    (connected : Relation.EqvGen sourceRelation first second) :
    Relation.EqvGen targetRelation (map first) (map second) := by
  induction connected with
  | rel first second adjacent =>
      exact Relation.EqvGen.rel _ _ (preserves first second adjacent)
  | refl => exact Relation.EqvGen.refl _
  | symm first second _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans first second third _ _ firstIH secondIH =>
      exact Relation.EqvGen.trans _ _ _ firstIH secondIH

private theorem equation588EqvGen_equiv_iff
    {source target : Type*}
    {sourceRelation : source → source → Prop}
    {targetRelation : target → target → Prop}
    (bridge : source ≃ target)
    (preserves : ∀ first second,
      targetRelation (bridge first) (bridge second) ↔ sourceRelation first second)
    (first second : source) :
    Relation.EqvGen targetRelation (bridge first) (bridge second) ↔
      Relation.EqvGen sourceRelation first second := by
  constructor
  · intro connected
    have reflects : ∀ left right,
        targetRelation left right →
          sourceRelation (bridge.symm left) (bridge.symm right) := by
      intro left right adjacent
      apply (preserves (bridge.symm left) (bridge.symm right)).mp
      simpa only [bridge.apply_symm_apply] using adjacent
    have result := equation588EqvGen_map bridge.symm reflects connected
    simpa only [bridge.symm_apply_apply] using result
  · exact equation588EqvGen_map bridge (fun left right => (preserves left right).mpr)

private theorem equation588ExactSameLayerComponent_iff
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (first second : (sequence.pieces piece).1.data.ExactLayerLine
      (sequence.pieces piece).1.data.layers.bounds.top) :
    (equation588CandidateMoleculeData sequence).ExactSameLayerComponent
        (equation588CandidatePieceLayer (ell := ell) piece)
        (equation588PieceExactLayerLineEquiv sequence piece first)
        (equation588PieceExactLayerLineEquiv sequence piece second) ↔
      (sequence.pieces piece).1.data.ExactSameLayerComponent
        (sequence.pieces piece).1.data.layers.bounds.top first second :=
  equation588EqvGen_equiv_iff
    (equation588PieceExactLayerLineEquiv sequence piece)
    (equation588ExactLayerAdjacent_iff sequence piece) first second

private theorem equation588ExactSameLayerCluster_iff
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (first second : (sequence.pieces piece).1.data.ExactLayerLine
      (sequence.pieces piece).1.data.layers.bounds.top) :
    (equation588CandidateMoleculeData sequence).ExactSameLayerCluster
        (equation588CandidatePieceLayer (ell := ell) piece)
        (equation588PieceExactLayerLineEquiv sequence piece first)
        (equation588PieceExactLayerLineEquiv sequence piece second) ↔
      (sequence.pieces piece).1.data.ExactSameLayerCluster
        (sequence.pieces piece).1.data.layers.bounds.top first second :=
  equation588EqvGen_equiv_iff
    (equation588PieceExactLayerLineEquiv sequence piece)
    (equation588ExactLayerCAdjacent_iff sequence piece) first second

private def equation588ExactLayerComponentEquiv
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1) :
    (sequence.pieces piece).1.data.ExactLayerComponent
        (sequence.pieces piece).1.data.layers.bounds.top ≃
      (equation588CandidateMoleculeData sequence).ExactLayerComponent
        (equation588CandidatePieceLayer (ell := ell) piece) :=
  Quotient.congr (equation588PieceExactLayerLineEquiv sequence piece)
    fun first second =>
      (equation588ExactSameLayerComponent_iff sequence piece first second).symm

private def equation588ExactLayerClusterEquiv
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1) :
    (sequence.pieces piece).1.data.ExactLayerCluster
        (sequence.pieces piece).1.data.layers.bounds.top ≃
      (equation588CandidateMoleculeData sequence).ExactLayerCluster
        (equation588CandidatePieceLayer (ell := ell) piece) :=
  Quotient.congr (equation588PieceExactLayerLineEquiv sequence piece)
    fun first second =>
      (equation588ExactSameLayerCluster_iff sequence piece first second).symm

@[simp] private theorem equation588ExactLayerComponentEquiv_componentOfLine
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (line : (sequence.pieces piece).1.data.ExactLayerLine
      (sequence.pieces piece).1.data.layers.bounds.top) :
    equation588ExactLayerComponentEquiv sequence piece
        ((sequence.pieces piece).1.data.exactLayerComponentOfLine
          (sequence.pieces piece).1.data.layers.bounds.top line) =
      (equation588CandidateMoleculeData sequence).exactLayerComponentOfLine
        (equation588CandidatePieceLayer (ell := ell) piece)
        (equation588PieceExactLayerLineEquiv sequence piece line) := rfl

@[simp] private theorem equation588ExactLayerClusterEquiv_clusterOfLine
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (line : (sequence.pieces piece).1.data.ExactLayerLine
      (sequence.pieces piece).1.data.layers.bounds.top) :
    equation588ExactLayerClusterEquiv sequence piece
        ((sequence.pieces piece).1.data.exactLayerClusterOfLine
          (sequence.pieces piece).1.data.layers.bounds.top line) =
      (equation588CandidateMoleculeData sequence).exactLayerClusterOfLine
        (equation588CandidatePieceLayer (ell := ell) piece)
        (equation588PieceExactLayerLineEquiv sequence piece line) := rfl

private theorem equation588ExactLayerComponentEquiv_clusterOwner
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (cluster : (sequence.pieces piece).1.data.ExactLayerCluster
      (sequence.pieces piece).1.data.layers.bounds.top) :
    equation588ExactLayerComponentEquiv sequence piece
        ((sequence.pieces piece).1.data.exactLayerClusterToComponent
          (sequence.pieces piece).1.data.layers.bounds.top cluster) =
      (equation588CandidateMoleculeData sequence).exactLayerClusterToComponent
        (equation588CandidatePieceLayer (ell := ell) piece)
        (equation588ExactLayerClusterEquiv sequence piece cluster) := by
  refine Quotient.inductionOn cluster ?_
  intro line
  rfl

private def equation588ExactLayerClusterLineEquiv
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (cluster : (sequence.pieces piece).1.data.ExactLayerCluster
      (sequence.pieces piece).1.data.layers.bounds.top) :
    {line // line ∈ (sequence.pieces piece).1.data.exactLayerClusterLines
        (sequence.pieces piece).1.data.layers.bounds.top cluster} ≃
      {line // line ∈ (equation588CandidateMoleculeData sequence).exactLayerClusterLines
        (equation588CandidatePieceLayer (ell := ell) piece)
        (equation588ExactLayerClusterEquiv sequence piece cluster)} :=
  (equation588PieceExactLayerLineEquiv sequence piece).subtypeEquiv
    fun line => by
      rw [MoleculeData.mem_exactLayerClusterLines,
        MoleculeData.mem_exactLayerClusterLines,
        ← equation588ExactLayerClusterEquiv_clusterOfLine]
      exact (equation588ExactLayerClusterEquiv sequence piece).injective.eq_iff.symm

private theorem equation588ExactLayerClusterParticleNumber_map
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (cluster : (sequence.pieces piece).1.data.ExactLayerCluster
      (sequence.pieces piece).1.data.layers.bounds.top) :
    (sequence.pieces piece).1.data.exactLayerClusterParticleNumber
        (sequence.pieces piece).1.data.layers.bounds.top cluster =
      (equation588CandidateMoleculeData sequence).exactLayerClusterParticleNumber
        (equation588CandidatePieceLayer (ell := ell) piece)
        (equation588ExactLayerClusterEquiv sequence piece cluster) := by
  classical
  simpa only [Fintype.card_coe, MoleculeData.exactLayerClusterParticleNumber] using
    Fintype.card_congr
      (equation588ExactLayerClusterLineEquiv sequence piece cluster)

private def equation588ExactLayerClustersInComponentEquiv
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (component : (sequence.pieces piece).1.data.ExactLayerComponent
      (sequence.pieces piece).1.data.layers.bounds.top) :
    {cluster // cluster ∈ (sequence.pieces piece).1.data.exactLayerClustersInComponent
        (sequence.pieces piece).1.data.layers.bounds.top component} ≃
      {cluster // cluster ∈
        (equation588CandidateMoleculeData sequence).exactLayerClustersInComponent
          (equation588CandidatePieceLayer (ell := ell) piece)
          (equation588ExactLayerComponentEquiv sequence piece component)} :=
  (equation588ExactLayerClusterEquiv sequence piece).subtypeEquiv
    fun cluster => by
      rw [MoleculeData.mem_exactLayerClustersInComponent,
        MoleculeData.mem_exactLayerClustersInComponent,
        ← equation588ExactLayerComponentEquiv_clusterOwner]
      exact (equation588ExactLayerComponentEquiv sequence piece).injective.eq_iff.symm

private theorem equation588ExactLayerComponentClusterNumber_map
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (component : (sequence.pieces piece).1.data.ExactLayerComponent
      (sequence.pieces piece).1.data.layers.bounds.top) :
    (sequence.pieces piece).1.data.exactLayerComponentClusterNumber
        (sequence.pieces piece).1.data.layers.bounds.top component =
      (equation588CandidateMoleculeData sequence).exactLayerComponentClusterNumber
        (equation588CandidatePieceLayer (ell := ell) piece)
        (equation588ExactLayerComponentEquiv sequence piece component) := by
  classical
  simpa only [Fintype.card_coe, MoleculeData.exactLayerComponentClusterNumber] using
    Fintype.card_congr
      (equation588ExactLayerClustersInComponentEquiv sequence piece component)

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

private def equation588PieceLayerCAtomToCandidate
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (atom : (sequence.pieces piece).1.data.LayerCAtom
      (sequence.pieces piece).1.data.layers.bounds.top) :
    (equation588CandidateMoleculeData sequence).LayerCAtom
      (equation588CandidatePieceLayer (ell := ell) piece) :=
  ⟨⟨equation588CandidateRawAtom piece atom.1.1,
    (equation588CandidateRawIncidence_atomKind_naming sequence ⟨piece, atom.1.1⟩).trans
      atom.1.2⟩,
    equation588PieceAtomEquivCandidateAtomsAt_layer sequence piece atom.1.1⟩

private def equation588PieceLayerCAtomEquiv
    (sequence : Section15StructuralSequence parameters ell H)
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

@[simp] private theorem equation588PieceLayerCAtomEquiv_value
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (atom : (sequence.pieces piece).1.data.LayerCAtom
      (sequence.pieces piece).1.data.layers.bounds.top) :
    (equation588PieceLayerCAtomEquiv sequence piece atom).1.1 =
      equation588CandidateRawAtom piece atom.1.1 := rfl

private theorem equation588LayerCSkeletonBond_forward_exists
    (sequence : Section15StructuralSequence parameters ell H)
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

private theorem equation588LayerCSkeletonBond_reverse_exists
    (sequence : Section15StructuralSequence parameters ell H)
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

private def equation588LayerCSkeletonBondToCandidate
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (bond : (sequence.pieces piece).1.data.LayerCSkeletonBond
      (sequence.pieces piece).1.wellFormed
      (sequence.pieces piece).1.data.layers.bounds.top) :
    (equation588CandidateMoleculeData sequence).LayerCSkeletonBond
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer (ell := ell) piece) :=
  Classical.choose (equation588LayerCSkeletonBond_forward_exists sequence piece bond)

private theorem equation588LayerCSkeletonBondToCandidate_firstEdge_represents
    (sequence : Section15StructuralSequence parameters ell H)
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

private theorem equation588LayerCSkeletonBondToCandidate_lastEdge_represents
    (sequence : Section15StructuralSequence parameters ell H)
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

private def equation588LayerCSkeletonBondEquiv
    (sequence : Section15StructuralSequence parameters ell H)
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

@[simp] private theorem equation588LayerCSkeletonBondEquiv_lowerEndpoint
    (sequence : Section15StructuralSequence parameters ell H)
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

@[simp] private theorem equation588LayerCSkeletonBondEquiv_upperEndpoint
    (sequence : Section15StructuralSequence parameters ell H)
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


private theorem equation588ExactLayerClusterOfCAtom_map
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (atom : (sequence.pieces piece).1.data.LayerCAtom
      (sequence.pieces piece).1.data.layers.bounds.top) :
    (equation588CandidateMoleculeData sequence).exactLayerClusterOfCAtom
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer (ell := ell) piece)
        (equation588PieceLayerCAtomEquiv sequence piece atom) =
      equation588ExactLayerClusterEquiv sequence piece
        ((sequence.pieces piece).1.data.exactLayerClusterOfCAtom
          (sequence.pieces piece).1.wellFormed
          (sequence.pieces piece).1.data.layers.bounds.top atom) := by
  let sourceLine := (sequence.pieces piece).1.data.exactLayerCAtomLine
    (sequence.pieces piece).1.wellFormed
    (sequence.pieces piece).1.data.layers.bounds.top atom
  have sourceIncidence := (sequence.pieces piece).1.data.atomOnLine_exactLayerCAtomLine
    (sequence.pieces piece).1.wellFormed
    (sequence.pieces piece).1.data.layers.bounds.top atom
  have targetIncidence : (equation588CandidateMoleculeData sequence).incidence.AtomOnLine
      (equation588PieceLayerCAtomEquiv sequence piece atom).1.1
      (equation588PieceLineToCandidateRaw sequence piece sourceLine.1) :=
    (equation588CandidateRaw_atomOnLine_encoded_iff
      sequence piece atom.1.1 sourceLine.1).mpr sourceIncidence
  change _ = equation588ExactLayerClusterEquiv sequence piece
    ((sequence.pieces piece).1.data.exactLayerClusterOfLine
      (sequence.pieces piece).1.data.layers.bounds.top sourceLine)
  rw [equation588ExactLayerClusterEquiv_clusterOfLine]
  exact ((equation588CandidateMoleculeData sequence).exactLayerClusterOfLine_eq_clusterOfCAtom
    (equation588CandidateMoleculeData_wellFormed sequence)
    (equation588CandidatePieceLayer (ell := ell) piece)
    (equation588PieceLayerCAtomEquiv sequence piece atom)
    (equation588PieceLineToCandidateRaw sequence piece sourceLine.1) targetIncidence).symm

private def equation588ExactLayerClusterCAtomEquiv
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (cluster : (sequence.pieces piece).1.data.ExactLayerCluster
      (sequence.pieces piece).1.data.layers.bounds.top) :
    (sequence.pieces piece).1.data.ExactLayerClusterCAtom
        (sequence.pieces piece).1.wellFormed
        (sequence.pieces piece).1.data.layers.bounds.top cluster ≃
      (equation588CandidateMoleculeData sequence).ExactLayerClusterCAtom
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer (ell := ell) piece)
        (equation588ExactLayerClusterEquiv sequence piece cluster) :=
  Equiv.subtypeEquiv (equation588PieceLayerCAtomEquiv sequence piece)
    fun atom => by
      rw [equation588ExactLayerClusterOfCAtom_map]
      exact (equation588ExactLayerClusterEquiv sequence piece).injective.eq_iff.symm

private def equation588ExactLayerClusterBondEquiv
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (cluster : (sequence.pieces piece).1.data.ExactLayerCluster
      (sequence.pieces piece).1.data.layers.bounds.top) :
    (sequence.pieces piece).1.data.ExactLayerClusterBond
        (sequence.pieces piece).1.wellFormed
        (sequence.pieces piece).1.data.layers.bounds.top cluster ≃
      (equation588CandidateMoleculeData sequence).ExactLayerClusterBond
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer (ell := ell) piece)
        (equation588ExactLayerClusterEquiv sequence piece cluster) :=
  Equiv.subtypeEquiv (equation588LayerCSkeletonBondEquiv sequence piece)
    fun bond => by
      rw [equation588LayerCSkeletonBondEquiv_lowerEndpoint,
        equation588ExactLayerClusterOfCAtom_map]
      exact (equation588ExactLayerClusterEquiv sequence piece).injective.eq_iff.symm

private def equation588ExactLayerClusterBondMultigraphIso
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (cluster : (sequence.pieces piece).1.data.ExactLayerCluster
      (sequence.pieces piece).1.data.layers.bounds.top) :
    FiniteUndirectedMultigraphIso
      ((sequence.pieces piece).1.data.exactLayerClusterBondMultigraph
        (sequence.pieces piece).1.wellFormed
        (sequence.pieces piece).1.data.layers.bounds.top cluster)
      ((equation588CandidateMoleculeData sequence).exactLayerClusterBondMultigraph
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer (ell := ell) piece)
        (equation588ExactLayerClusterEquiv sequence piece cluster)) where
  vertexEquiv := equation588ExactLayerClusterCAtomEquiv sequence piece cluster
  edgeEquiv := equation588ExactLayerClusterBondEquiv sequence piece cluster
  endpoints_map bond := by
    apply Sym2.eq_iff.mpr
    left
    constructor
    · apply Subtype.ext
      exact equation588LayerCSkeletonBondEquiv_lowerEndpoint sequence piece bond.1
    · apply Subtype.ext
      exact equation588LayerCSkeletonBondEquiv_upperEndpoint sequence piece bond.1

private theorem equation588ExactLayerClusterRecollisionNumber_map
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (cluster : (sequence.pieces piece).1.data.ExactLayerCluster
      (sequence.pieces piece).1.data.layers.bounds.top) :
    (sequence.pieces piece).1.data.exactLayerClusterRecollisionNumber
        (sequence.pieces piece).1.wellFormed
        (sequence.pieces piece).1.data.layers.bounds.top cluster =
      (equation588CandidateMoleculeData sequence).exactLayerClusterRecollisionNumber
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer (ell := ell) piece)
        (equation588ExactLayerClusterEquiv sequence piece cluster) :=
  (equation588ExactLayerClusterBondMultigraphIso sequence piece cluster).circuitRank_eq

private theorem equation588CandidateRaw_parent_encoded_iff
    (sequence :
      Section15StructuralSequence parameters ell H)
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

private theorem equation588CandidateRaw_bondAdjacent_encoded_iff
    (sequence :
      Section15StructuralSequence parameters ell H)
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

private theorem equation588PieceAtom_mem_topLayer
    (sequence :
      Section15StructuralSequence parameters ell H)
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
private def equation588PieceLayerAtomEquiv
    (sequence :
      Section15StructuralSequence parameters ell H)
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

@[simp] private theorem equation588PieceLayerAtomEquiv_value
    (sequence :
      Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (atom : (sequence.pieces piece).1.data.incidence.AtomIn
      ((sequence.pieces piece).1.data.layers.atomsAt
        (sequence.pieces piece).1.data.layers.bounds.top)) :
    (equation588PieceLayerAtomEquiv sequence piece atom).1 =
      equation588CandidateRawAtom piece atom.1 :=
  rfl

private theorem equation588PieceLayerAtom_bondAdjacent_iff
    (sequence :
      Section15StructuralSequence parameters ell H)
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

private theorem equation588SameBondComponentWithin_toCandidate
    (sequence :
      Section15StructuralSequence parameters ell H)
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

private theorem equation588SameBondComponentWithin_ofCandidate
    (sequence :
      Section15StructuralSequence parameters ell H)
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

private theorem equation588SameBondComponentWithin_iff
    (sequence :
      Section15StructuralSequence parameters ell H)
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
private def equation588LayerComponentEquiv
    (sequence :
      Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1) :
    (sequence.pieces piece).1.data.LayerComponent
        (sequence.pieces piece).1.data.layers.bounds.top ≃
      (equation588CandidateMoleculeData sequence).LayerComponent
        (equation588CandidatePieceLayer (ell := ell) piece) :=
  Quotient.congr (equation588PieceLayerAtomEquiv sequence piece)
    fun first second =>
      (equation588SameBondComponentWithin_iff
        sequence piece first second).symm

@[simp] private theorem equation588LayerComponentEquiv_atomBondComponent
    (sequence :
      Section15StructuralSequence parameters ell H)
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

private theorem equation588LinesConnectedVia_iff
    (sequence : Section15StructuralSequence parameters ell H)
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
private theorem equation588LineMeetsLayerComponent_iff
    (sequence : Section15StructuralSequence parameters ell H)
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

private theorem equation588Candidate_lineIncident_iff
    (sequence : Section15StructuralSequence parameters ell H)
    (link : (equation588CandidateRawIncidence sequence).Link)
    (line : (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Line) :
    (equation588CandidateMoleculeData sequence).links.LineIncident
        (equation588CandidateMoleculeData_wellFormed sequence).lineEndWellFormed
        link (equation588FirstPieceLineToCandidateRaw sequence line) ↔
      (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.links.LineIncident
        (sequence.pieces (equation588FirstPositiveLayer ell)).1.wellFormed.lineEndWellFormed
        (equation588CandidateRawLinkEquivFirstPieceLink sequence link) line := by
  unfold InitialLinkData.LineIncident
  rw [equation588Candidate_linkLines]
  change equation588FirstPieceLineToCandidateRaw sequence line ∈
      Sym2.map (equation588FirstPieceLineToCandidateRaw sequence)
        ((sequence.pieces (equation588FirstPositiveLayer ell)).1.data.links.linkLines
          (sequence.pieces (equation588FirstPositiveLayer ell)).1.wellFormed.lineEndWellFormed
          (equation588CandidateRawLinkEquivFirstPieceLink sequence link)) ↔ _
  rw [Sym2.mem_map]
  constructor
  · rintro ⟨source, hsource, equal⟩
    have sourceEqual := equation588FirstPieceLineToCandidateRaw_injective equal
    rwa [sourceEqual] at hsource
  · intro hline
    exact ⟨line, hline, rfl⟩

private theorem equation588Candidate_lineHasInitialLink_iff
    (sequence : Section15StructuralSequence parameters ell H)
    (line : (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Line) :
    (equation588CandidateMoleculeData sequence).LineHasInitialLink
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588FirstPieceLineToCandidateRaw sequence line) ↔
      (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.LineHasInitialLink
        (sequence.pieces (equation588FirstPositiveLayer ell)).1.wellFormed line := by
  constructor
  · rintro ⟨link, incident⟩
    exact ⟨equation588CandidateRawLinkEquivFirstPieceLink sequence link,
      (equation588Candidate_lineIncident_iff sequence link line).1 incident⟩
  · rintro ⟨link, incident⟩
    refine ⟨(equation588CandidateRawLinkEquivFirstPieceLink sequence).symm link,
      (equation588Candidate_lineIncident_iff sequence _ line).2 ?_⟩
    simpa using incident

private theorem equation588FirstPiece_line_mem_bottom
    (sequence : Section15StructuralSequence parameters ell H)
    (line : (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Line) :
    line ∈ (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.layers.linesOccurringAt
      (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.layers.bounds.bottom := by
  have single := equation588Piece_singleLayerAt sequence (equation588FirstPositiveLayer ell)
  have bottomEqual :
      (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.layers.bounds.bottom =
        (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.layers.bounds.top := by
    apply Subtype.ext
    exact single.1.trans single.2.symm
  rw [bottomEqual]
  exact definition57320_line_mem_top single line

private def equation588BottomLayerLineEquiv
    (sequence : Section15StructuralSequence parameters ell H) :
    (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.BottomLayerLine ≃
      (equation588CandidateMoleculeData sequence).BottomLayerLine where
  toFun line := equation588PieceLineEquivCandidateLinesOccurringAt sequence
    (equation588FirstPositiveLayer ell) line.1
  invFun line :=
    ⟨(equation588PieceLineEquivCandidateLinesOccurringAt sequence
      (equation588FirstPositiveLayer ell)).symm line,
      equation588FirstPiece_line_mem_bottom sequence _⟩
  left_inv line := by
    apply Subtype.ext
    exact (equation588PieceLineEquivCandidateLinesOccurringAt sequence
      (equation588FirstPositiveLayer ell)).left_inv line.1
  right_inv line := (equation588PieceLineEquivCandidateLinesOccurringAt sequence
    (equation588FirstPositiveLayer ell)).right_inv line

@[simp] private theorem equation588BottomLayerLineEquiv_value
    (sequence : Section15StructuralSequence parameters ell H)
    (line : (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.BottomLayerLine) :
    (equation588BottomLayerLineEquiv sequence line).1 =
      equation588FirstPieceLineToCandidateRaw sequence line.1 := rfl

private theorem equation588BottomInitialLinkJoins_iff
    (sequence : Section15StructuralSequence parameters ell H)
    (link : (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Link)
    (first second : (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.BottomLayerLine) :
    (equation588CandidateMoleculeData sequence).BottomInitialLinkJoins
        (equation588CandidateMoleculeData_wellFormed sequence)
        ((equation588CandidateRawLinkEquivFirstPieceLink sequence).symm link)
        (equation588BottomLayerLineEquiv sequence first)
        (equation588BottomLayerLineEquiv sequence second) ↔
      (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.BottomInitialLinkJoins
        (sequence.pieces (equation588FirstPositiveLayer ell)).1.wellFormed
        link first second := by
  unfold MoleculeData.BottomInitialLinkJoins
  rw [equation588Candidate_linkLines, Equiv.apply_symm_apply,
    equation588BottomLayerLineEquiv_value,
    equation588BottomLayerLineEquiv_value, ← Sym2.map_mk]
  exact (Sym2.map.injective equation588FirstPieceLineToCandidateRaw_injective).eq_iff

private def equation588BottomInitialLinkEdgeEquiv
    (sequence : Section15StructuralSequence parameters ell H) :
    (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.BottomInitialLinkEdge
        (sequence.pieces (equation588FirstPositiveLayer ell)).1.wellFormed ≃
      (equation588CandidateMoleculeData sequence).BottomInitialLinkEdge
        (equation588CandidateMoleculeData_wellFormed sequence) :=
  Equiv.subtypeEquiv (equation588CandidateRawLinkEquivFirstPieceLink sequence).symm
    fun link => iff_of_true
      ((sequence.pieces (equation588FirstPositiveLayer ell)).1.data
        |>.isBottomInitialLinkEdge_of_ellLo_eq_one
          (sequence.pieces (equation588FirstPositiveLayer ell)).1.wellFormed
          (equation588Piece_singleLayerAt sequence (equation588FirstPositiveLayer ell)).1 link)
      ((equation588CandidateMoleculeData sequence).isBottomInitialLinkEdge_of_ellLo_eq_one
        (equation588CandidateMoleculeData_wellFormed sequence) rfl _)

private def equation588BottomInitialLinkMultigraphIso
    (sequence : Section15StructuralSequence parameters ell H) :
    FiniteUndirectedMultigraphIso
      ((sequence.pieces (equation588FirstPositiveLayer ell)).1.data.bottomInitialLinkMultigraph
        (sequence.pieces (equation588FirstPositiveLayer ell)).1.wellFormed)
      ((equation588CandidateMoleculeData sequence).bottomInitialLinkMultigraph
        (equation588CandidateMoleculeData_wellFormed sequence)) where
  vertexEquiv := equation588BottomLayerLineEquiv sequence
  edgeEquiv := equation588BottomInitialLinkEdgeEquiv sequence
  endpoints_map edge := by
    change (equation588CandidateMoleculeData sequence).bottomInitialLinkEndpoints
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588BottomInitialLinkEdgeEquiv sequence edge) =
      Sym2.map (equation588BottomLayerLineEquiv sequence)
        ((sequence.pieces (equation588FirstPositiveLayer ell)).1.data.bottomInitialLinkEndpoints
          (sequence.pieces (equation588FirstPositiveLayer ell)).1.wellFormed edge)
    generalize hp : (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.bottomInitialLinkEndpoints
      (sequence.pieces (equation588FirstPositiveLayer ell)).1.wellFormed edge = pair
    induction pair using Sym2.inductionOn with
    | _ first second =>
        rw [Sym2.map_mk]
        apply ((equation588CandidateMoleculeData sequence).bottomInitialLinkEndpoints_eq_iff
          (equation588CandidateMoleculeData_wellFormed sequence) _ _ _).2
        apply (equation588BottomInitialLinkJoins_iff sequence edge.1 first second).2
        exact ((sequence.pieces (equation588FirstPositiveLayer ell)).1.data.bottomInitialLinkEndpoints_eq_iff
          (sequence.pieces (equation588FirstPositiveLayer ell)).1.wellFormed edge first second).1 hp

theorem equation588BottomInitialLinkGraphIsForest_iff
    (sequence : Section15StructuralSequence parameters ell H) :
    (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.BottomInitialLinkGraphIsForest
        (sequence.pieces (equation588FirstPositiveLayer ell)).1.wellFormed ↔
      (equation588CandidateMoleculeData sequence).BottomInitialLinkGraphIsForest
        (equation588CandidateMoleculeData_wellFormed sequence) :=
  (equation588BottomInitialLinkMultigraphIso sequence).isForest_iff

private def equation588PieceLayerOAtomToCandidate
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (atom : (sequence.pieces piece).1.data.LayerOAtom
      (sequence.pieces piece).1.data.layers.bounds.top) :
    (equation588CandidateMoleculeData sequence).LayerOAtom
      (equation588CandidatePieceLayer (ell := ell) piece) :=
  ⟨⟨equation588CandidateRawAtom piece atom.1.1,
    (equation588CandidateRawAtom_kind sequence piece atom.1.1).trans
      atom.1.2⟩,
    equation588PieceAtomEquivCandidateAtomsAt_layer sequence piece atom.1.1⟩

private def equation588PieceLayerOAtomEquiv
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1) :
    (sequence.pieces piece).1.data.LayerOAtom
        (sequence.pieces piece).1.data.layers.bounds.top ≃
      (equation588CandidateMoleculeData sequence).LayerOAtom
        (equation588CandidatePieceLayer (ell := ell) piece) :=
  Equiv.ofBijective (equation588PieceLayerOAtomToCandidate sequence piece)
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
      have kind : (sequence.pieces piece).1.data.incidence.atomKind sourceAtom = .O := by
        rw [← equation588CandidateRawAtom_kind sequence piece, atomName]
        exact atom.1.2
      refine ⟨⟨⟨sourceAtom, kind⟩,
        definition57320_atomLayer_eq_top
          (equation588Piece_singleLayerAt sequence piece) sourceAtom⟩, ?_⟩
      exact Subtype.ext (Subtype.ext atomName)⟩

@[simp] private theorem equation588PieceLayerOAtomEquiv_value
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (atom : (sequence.pieces piece).1.data.LayerOAtom
      (sequence.pieces piece).1.data.layers.bounds.top) :
    (equation588PieceLayerOAtomEquiv sequence piece atom).1.1 =
      equation588CandidateRawAtom piece atom.1.1 := rfl

private def equation588ExactLayerOBottomPortEquiv
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (atom : (sequence.pieces piece).1.data.LayerOAtom
      (sequence.pieces piece).1.data.layers.bounds.top) :
    (sequence.pieces piece).1.data.ExactLayerOBottomPort
        (sequence.pieces piece).1.data.layers.bounds.top atom ≃
      (equation588CandidateMoleculeData sequence).ExactLayerOBottomPort
        (equation588CandidatePieceLayer (ell := ell) piece)
        (equation588PieceLayerOAtomEquiv sequence piece atom) :=
  equation588LocalAtomPortSideFiberEquivCandidateRaw
    (sequence := sequence) ⟨piece, atom.1.1⟩ .bottom

@[simp] private theorem equation588ExactLayerOBottomPortEquiv_value
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (atom : (sequence.pieces piece).1.data.LayerOAtom
      (sequence.pieces piece).1.data.layers.bounds.top)
    (port : (sequence.pieces piece).1.data.ExactLayerOBottomPort
      (sequence.pieces piece).1.data.layers.bounds.top atom) :
    (equation588ExactLayerOBottomPortEquiv sequence piece atom port).1 =
      equation588CandidateRawPort piece port.1 := rfl

private theorem equation588ExactLayerOBottomPortEquiv_lineOwner
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (atom : (sequence.pieces piece).1.data.LayerOAtom
      (sequence.pieces piece).1.data.layers.bounds.top)
    (port : (sequence.pieces piece).1.data.ExactLayerOBottomPort
      (sequence.pieces piece).1.data.layers.bounds.top atom) :
    (equation588CandidateRawIncidence sequence).lineOfEdge
        ((equation588CandidateRawIncidence sequence).portEdge
          (equation588ExactLayerOBottomPortEquiv sequence piece atom port).1) =
      equation588PieceLineToCandidateRaw sequence piece
        ((sequence.pieces piece).1.data.incidence.lineOfEdge
          ((sequence.pieces piece).1.data.incidence.portEdge port.1)) := by
  rw [equation588ExactLayerOBottomPortEquiv_value,
    equation588CandidateRawPort_edge,
    equation588CandidateRawPortTargetEdge_owner]
  rfl

private theorem equation588ExactLayerClusterOfOBottomPort_map
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (atom : (sequence.pieces piece).1.data.LayerOAtom
      (sequence.pieces piece).1.data.layers.bounds.top)
    (port : (sequence.pieces piece).1.data.ExactLayerOBottomPort
      (sequence.pieces piece).1.data.layers.bounds.top atom) :
    (equation588CandidateMoleculeData sequence).exactLayerClusterOfOBottomPort
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer (ell := ell) piece)
        (equation588PieceLayerOAtomEquiv sequence piece atom)
        (equation588ExactLayerOBottomPortEquiv sequence piece atom port) =
      equation588ExactLayerClusterEquiv sequence piece
        ((sequence.pieces piece).1.data.exactLayerClusterOfOBottomPort
          (sequence.pieces piece).1.wellFormed
          (sequence.pieces piece).1.data.layers.bounds.top atom port) := by
  unfold MoleculeData.exactLayerClusterOfOBottomPort
  rw [equation588ExactLayerClusterEquiv_clusterOfLine]
  congr 1
  apply Subtype.ext
  exact equation588ExactLayerOBottomPortEquiv_lineOwner sequence piece atom port

private def equation588BottomPortPairToCandidate
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (atom : (sequence.pieces piece).1.data.LayerOAtom
      (sequence.pieces piece).1.data.layers.bounds.top)
    (pair : (sequence.pieces piece).1.data.incidence.BottomPortPair atom.1.1) :
    (equation588CandidateRawIncidence sequence).BottomPortPair
      (equation588PieceLayerOAtomEquiv sequence piece atom).1.1 := by
  classical
  let bridge := equation588ExactLayerOBottomPortEquiv sequence piece atom
  let first := bridge ⟨pair.first, pair.first_mem⟩
  let second := bridge ⟨pair.second, pair.second_mem⟩
  refine {
    first := first.1
    second := second.1
    first_ne_second := ?_
    exact_ports := ?_
  }
  · intro equal
    have sourceEqual := bridge.injective (Subtype.ext equal)
    exact pair.first_ne_second (congrArg Subtype.val sourceEqual)
  · ext port
    constructor
    · intro belongs
      obtain ⟨sourcePort, equal⟩ := bridge.surjective ⟨port, belongs⟩
      have sourceBelongs : sourcePort.1 ∈ ({pair.first, pair.second} :
          Finset (sequence.pieces piece).1.data.incidence.Port) := by
        simpa only [pair.exact_ports] using sourcePort.2
      rcases Finset.mem_insert.mp sourceBelongs with firstEqual | secondBelongs
      · apply Finset.mem_insert.mpr
        left
        have subtypeEqual : sourcePort = ⟨pair.first, pair.first_mem⟩ :=
          Subtype.ext firstEqual
        have portEqual := congrArg Subtype.val equal
        rw [subtypeEqual] at portEqual
        exact portEqual.symm
      · apply Finset.mem_insert.mpr
        right
        apply Finset.mem_singleton.mpr
        have secondEqual := Finset.mem_singleton.mp secondBelongs
        have subtypeEqual : sourcePort = ⟨pair.second, pair.second_mem⟩ :=
          Subtype.ext secondEqual
        have portEqual := congrArg Subtype.val equal
        rw [subtypeEqual] at portEqual
        exact portEqual.symm
    · intro belongs
      rcases Finset.mem_insert.mp belongs with firstEqual | secondBelongs
      · rw [firstEqual]
        exact first.2
      · rw [Finset.mem_singleton.mp secondBelongs]
        exact second.2

private theorem equation588ExactLayerAuxiliaryClusterEndpoints_map
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (atom : (sequence.pieces piece).1.data.LayerOAtom
      (sequence.pieces piece).1.data.layers.bounds.top) :
    (equation588CandidateMoleculeData sequence).exactLayerAuxiliaryClusterEndpoints
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer (ell := ell) piece)
        (equation588PieceLayerOAtomEquiv sequence piece atom) =
      Sym2.map (equation588ExactLayerClusterEquiv sequence piece)
        ((sequence.pieces piece).1.data.exactLayerAuxiliaryClusterEndpoints
          (sequence.pieces piece).1.wellFormed
          (sequence.pieces piece).1.data.layers.bounds.top atom) := by
  let pair := (sequence.pieces piece).1.data.incidence.bottomPortPair
    (sequence.pieces piece).1.wellFormed.atomsHaveTwoBottomPorts atom.1.1
  rw [MoleculeData.exactLayerAuxiliaryClusterEndpoints_eq_pair
      _ _ _ _ (equation588BottomPortPairToCandidate sequence piece atom pair),
    MoleculeData.exactLayerAuxiliaryClusterEndpoints_eq_pair _ _ _ _ pair]
  change Sym2.mk
      ((equation588CandidateMoleculeData sequence).exactLayerClusterOfOBottomPort
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer (ell := ell) piece)
        (equation588PieceLayerOAtomEquiv sequence piece atom)
        (equation588ExactLayerOBottomPortEquiv sequence piece atom
          ⟨pair.first, pair.first_mem⟩))
      ((equation588CandidateMoleculeData sequence).exactLayerClusterOfOBottomPort
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer (ell := ell) piece)
        (equation588PieceLayerOAtomEquiv sequence piece atom)
        (equation588ExactLayerOBottomPortEquiv sequence piece atom
          ⟨pair.second, pair.second_mem⟩)) = _
  rw [equation588ExactLayerClusterOfOBottomPort_map,
    equation588ExactLayerClusterOfOBottomPort_map]
  rfl

private def equation588ExactLayerAuxiliaryClusterGraphIso
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1) :
    FiniteUndirectedMultigraphIso
      ((sequence.pieces piece).1.data.exactLayerAuxiliaryClusterMultigraph
        (sequence.pieces piece).1.wellFormed
        (sequence.pieces piece).1.data.layers.bounds.top)
      ((equation588CandidateMoleculeData sequence).exactLayerAuxiliaryClusterMultigraph
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer (ell := ell) piece)) where
  vertexEquiv := equation588ExactLayerClusterEquiv sequence piece
  edgeEquiv := equation588PieceLayerOAtomEquiv sequence piece
  endpoints_map := equation588ExactLayerAuxiliaryClusterEndpoints_map sequence piece

theorem equation588ExactLayerClusterGraphForest_iff
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1) :
    (sequence.pieces piece).1.data.ExactLayerClusterGraphIsForest
        (sequence.pieces piece).1.wellFormed
        (sequence.pieces piece).1.data.layers.bounds.top ↔
      (equation588CandidateMoleculeData sequence).ExactLayerClusterGraphIsForest
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer (ell := ell) piece) :=
  (equation588ExactLayerAuxiliaryClusterGraphIso sequence piece).isForest_iff

private theorem equation588PieceLine_mem_candidateCrossing_of_sourceCrossing
    (sequence :
      Section15StructuralSequence parameters ell H)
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
private def equation588PieceIndexEquivCandidateLayer :
    PositiveCumulantLayerIndex ell.1 ≃
      AtomLayer (equation588CandidateLayerBounds (ell := ell)) where
  toFun := equation588CandidatePieceLayer (ell := ell)
  invFun layer := ⟨layer.1, layer.2⟩
  left_inv piece := by rfl
  right_inv layer := by rfl

@[simp] private theorem equation588PieceIndexEquivCandidateLayer_apply
    (piece : PositiveCumulantLayerIndex ell.1) :
    equation588PieceIndexEquivCandidateLayer piece =
      equation588CandidatePieceLayer (ell := ell) piece := rfl

/-- The complete corrected Definition 3.20(1b) holds at the candidate
physical layer of every selected source piece. -/
theorem equation588Candidate_definition320ClauseBAt_piece
    (sequence :
      Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (hsource : (sequence.pieces piece).1.data.Definition320ClauseBAt
      (sequence.pieces piece).1.wellFormed (sequence.pieces piece).1.data.layers.bounds.top) :
    (equation588CandidateMoleculeData sequence).Definition320ClauseBAt
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer (ell := ell) piece) := by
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


private theorem equation588PieceLineToCandidateRaw_interface_eq
    (sequence : Section15StructuralSequence parameters ell H)
    (current next : PositiveCumulantLayerIndex ell.1)
    (hnext : current.1 + 1 = next.1)
    (line : RootLine (sequence.pieces current).1.data.layers) :
    equation588PieceLineToCandidateRaw sequence current line.1 =
      equation588PieceLineToCandidateRaw sequence next
        (sequence.interfaceLineEquiv current next hnext line).1 := by
  exact congrArg (equation588PushoutLineEquivIdentity sequence)
    (equation588PushoutLineMk_interface_eq sequence current next hnext line)

private theorem equation588PieceLine_mem_previousCandidateCrossing
    (sequence : Section15StructuralSequence parameters ell H)
    (current next : PositiveCumulantLayerIndex ell.1)
    (hnext : current.1 + 1 = next.1)
    (line : (sequence.pieces next).1.data.incidence.Line)
    (hline : line ∈ (sequence.pieces next).1.labels.linesLabeledBy
      (sequence.roots (equation587PreviousRootIndex next))) :
    equation588PieceLineToCandidateRaw sequence next line ∈
      (equation588CandidateLayerData sequence).linesCrossingAt
        (equation588CandidatePieceLayer (ell := ell) current) := by
  have hcurrent : line ∈ (sequence.pieces next).1.labels.linesLabeledBy
      (sequence.roots (equation587CurrentRootIndex current)) := by
    rw [equation587CurrentRootIndex_eq_previousRootIndex_of_succ
      current next hnext]
    exact hline
  let previousRoot := (sequence.interfaceLineEquiv current next hnext).symm
    ⟨line, hcurrent⟩
  have hname : equation588PieceLineToCandidateRaw sequence current previousRoot.1 =
      equation588PieceLineToCandidateRaw sequence next line := by
    rw [equation588PieceLineToCandidateRaw_interface_eq
      sequence current next hnext previousRoot]
    exact congrArg (equation588PieceLineToCandidateRaw sequence next)
      (congrArg Subtype.val
        ((sequence.interfaceLineEquiv current next hnext).apply_symm_apply
          ⟨line, hcurrent⟩))
  rw [← hname]
  exact (equation588RootLineEquivCandidateLinesCrossingAt
    sequence current previousRoot).2

theorem equation588Candidate_definition320ClauseDAbove_piece
    (sequence : Section15StructuralSequence parameters ell H)
    (current next : PositiveCumulantLayerIndex ell.1)
    (hnext : current.1 + 1 = next.1)
    (sourceDescent : Definition514RootDescendsIntoLabels (sequence.pieces next).1
      (sequence.roots (equation587PreviousRootIndex next))) :
    (equation588CandidateMoleculeData sequence).Definition320ClauseDAbove
      (equation588CandidatePieceLayer (ell := ell) next)
      (equation588CandidatePieceLayer (ell := ell) current) := by
  refine ⟨hnext, ?_⟩
  intro candidateLine hcandidateLine
  let sourceRoot := (equation588RootLineEquivCandidateLinesCrossingAt
    sequence next).symm ⟨candidateLine, hcandidateLine⟩
  have hsourceName : equation588PieceLineToCandidateRaw sequence next sourceRoot.1 =
      candidateLine := congrArg Subtype.val
    ((equation588RootLineEquivCandidateLinesCrossingAt
      sequence next).apply_symm_apply ⟨candidateLine, hcandidateLine⟩)
  have hdescends :=
    (definition514RootDescendsInto_iff_remark515
      (sequence.pieces next).1.data
      ((sequence.pieces next).1.labels.linesLabeledBy
        (sequence.roots (equation587PreviousRootIndex next)))).mp
      sourceDescent.2
  have hsourceRoot : sourceRoot.1 ∈ (sequence.pieces next).1.data.layers.rootLines :=
    ((sequence.pieces next).1.data.layers.mem_rootLines sourceRoot.1).2 sourceRoot.2
  rcases hdescends sourceRoot.1 hsourceRoot with hother | hprevious | hself
  · rcases hother with ⟨otherRoot, hotherRoot, hne, hconnected⟩
    left
    refine ⟨equation588PieceLineToCandidateRaw sequence next otherRoot, ?_, ?_, ?_⟩
    · exact (equation588RootLineEquivCandidateLinesCrossingAt sequence next
        ⟨otherRoot, ((sequence.pieces next).1.data.layers.mem_rootLines
          otherRoot).1 hotherRoot⟩).2
    · rw [← hsourceName]
      exact fun heq => hne
        (equation588PieceLineToCandidateRaw_injective sequence next heq)
    · rw [← hsourceName]
      apply (equation588LinesConnectedVia_iff
        sequence next sourceRoot.1 otherRoot).2
      rwa [definition57320_atomsAt_top_eq_atomFinset
        (equation588Piece_singleLayerAt sequence next)]
  · rcases hprevious with ⟨previousLine, hpreviousLine, hconnected⟩
    right
    left
    refine ⟨equation588PieceLineToCandidateRaw sequence next previousLine,
      equation588PieceLine_mem_previousCandidateCrossing
        sequence current next hnext previousLine hpreviousLine, ?_⟩
    rw [← hsourceName]
    apply (equation588LinesConnectedVia_iff
      sequence next sourceRoot.1 previousLine).2
    rwa [definition57320_atomsAt_top_eq_atomFinset
      (equation588Piece_singleLayerAt sequence next)]
  · right
    right
    rw [← hsourceName]
    exact equation588PieceLine_mem_previousCandidateCrossing
      sequence current next hnext sourceRoot.1 hself


private theorem structural_clauseDBottom
    (sequence : Section15StructuralSequence parameters ell H)
    (firstDescent : Definition514RootDescendsInto
      (sequence.pieces (equation588FirstPositiveLayer ell)).1.data
      (linesWithInitialLink (sequence.pieces (equation588FirstPositiveLayer ell)).1)) :
    (equation588CandidateMoleculeData sequence).Definition320ClauseDBottom
      (equation588CandidateMoleculeData_wellFormed sequence) := by
  let first := equation588FirstPositiveLayer ell
  intro candidateLine hcandidateLine
  let sourceRoot := (equation588RootLineEquivCandidateLinesCrossingAt
    sequence first).symm ⟨candidateLine, hcandidateLine⟩
  have hsourceName : equation588PieceLineToCandidateRaw sequence first sourceRoot.1 =
      candidateLine := congrArg Subtype.val
    ((equation588RootLineEquivCandidateLinesCrossingAt
      sequence first).apply_symm_apply ⟨candidateLine, hcandidateLine⟩)
  have hdescends : Definition514Remark515Form (sequence.pieces first).1.data
      (linesWithInitialLink (sequence.pieces first).1) :=
    (definition514RootDescendsInto_iff_remark515 _ _).mp
      firstDescent
  have hsourceRoot : sourceRoot.1 ∈ (sequence.pieces first).1.data.layers.rootLines :=
    ((sequence.pieces first).1.data.layers.mem_rootLines sourceRoot.1).2 sourceRoot.2
  rcases hdescends sourceRoot.1 hsourceRoot with hother | hlinked | hself
  · rcases hother with ⟨otherRoot, hotherRoot, hne, hconnected⟩
    left
    refine ⟨equation588PieceLineToCandidateRaw sequence first otherRoot, ?_, ?_, ?_⟩
    · exact (equation588RootLineEquivCandidateLinesCrossingAt sequence first
        ⟨otherRoot, ((sequence.pieces first).1.data.layers.mem_rootLines
          otherRoot).1 hotherRoot⟩).2
    · rw [← hsourceName]
      exact fun heq => hne
        (equation588PieceLineToCandidateRaw_injective sequence first heq)
    · rw [← hsourceName]
      apply (equation588LinesConnectedVia_iff
        sequence first sourceRoot.1 otherRoot).2
      rwa [definition57320_atomsAt_top_eq_atomFinset
        (equation588Piece_singleLayerAt sequence first)]
  · rcases hlinked with ⟨linkedLine, hlinkedLine, hconnected⟩
    right
    left
    refine ⟨equation588PieceLineToCandidateRaw sequence first linkedLine, ?_, ?_⟩
    · exact (equation588Candidate_lineHasInitialLink_iff sequence linkedLine).2
        ((mem_linesWithInitialLink (sequence.pieces first).1 linkedLine).1 hlinkedLine)
    · rw [← hsourceName]
      apply (equation588LinesConnectedVia_iff
        sequence first sourceRoot.1 linkedLine).2
      rwa [definition57320_atomsAt_top_eq_atomFinset
        (equation588Piece_singleLayerAt sequence first)]
  · right
    right
    rw [← hsourceName]
    exact (equation588Candidate_lineHasInitialLink_iff sequence sourceRoot.1).2
      ((mem_linesWithInitialLink (sequence.pieces first).1 sourceRoot.1).1 hself)

theorem structural_regular_piece_clauseA
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (member : Definition57ExactIsFRepresentativeAtRoot
      (parameters.definition57ParametersAt (equation587AmbientPositiveLayer ell piece))
      piece.1 (sequence.roots (equation587CurrentRootIndex piece)) (sequence.pieces piece).1)
    (rootCap : (sequence.roots (equation587CurrentRootIndex piece)).card ≤ parameters.A piece.1) :
    MoleculeData.ExactDefinition320ClauseAAt (parameters.fParameters ell)
      (equation588CandidateMoleculeData sequence)
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece) := by
  let crossing := (equation588RootLineEquivCandidateLinesCrossingAt sequence piece).symm.trans
    ((LineLabeling.rootLineEquivRootLabelSet (sequence.pieces piece).1).trans
      (Equiv.subtypeEquiv (Equiv.refl ℕ) fun label => by
        change label ∈ (sequence.pieces piece).1.labels.rootLabelSet
            (sequence.pieces piece).1.data.layers ↔
          label ∈ sequence.roots (equation587CurrentRootIndex piece)
        rw [sequence.piece_rootLabelSet piece]))
  let bridge := definition57320CanonicalCarrierBridge (sequence.piece_singleLayer piece)
  refine ⟨?_, ?_, ?_⟩
  · have count := Fintype.card_congr crossing
    simp only [Fintype.card_coe] at count
    exact count.trans_le rootCap
  · intro component
    obtain ⟨original, rfl⟩ := (equation588ExactLayerComponentEquiv sequence piece).surjective component
    have cap := bridge.componentCap_to_definition320 member.2 original
    rw [equation588ExactLayerComponentClusterNumber_map sequence piece original] at cap
    exact cap
  · intro cluster
    obtain ⟨original, rfl⟩ := (equation588ExactLayerClusterEquiv sequence piece).surjective cluster
    have cap := bridge.clusterBounds_to_definition320 member.1.2.2.2.2.1 original
    rw [equation588ExactLayerClusterParticleNumber_map sequence piece original,
      equation588ExactLayerClusterRecollisionNumber_map sequence piece original] at cap
    exact cap

private theorem structural_error_terminal_top
    (sequence : Section15StructuralSequence parameters ell H)
    (member : Definition57ExactIsFErrorRepresentativeAtRoot
      (parameters.definition57ParametersAt ell) ell.1 H
      (sequence.pieces (equation587TerminalPositiveLayer ell)).1) :
    MoleculeData.ExactDefinition320TopErrorClauseA (parameters.fParameters ell)
        sequence.terminalAnchoredCandidate.data ∧
      ∀ cluster : sequence.terminalAnchoredCandidate.data.ExactLayerCluster
          sequence.terminalAnchoredCandidate.data.layers.bounds.top,
        sequence.terminalAnchoredCandidate.data.exactLayerClusterParticleNumber
          sequence.terminalAnchoredCandidate.data.layers.bounds.top cluster ≤
            parameters.Lambda ell.1 := by
  let piece := equation587TerminalPositiveLayer ell
  let source := (sequence.pieces piece).1
  let bridge := definition57320CanonicalCarrierBridge (sequence.piece_singleLayer piece)
  let components := bridge.componentEquiv.trans
    (equation588ExactLayerComponentEquiv sequence piece)
  have componentCount (component : Definition57ExactComponent source) :
      sequence.terminalAnchoredCandidate.data.exactLayerComponentClusterNumber
          sequence.terminalAnchoredCandidate.data.layers.bounds.top
          (components component) = definition57ExactComponentClusterNumber source component := by
    exact (equation588ExactLayerComponentClusterNumber_map sequence piece
      (bridge.componentEquiv component)).symm.trans
        (bridge.componentClusterNumber_map component).symm
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro component
    obtain ⟨original, rfl⟩ := components.surjective component
    rw [componentCount]
    exact member.2.1 original
  · obtain ⟨original, saturated, unique⟩ := member.2.2
    refine ⟨components original, ?_, ?_⟩
    · exact (componentCount original).trans saturated
    · intro other saturatedOther
      obtain ⟨otherSource, rfl⟩ := components.surjective other
      rw [componentCount] at saturatedOther
      exact congrArg components (unique otherSource saturatedOther)
  · intro cluster
    obtain ⟨original, rfl⟩ :=
      (equation588ExactLayerClusterEquiv sequence piece).surjective cluster
    have cap := (bridge.clusterBounds_to_definition320 member.1.2.2.2.2.1 original).1
    rw [equation588ExactLayerClusterParticleNumber_map sequence piece original] at cap
    exact cap

/-- The real exceptional splice of regular lower sources and a genuine
Definition-5.7 error terminal has the literal roots, unique saturated top
component and inherited top cluster particle caps. The terminal's layer
and root qualification are extracted from its source membership, and the
complete top component/cluster correspondence is constructed internally. -/
theorem actualErrorTerminalSplice_topComponent_and_particleCaps
    (roots : CumulantLayerIndex ell.1 → Finset ℕ)
    (terminalRoot : roots (section15StructuralTerminalIndex ell.1) = H)
    (lower : ∀ (k : PositiveCumulantLayerIndex ell.1), k.1 < ell.1 →
      Definition57ExactFAtRoot
        (parameters.definition57ParametersAt (equation587AmbientPositiveLayer ell k))
        k.1 (roots (equation587CurrentRootIndex k)))
    (lowerDescends : ∀ (k : PositiveCumulantLayerIndex ell.1) (before : k.1 < ell.1),
      Definition514RootDescendsIntoLabels (lower k before).1
        (roots (equation587PreviousRootIndex k)))
    (terminal : LabeledMolecule)
    (member : Definition57ExactIsFErrorRepresentativeAtRoot
      (parameters.definition57ParametersAt ell) ell.1 H terminal)
    (terminalPrevious : roots (equation587PreviousRootIndex
      (equation587TerminalPositiveLayer ell)) ⊆ terminal.labels.labelSet) :
    let sequence := section15ExceptionalSequence ell H roots terminalRoot lower lowerDescends
      terminal member.1.2.1 member.1.2.2.1 terminalPrevious
    let molecule := sequence.terminalAnchoredCandidate
    molecule.labels.rootLabelSet molecule.data.layers = H ∧
      MoleculeData.ExactDefinition320TopErrorClauseA (parameters.fParameters ell) molecule.data ∧
      ∀ cluster : molecule.data.ExactLayerCluster molecule.data.layers.bounds.top,
        molecule.data.exactLayerClusterParticleNumber molecule.data.layers.bounds.top cluster ≤
          parameters.Lambda ell.1 := by
  dsimp only
  let sequence := section15ExceptionalSequence ell H roots terminalRoot lower lowerDescends
    terminal member.1.2.1 member.1.2.2.1 terminalPrevious
  refine ⟨sequence.terminalAnchoredCandidate_rootLabelSet, ?_⟩
  apply structural_error_terminal_top sequence
  simpa only [sequence, section15ExceptionalSequence_piece_terminal] using member

private theorem structural_error_terminal_recollision
    (sequence : Section15StructuralSequence parameters ell H)
    (member : Definition57ExactIsFErrorRepresentativeAtRoot
      (parameters.definition57ParametersAt ell) ell.1 H
      (sequence.pieces (equation587TerminalPositiveLayer ell)).1)
    (cluster : sequence.terminalAnchoredCandidate.data.ExactLayerCluster
      sequence.terminalAnchoredCandidate.data.layers.bounds.top) :
    sequence.terminalAnchoredCandidate.data.exactLayerClusterRecollisionNumber
      sequence.terminalAnchoredCandidate.wellFormed
      sequence.terminalAnchoredCandidate.data.layers.bounds.top cluster ≤
        (parameters.Gamma : ℤ) := by
  let piece := equation587TerminalPositiveLayer ell
  let bridge := definition57320CanonicalCarrierBridge (sequence.piece_singleLayer piece)
  obtain ⟨original, rfl⟩ :=
    (equation588ExactLayerClusterEquiv sequence piece).surjective cluster
  have cap := (bridge.clusterBounds_to_definition320 member.1.2.2.2.2.1 original).2
  rw [equation588ExactLayerClusterRecollisionNumber_map sequence piece original] at cap
  exact cap

/-- The SAME genuine error-source splice satisfies the whole error top
clause and all three retained top caps. The root bound is the literal
cardinality restriction of (3.18); both cluster caps are proved through
the internally constructed complete component and C-skeleton transports.
Neither the final top caps nor a top-cut isomorphism is an input. -/
theorem actualErrorTerminalSplice_topErrorClause_and_retainedCaps
    (roots : CumulantLayerIndex ell.1 → Finset ℕ)
    (terminalRoot : roots (section15StructuralTerminalIndex ell.1) = H)
    (lower : ∀ (k : PositiveCumulantLayerIndex ell.1), k.1 < ell.1 →
      Definition57ExactFAtRoot
        (parameters.definition57ParametersAt (equation587AmbientPositiveLayer ell k))
        k.1 (roots (equation587CurrentRootIndex k)))
    (lowerDescends : ∀ (k : PositiveCumulantLayerIndex ell.1) (before : k.1 < ell.1),
      Definition514RootDescendsIntoLabels (lower k before).1
        (roots (equation587PreviousRootIndex k)))
    (terminal : LabeledMolecule)
    (member : Definition57ExactIsFErrorRepresentativeAtRoot
      (parameters.definition57ParametersAt ell) ell.1 H terminal)
    (terminalPrevious : roots (equation587PreviousRootIndex
      (equation587TerminalPositiveLayer ell)) ⊆ terminal.labels.labelSet)
    (rootBound : H.card ≤ parameters.A ell.1) :
    let sequence := section15ExceptionalSequence ell H roots terminalRoot lower lowerDescends
      terminal member.1.2.1 member.1.2.2.1 terminalPrevious
    let molecule := sequence.terminalAnchoredCandidate
    MoleculeData.ExactDefinition320TopErrorClauseA (parameters.fParameters ell) molecule.data ∧
      MoleculeData.ExactDefinition320TopErrorRetainedCaps (parameters.fParameters ell)
        molecule.data molecule.wellFormed := by
  dsimp only
  let sequence := section15ExceptionalSequence ell H roots terminalRoot lower lowerDescends
    terminal member.1.2.1 member.1.2.2.1 terminalPrevious
  have sourceMember : Definition57ExactIsFErrorRepresentativeAtRoot
      (parameters.definition57ParametersAt ell) ell.1 H
      (sequence.pieces (equation587TerminalPositiveLayer ell)).1 := by
    simpa only [sequence, section15ExceptionalSequence_piece_terminal] using member
  obtain ⟨top, particles⟩ := structural_error_terminal_top sequence sourceMember
  refine ⟨top, ?_, fun cluster => ⟨particles cluster,
    structural_error_terminal_recollision sequence sourceMember cluster⟩⟩
  rw [LayerData.linesCrossingAt_top_eq_rootLines]
  have rootCount : sequence.terminalAnchoredCandidate.data.layers.rootLines.card = H.card := by
    simpa only [LineLabeling.card_rootLabelSet, LayerData.rootLineNumber] using
      congrArg Finset.card sequence.terminalAnchoredCandidate_rootLabelSet
  exact rootCount.trans_le rootBound

/-- The actual error-terminal producer belongs to the ORIGINAL exact error
predicate and its bounded subcarrier. All layer clauses are derived from
the supplied original source pieces. The remaining source-side inputs are
the displayed lower root caps and the first piece's initial-link forest
and support identity, as in the reconstruction before and after (5.95).
No target clause, reconstruction isomorphism or integral formula is assumed. -/
theorem actualErrorTerminalSplice_exactErrorRepresentativeBounded
    (roots : CumulantLayerIndex ell.1 → Finset ℕ)
    (terminalRoot : roots (section15StructuralTerminalIndex ell.1) = H)
    (lower : ∀ (k : PositiveCumulantLayerIndex ell.1), k.1 < ell.1 →
      Definition57ExactFAtRoot
        (parameters.definition57ParametersAt (equation587AmbientPositiveLayer ell k))
        k.1 (roots (equation587CurrentRootIndex k)))
    (lowerDescends : ∀ (k : PositiveCumulantLayerIndex ell.1) (before : k.1 < ell.1),
      Definition514RootDescendsIntoLabels (lower k before).1
        (roots (equation587PreviousRootIndex k)))
    (terminal : LabeledMolecule)
    (member : Definition57ExactIsFErrorRepresentativeAtRoot
      (parameters.definition57ParametersAt ell) ell.1 H terminal)
    (terminalPrevious : roots (equation587PreviousRootIndex
      (equation587TerminalPositiveLayer ell)) ⊆ terminal.labels.labelSet)
    (rootBound : H.card ≤ parameters.A ell.1) :
    let sequence := section15ExceptionalSequence ell H roots terminalRoot lower lowerDescends
      terminal member.1.2.1 member.1.2.2.1 terminalPrevious
    (∀ (k : PositiveCumulantLayerIndex ell.1), k.1 < ell.1 →
      (roots (equation587CurrentRootIndex k)).card ≤ parameters.A k.1) →
    (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.BottomInitialLinkGraphIsForest
      (sequence.pieces (equation588FirstPositiveLayer ell)).1.wellFormed →
    initialLinkLabelSet (sequence.pieces (equation588FirstPositiveLayer ell)).1 =
      roots (equation588ZeroRootIndex ell) →
    MoleculeData.ExactIsFErrorRepresentativeBounded (parameters.fParameters ell)
      sequence.terminalAnchoredCandidate := by
  dsimp only
  let sequence := section15ExceptionalSequence ell H roots terminalRoot lower lowerDescends
    terminal member.1.2.1 member.1.2.2.1 terminalPrevious
  intro lowerRootCaps firstForest firstLinks
  have lowerMember (piece : PositiveCumulantLayerIndex ell.1) (before : piece.1 < ell.1) :=
    section15ExceptionalSequence_lower_regular ell H roots terminalRoot lower lowerDescends
      terminal member.1.2.1 member.1.2.2.1 terminalPrevious piece before
  have lowerDescent (piece : PositiveCumulantLayerIndex ell.1) (before : piece.1 < ell.1) :=
    section15ExceptionalSequence_lower_descends ell H roots terminalRoot lower lowerDescends
      terminal member.1.2.1 member.1.2.2.1 terminalPrevious piece before
  have terminalMember : Definition57ExactIsFErrorRepresentativeAtRoot
      (parameters.definition57ParametersAt ell) ell.1 H
      (sequence.pieces (equation587TerminalPositiveLayer ell)).1 := by
    simpa only [sequence, section15ExceptionalSequence_piece_terminal] using member
  have sourceB (piece : PositiveCumulantLayerIndex ell.1) :
      (sequence.pieces piece).1.data.Definition320ClauseBAt
        (sequence.pieces piece).1.wellFormed (sequence.pieces piece).1.data.layers.bounds.top := by
    apply (definition57320ComponentsContainRoot_iff_clauseB (sequence.piece_singleLayer piece)).mp
    by_cases before : piece.1 < ell.1
    · exact (lowerMember piece before).1.2.2.2.1
    · have same : piece = equation587TerminalPositiveLayer ell := by
        apply Subtype.ext
        have upper := (Finset.mem_Icc.mp piece.2).2
        change piece.1 = ell.1
        omega
      subst piece
      exact terminalMember.1.2.2.2.1
  have sourceForest (piece : PositiveCumulantLayerIndex ell.1) :
      (sequence.pieces piece).1.data.ExactLayerClusterGraphIsForest
        (sequence.pieces piece).1.wellFormed (sequence.pieces piece).1.data.layers.bounds.top := by
    apply (definition57320ClusterGraphForest_iff (sequence.piece_singleLayer piece)).mp
    by_cases before : piece.1 < ell.1
    · exact (lowerMember piece before).1.2.2.2.2.2
    · have same : piece = equation587TerminalPositiveLayer ell := by
        apply Subtype.ext
        have upper := (Finset.mem_Icc.mp piece.2).2
        change piece.1 = ell.1
        omega
      subst piece
      exact terminalMember.1.2.2.2.2.2
  obtain ⟨top, retainedCaps⟩ := actualErrorTerminalSplice_topErrorClause_and_retainedCaps
    roots terminalRoot lower lowerDescends terminal member terminalPrevious rootBound
  refine ⟨⟨rfl, rfl, ?_, ?_, top, ?_, ⟨?_, ?_⟩, ?_⟩, retainedCaps⟩
  · exact equation588CandidateMoleculeData_allParticleLinesHaveNonemptyLifespan sequence
  · intro layer before
    let piece : PositiveCumulantLayerIndex ell.1 := ⟨layer.1, layer.2⟩
    exact structural_regular_piece_clauseA sequence piece (lowerMember piece before)
      (lowerRootCaps piece before)
  · intro layer
    let piece : PositiveCumulantLayerIndex ell.1 := ⟨layer.1, layer.2⟩
    exact equation588Candidate_definition320ClauseBAt_piece sequence piece (sourceB piece)
  · intro layer
    let piece : PositiveCumulantLayerIndex ell.1 := ⟨layer.1, layer.2⟩
    exact (equation588ExactLayerClusterGraphForest_iff sequence piece).mp (sourceForest piece)
  · exact (equation588BottomInitialLinkGraphIsForest_iff sequence).mp firstForest
  · intro layer before
    by_cases isBottom : layer = sequence.terminalAnchoredCandidate.data.layers.bounds.bottom
    · subst layer
      unfold MoleculeData.Definition320ClauseDAt
      rw [ite_eq_left rfl]
      apply structural_clauseDBottom sequence
      apply (definition514RootDescendsIntoLabels_of_initialLinkLabelSet_eq_iff
        (sequence.pieces (equation588FirstPositiveLayer ell)).1
        (roots (equation588ZeroRootIndex ell)) firstLinks).mp
      exact lowerDescent (equation588FirstPositiveLayer ell) before
    · unfold MoleculeData.Definition320ClauseDAt
      rw [ite_eq_right isBottom]
      let next : PositiveCumulantLayerIndex ell.1 := ⟨layer.1, layer.2⟩
      have nextLower : 1 < next.1 := by
        have lowerBound := (Finset.mem_Icc.mp next.2).1
        have different : next.1 ≠ 1 := by
          intro same
          apply isBottom
          exact Subtype.ext same
        omega
      let previous : PositiveCumulantLayerIndex ell.1 :=
        ⟨next.1 - 1, Finset.mem_Icc.mpr ⟨by omega, by
          have upper := (Finset.mem_Icc.mp next.2).2
          omega⟩⟩
      exact ⟨equation588CandidatePieceLayer previous,
        equation588Candidate_definition320ClauseDAbove_piece sequence previous next
          (by dsimp [previous]; omega) (lowerDescent next before)⟩

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5ErrorSplice

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5ErrorSplice
open Classical Boltzmann.Molecule
noncomputable section
variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

section InitialGainBottom
variable (sequence : Section15StructuralSequence parameters ell H)
  (firstGain : InitialGainSet (sequence.pieces (equation588FirstPositiveLayer ell)).1.data)
  (firstSupport : firstGain.supportLabelSet (sequence.pieces (equation588FirstPositiveLayer ell)).1 =
    sequence.roots (equation588ZeroRootIndex ell))

include firstSupport in
private theorem structural_initialGain_lineSupported
    (line : (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Line)
    (member : line ∈ (sequence.pieces (equation588FirstPositiveLayer ell)).1.labels.linesLabeledBy
      (sequence.roots (equation588ZeroRootIndex ell))) :
    firstGain.LineHasInitialSupport
      (sequence.pieces (equation588FirstPositiveLayer ell)).1.wellFormed line := by
  let M := (sequence.pieces (equation588FirstPositiveLayer ell)).1
  have labelMember : M.labels line ∈ firstGain.supportLabelSet M := by
    rw [firstSupport]
    exact (M.labels.mem_linesLabeledBy _ line).mp member
  rcases Finset.mem_union.mp labelMember with linked | gained
  · left
    obtain ⟨other, incident, same⟩ := (mem_initialLinkLabelSet M _).mp linked
    have equal : other = line := M.labels.injective same
    exact equal ▸ incident
  · right
    obtain ⟨edge, selected, same⟩ := Finset.mem_image.mp gained
    have equal : M.data.incidence.lineOfEdge edge.1 = line := M.labels.injective same
    change M.wellFormed.lineEndWellFormed.bottomEndOf line ∈ firstGain.ends
    rw [← equal, M.wellFormed.lineEndWellFormed.bottomEndOf_lineOfEdge]
    exact selected

include firstSupport in
private theorem structural_initialGain_candidateSupported
    (line : (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Line)
    (member : line ∈ (sequence.pieces (equation588FirstPositiveLayer ell)).1.labels.linesLabeledBy
      (sequence.roots (equation588ZeroRootIndex ell))) :
    (structuralCandidateInitialGainSet sequence firstGain).LineHasInitialSupport
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588PieceLineToCandidateRaw sequence (equation588FirstPositiveLayer ell) line) := by
  let source := (sequence.pieces (equation588FirstPositiveLayer ell)).1
  let target := equation588CandidateMoleculeData_wellFormed sequence
  rcases structural_initialGain_lineSupported sequence firstGain firstSupport line member with linked | gained
  · exact Or.inl ((equation588Candidate_lineHasInitialLink_iff sequence line).2 linked)
  · right
    have equal : equation588FirstPieceBottomEndToCandidateRaw sequence
        (source.wellFormed.lineEndWellFormed.bottomEndOf line) =
        target.lineEndWellFormed.bottomEndOf
          (equation588PieceLineToCandidateRaw sequence (equation588FirstPositiveLayer ell) line) := by
      apply target.lineEndWellFormed.lineEquivBottomEnd.symm.injective
      change (equation588CandidateRawIncidence sequence).lineOfEdge
        (equation588FirstPieceBottomEndToCandidateRaw sequence
          (source.wellFormed.lineEndWellFormed.bottomEndOf line)).1 = _
      rw [equation588FirstPieceBottomEndToCandidateRaw_lineOfEdge,
        source.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf]
      exact (target.lineEndWellFormed.lineOfEdge_bottomEndOf _).symm
    exact Finset.mem_map.mpr ⟨source.wellFormed.lineEndWellFormed.bottomEndOf line, gained, equal⟩

include firstSupport in
theorem structural_initialGain_clauseDBottom
    (firstDescent : Definition514RootDescendsIntoLabels
      (sequence.pieces (equation588FirstPositiveLayer ell)).1
      (sequence.roots (equation588ZeroRootIndex ell))) :
    (structuralCandidateInitialGainSet sequence firstGain).Definition320ClauseDBottom
      (equation588CandidateMoleculeData_wellFormed sequence) := by
  let first := equation588FirstPositiveLayer ell
  intro candidateLine hcandidateLine
  let sourceRoot := (equation588RootLineEquivCandidateLinesCrossingAt
    sequence first).symm ⟨candidateLine, hcandidateLine⟩
  have hsourceName : equation588PieceLineToCandidateRaw sequence first sourceRoot.1 =
      candidateLine := congrArg Subtype.val
    ((equation588RootLineEquivCandidateLinesCrossingAt
      sequence first).apply_symm_apply ⟨candidateLine, hcandidateLine⟩)
  have hdescends := (definition514RootDescendsInto_iff_remark515 _ _).mp
    firstDescent.2
  have hsourceRoot : sourceRoot.1 ∈ (sequence.pieces first).1.data.layers.rootLines :=
    ((sequence.pieces first).1.data.layers.mem_rootLines sourceRoot.1).2 sourceRoot.2
  rcases hdescends sourceRoot.1 hsourceRoot with hother | hlinked | hself
  · rcases hother with ⟨otherRoot, hotherRoot, hne, hconnected⟩
    left
    refine ⟨equation588PieceLineToCandidateRaw sequence first otherRoot, ?_, ?_, ?_⟩
    · exact (equation588RootLineEquivCandidateLinesCrossingAt sequence first
        ⟨otherRoot, ((sequence.pieces first).1.data.layers.mem_rootLines
          otherRoot).1 hotherRoot⟩).2
    · rw [← hsourceName]
      exact fun heq => hne
        (equation588PieceLineToCandidateRaw_injective sequence first heq)
    · rw [← hsourceName]
      apply (equation588LinesConnectedVia_iff
        sequence first sourceRoot.1 otherRoot).2
      rwa [definition57320_atomsAt_top_eq_atomFinset
        (equation588Piece_singleLayerAt sequence first)]
  · rcases hlinked with ⟨linkedLine, hlinkedLine, hconnected⟩
    right
    left
    refine ⟨equation588PieceLineToCandidateRaw sequence first linkedLine, ?_, ?_⟩
    · exact structural_initialGain_candidateSupported sequence firstGain firstSupport linkedLine hlinkedLine
    · rw [← hsourceName]
      apply (equation588LinesConnectedVia_iff
        sequence first sourceRoot.1 linkedLine).2
      rwa [definition57320_atomsAt_top_eq_atomFinset
        (equation588Piece_singleLayerAt sequence first)]
  · right
    right
    rw [← hsourceName]
    exact structural_initialGain_candidateSupported sequence firstGain firstSupport sourceRoot.1 hself

end InitialGainBottom

/-- The actual error splice retains the original top and lower clauses,
using precisely the full initial link-or-gain support of the first piece. -/
theorem actualErrorTerminalSplice_initialGain_exactErrorRepresentativeBounded
    (roots : CumulantLayerIndex ell.1 → Finset ℕ)
    (terminalRoot : roots (section15StructuralTerminalIndex ell.1) = H)
    (lower : ∀ (k : PositiveCumulantLayerIndex ell.1), k.1 < ell.1 →
      Definition57ExactFAtRoot
        (parameters.definition57ParametersAt (equation587AmbientPositiveLayer ell k))
        k.1 (roots (equation587CurrentRootIndex k)))
    (lowerDescends : ∀ (k : PositiveCumulantLayerIndex ell.1) (before : k.1 < ell.1),
      Definition514RootDescendsIntoLabels (lower k before).1
        (roots (equation587PreviousRootIndex k)))
    (terminal : LabeledMolecule)
    (member : Definition57ExactIsFErrorRepresentativeAtRoot
      (parameters.definition57ParametersAt ell) ell.1 H terminal)
    (terminalPrevious : roots (equation587PreviousRootIndex
      (equation587TerminalPositiveLayer ell)) ⊆ terminal.labels.labelSet)
    (rootBound : H.card ≤ parameters.A ell.1) :
    let sequence := section15ExceptionalSequence ell H roots terminalRoot lower lowerDescends
      terminal member.1.2.1 member.1.2.2.1 terminalPrevious
    (∀ (k : PositiveCumulantLayerIndex ell.1), k.1 < ell.1 →
      (roots (equation587CurrentRootIndex k)).card ≤ parameters.A k.1) →
    (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.BottomInitialLinkGraphIsForest
      (sequence.pieces (equation588FirstPositiveLayer ell)).1.wellFormed →
    ∀ firstGain : InitialGainSet (sequence.pieces (equation588FirstPositiveLayer ell)).1.data,
    firstGain.supportLabelSet (sequence.pieces (equation588FirstPositiveLayer ell)).1 =
      roots (equation588ZeroRootIndex ell) →
    (structuralCandidateInitialGainMolecule sequence firstGain).ExactIsFErrorRepresentativeBounded
      (parameters.fParameters ell) := by
  dsimp only
  let sequence := section15ExceptionalSequence ell H roots terminalRoot lower lowerDescends
    terminal member.1.2.1 member.1.2.2.1 terminalPrevious
  intro lowerRootCaps firstForest firstGain firstSupport
  have lowerMember (piece : PositiveCumulantLayerIndex ell.1) (before : piece.1 < ell.1) :=
    section15ExceptionalSequence_lower_regular ell H roots terminalRoot lower lowerDescends
      terminal member.1.2.1 member.1.2.2.1 terminalPrevious piece before
  have lowerDescent (piece : PositiveCumulantLayerIndex ell.1) (before : piece.1 < ell.1) :=
    section15ExceptionalSequence_lower_descends ell H roots terminalRoot lower lowerDescends
      terminal member.1.2.1 member.1.2.2.1 terminalPrevious piece before
  have terminalMember : Definition57ExactIsFErrorRepresentativeAtRoot
      (parameters.definition57ParametersAt ell) ell.1 H
      (sequence.pieces (equation587TerminalPositiveLayer ell)).1 := by
    simpa only [sequence, section15ExceptionalSequence_piece_terminal] using member
  have sourceB (piece : PositiveCumulantLayerIndex ell.1) :
      (sequence.pieces piece).1.data.Definition320ClauseBAt
        (sequence.pieces piece).1.wellFormed (sequence.pieces piece).1.data.layers.bounds.top := by
    apply (definition57320ComponentsContainRoot_iff_clauseB (sequence.piece_singleLayer piece)).mp
    by_cases before : piece.1 < ell.1
    · exact (lowerMember piece before).1.2.2.2.1
    · have same : piece = equation587TerminalPositiveLayer ell := by
        apply Subtype.ext
        have upper := (Finset.mem_Icc.mp piece.2).2
        change piece.1 = ell.1
        omega
      subst piece
      exact terminalMember.1.2.2.2.1
  have sourceForest (piece : PositiveCumulantLayerIndex ell.1) :
      (sequence.pieces piece).1.data.ExactLayerClusterGraphIsForest
        (sequence.pieces piece).1.wellFormed (sequence.pieces piece).1.data.layers.bounds.top := by
    apply (definition57320ClusterGraphForest_iff (sequence.piece_singleLayer piece)).mp
    by_cases before : piece.1 < ell.1
    · exact (lowerMember piece before).1.2.2.2.2.2
    · have same : piece = equation587TerminalPositiveLayer ell := by
        apply Subtype.ext
        have upper := (Finset.mem_Icc.mp piece.2).2
        change piece.1 = ell.1
        omega
      subst piece
      exact terminalMember.1.2.2.2.2.2
  obtain ⟨top, retainedCaps⟩ := actualErrorTerminalSplice_topErrorClause_and_retainedCaps
    roots terminalRoot lower lowerDescends terminal member terminalPrevious rootBound
  refine ⟨⟨rfl, rfl, ?_, ?_, top, ?_, ⟨?_, ?_⟩, ?_⟩, retainedCaps⟩
  · exact equation588CandidateMoleculeData_allParticleLinesHaveNonemptyLifespan sequence
  · intro layer before
    let piece : PositiveCumulantLayerIndex ell.1 := ⟨layer.1, layer.2⟩
    exact structural_regular_piece_clauseA sequence piece (lowerMember piece before)
      (lowerRootCaps piece before)
  · intro layer
    let piece : PositiveCumulantLayerIndex ell.1 := ⟨layer.1, layer.2⟩
    exact equation588Candidate_definition320ClauseBAt_piece sequence piece (sourceB piece)
  · intro layer
    let piece : PositiveCumulantLayerIndex ell.1 := ⟨layer.1, layer.2⟩
    exact (equation588ExactLayerClusterGraphForest_iff sequence piece).mp (sourceForest piece)
  · exact (equation588BottomInitialLinkGraphIsForest_iff sequence).mp firstForest
  · change ∀ layer : AtomLayer (equation588CandidateMoleculeData sequence).layers.bounds,
      layer.1 < (parameters.fParameters ell).ell →
        (structuralCandidateInitialGainSet sequence firstGain).Definition320ClauseDAt
          (equation588CandidateMoleculeData_wellFormed sequence) layer
    intro layer before
    by_cases isBottom : layer = (equation588CandidateMoleculeData sequence).layers.bounds.bottom
    · subst layer
      unfold InitialGainSet.Definition320ClauseDAt
      rw [ite_eq_left rfl]
      exact structural_initialGain_clauseDBottom sequence firstGain firstSupport
        (lowerDescent (equation588FirstPositiveLayer ell) before)
    · unfold InitialGainSet.Definition320ClauseDAt
      rw [ite_eq_right isBottom]
      let next : PositiveCumulantLayerIndex ell.1 := ⟨layer.1, layer.2⟩
      have nextLower : 1 < next.1 := by
        have lowerBound := (Finset.mem_Icc.mp next.2).1
        have different : next.1 ≠ 1 := by
          intro same
          apply isBottom
          exact Subtype.ext same
        omega
      let previous : PositiveCumulantLayerIndex ell.1 :=
        ⟨next.1 - 1, Finset.mem_Icc.mpr ⟨by omega, by
          have upper := (Finset.mem_Icc.mp next.2).2
          omega⟩⟩
      exact ⟨equation588CandidatePieceLayer previous,
        equation588Candidate_definition320ClauseDAbove_piece sequence previous next
          (by dsimp [previous]; omega) (lowerDescent next before)⟩


end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5ErrorSplice
