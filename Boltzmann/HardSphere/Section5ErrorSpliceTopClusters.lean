import Boltzmann.HardSphere.Section15ExceptionalSequenceSource
import Boltzmann.HardSphere.Section15TerminalAnchoredRoots
import Boltzmann.HardSphere.Equation588CandidateAtomLayerEquiv
import Boltzmann.HardSphere.ExactDefinition57Definition320ErrorFBaseBridge
import Boltzmann.Molecule.LayerCSkeletonBondCAnchors

/-!
# Actual error-terminal splice: complete top components and clusters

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
top cap. This is not full multi-layer error qualification, physical support,
an integral inequality, or equality of the bounded and full error families.
The engine is unchanged.
-/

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

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5ErrorSplice
