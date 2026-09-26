import Boltzmann.HardSphere.Section15ExceptionalSequenceSource
import Boltzmann.HardSphere.Section15TerminalAnchoredRoots
import Boltzmann.HardSphere.Equation588CandidateAtomLayerEquiv
import Boltzmann.HardSphere.ExactDefinition57Definition320ErrorFBaseBridge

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
The actual top inherits unique component saturation and cluster particle
bounds from the source. This is not full multi-layer error qualification,
a recollision estimate, physical support, an integral inequality, or
equality of the bounded and full error families. The engine is unchanged.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5ErrorSplice

open Boltzmann.Molecule Section15StructuralEngine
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

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5ErrorSplice
