module

public import Boltzmann.HardSphere.Equation588CandidateClauseB
public import Boltzmann.HardSphere.ExactDefinition57Definition320Bridge

/-!
# Exact component and cluster carriers of the equation-(5.88) candidate

Source: Definitions 3.10--3.13 and 3.18--3.20, printed pages 28--32, and
the gluing correspondence following equation (5.88), printed pages 57--58,
in the locked arXiv:2408.07818v3 paper.

The fixed-piece occurring-line equivalence preserves adjacency through
arbitrary layer atoms and through C-atoms separately.  The two generated
relations therefore give explicit complete-component and deleted-cluster
equivalences, including atom-free lines.  Owner commuting laws restrict
these equivalences to particle-line and cluster fibers before any finite
count is transported.  The actual source representative bounds from
Definition 5.7(3b), printed page 41, then give the strict component cluster
cap and the cluster particle cap at every candidate layer.  C-skeleton
recollision and forest claims are separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

def equation588PieceExactLayerLineEquiv
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1) :
    (sequence.pieces piece).1.data.ExactLayerLine
        (sequence.pieces piece).1.data.layers.bounds.top ≃
      (equation588CandidateMoleculeData sequence).ExactLayerLine
        (equation588CandidatePieceLayer (ell := ell) piece) :=
  (definition57320LineEquiv
    (equation588Piece_singleLayerAt sequence piece)).symm.trans
      (equation588PieceLineEquivCandidateLinesOccurringAt sequence piece)

@[simp] theorem equation588PieceExactLayerLineEquiv_value
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (line : (sequence.pieces piece).1.data.ExactLayerLine
      (sequence.pieces piece).1.data.layers.bounds.top) :
    (equation588PieceExactLayerLineEquiv sequence piece line).1 =
      equation588PieceLineToCandidateRaw sequence piece line.1 := rfl

@[simp] theorem equation588CandidateRawAtom_kind
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (atom : (sequence.pieces piece).1.data.incidence.Atom) :
    (equation588CandidateRawIncidence sequence).atomKind
        (equation588CandidateRawAtom piece atom) =
      (sequence.pieces piece).1.data.incidence.atomKind atom := by
  exact equation588CandidateRawIncidence_atomKind_naming sequence ⟨piece, atom⟩

theorem equation588ExactLayerAdjacent_iff
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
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

theorem equation588ExactLayerCAdjacent_iff
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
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

theorem equation588ExactSameLayerComponent_iff
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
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

theorem equation588ExactSameLayerCluster_iff
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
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

def equation588ExactLayerComponentEquiv
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1) :
    (sequence.pieces piece).1.data.ExactLayerComponent
        (sequence.pieces piece).1.data.layers.bounds.top ≃
      (equation588CandidateMoleculeData sequence).ExactLayerComponent
        (equation588CandidatePieceLayer (ell := ell) piece) :=
  Quotient.congr (equation588PieceExactLayerLineEquiv sequence piece)
    fun first second =>
      (equation588ExactSameLayerComponent_iff sequence piece first second).symm

def equation588ExactLayerClusterEquiv
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1) :
    (sequence.pieces piece).1.data.ExactLayerCluster
        (sequence.pieces piece).1.data.layers.bounds.top ≃
      (equation588CandidateMoleculeData sequence).ExactLayerCluster
        (equation588CandidatePieceLayer (ell := ell) piece) :=
  Quotient.congr (equation588PieceExactLayerLineEquiv sequence piece)
    fun first second =>
      (equation588ExactSameLayerCluster_iff sequence piece first second).symm

@[simp] theorem equation588ExactLayerComponentEquiv_componentOfLine
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (line : (sequence.pieces piece).1.data.ExactLayerLine
      (sequence.pieces piece).1.data.layers.bounds.top) :
    equation588ExactLayerComponentEquiv sequence piece
        ((sequence.pieces piece).1.data.exactLayerComponentOfLine
          (sequence.pieces piece).1.data.layers.bounds.top line) =
      (equation588CandidateMoleculeData sequence).exactLayerComponentOfLine
        (equation588CandidatePieceLayer (ell := ell) piece)
        (equation588PieceExactLayerLineEquiv sequence piece line) := rfl

@[simp] theorem equation588ExactLayerClusterEquiv_clusterOfLine
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (line : (sequence.pieces piece).1.data.ExactLayerLine
      (sequence.pieces piece).1.data.layers.bounds.top) :
    equation588ExactLayerClusterEquiv sequence piece
        ((sequence.pieces piece).1.data.exactLayerClusterOfLine
          (sequence.pieces piece).1.data.layers.bounds.top line) =
      (equation588CandidateMoleculeData sequence).exactLayerClusterOfLine
        (equation588CandidatePieceLayer (ell := ell) piece)
        (equation588PieceExactLayerLineEquiv sequence piece line) := rfl

theorem equation588ExactLayerComponentEquiv_clusterOwner
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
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

def equation588ExactLayerClusterLineEquiv
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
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

theorem equation588ExactLayerClusterParticleNumber_map
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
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

def equation588ExactLayerClustersInComponentEquiv
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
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

theorem equation588ExactLayerComponentClusterNumber_map
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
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

/-- Every complete line-based component in a fixed candidate layer has
strictly fewer than the displayed absolute-layer cluster cap. -/
theorem equation588Candidate_exactLayerComponentClusterNumber_lt_piece
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (component : (equation588CandidateMoleculeData sequence).ExactLayerComponent
      (equation588CandidatePieceLayer (ell := ell) piece)) :
    (equation588CandidateMoleculeData sequence).exactLayerComponentClusterNumber
        (equation588CandidatePieceLayer (ell := ell) piece) component <
      parameters.Lambda piece.1 := by
  let source := (equation588ExactLayerComponentEquiv
    sequence piece).symm component
  have hsource :=
    (definition57320CanonicalCarrierBridge
      (equation588Piece_singleLayerAt sequence piece)).componentCap_to_definition320
      (sequence.pieces piece).2.2 source
  rw [equation588ExactLayerComponentClusterNumber_map
    sequence piece source] at hsource
  simpa only [source, Equiv.apply_symm_apply,
    Proposition325Parameters.definition57ParametersAt_Lambda,
    equation587AmbientPositiveLayer_value] using hsource

/-- Every complete line-based cluster in a fixed candidate layer has at
most the displayed absolute-layer particle cap for one cluster. -/
theorem equation588Candidate_exactLayerClusterParticleNumber_le_piece
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (cluster : (equation588CandidateMoleculeData sequence).ExactLayerCluster
      (equation588CandidatePieceLayer (ell := ell) piece)) :
    (equation588CandidateMoleculeData sequence).exactLayerClusterParticleNumber
        (equation588CandidatePieceLayer (ell := ell) piece) cluster ≤
      parameters.Lambda piece.1 := by
  let source := (equation588ExactLayerClusterEquiv
    sequence piece).symm cluster
  have hsource :=
    ((definition57320CanonicalCarrierBridge
      (equation588Piece_singleLayerAt sequence piece)).clusterBounds_to_definition320
      (sequence.pieces piece).2.1.2.2.2.2.1 source).1
  rw [equation588ExactLayerClusterParticleNumber_map
    sequence piece source] at hsource
  simpa only [source, Equiv.apply_symm_apply,
    Proposition325Parameters.definition57ParametersAt_Lambda,
    equation587AmbientPositiveLayer_value] using hsource

/-- The strict component cluster cap holds for every physical candidate
layer and every component of its complete line-based carrier. -/
theorem equation588Candidate_exactLayerComponentClusterNumber_lt
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (layer : AtomLayer (equation588CandidateLayerBounds (ell := ell))) :
    ∀ component : (equation588CandidateMoleculeData sequence).ExactLayerComponent layer,
      (equation588CandidateMoleculeData sequence).exactLayerComponentClusterNumber
        layer component < parameters.Lambda layer.1 := by
  obtain ⟨piece, hpiece⟩ :=
    (equation588PieceIndexEquivCandidateLayer (ell := ell)).surjective layer
  subst layer
  exact equation588Candidate_exactLayerComponentClusterNumber_lt_piece
    sequence piece

/-- The cluster particle cap holds for every physical candidate layer
and every cluster of its complete line-based carrier. -/
theorem equation588Candidate_exactLayerClusterParticleNumber_le
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (layer : AtomLayer (equation588CandidateLayerBounds (ell := ell))) :
    ∀ cluster : (equation588CandidateMoleculeData sequence).ExactLayerCluster layer,
      (equation588CandidateMoleculeData sequence).exactLayerClusterParticleNumber
        layer cluster ≤ parameters.Lambda layer.1 := by
  obtain ⟨piece, hpiece⟩ :=
    (equation588PieceIndexEquivCandidateLayer (ell := ell)).surjective layer
  subst layer
  exact equation588Candidate_exactLayerClusterParticleNumber_le_piece
    sequence piece

end

end Boltzmann.HardSphere
