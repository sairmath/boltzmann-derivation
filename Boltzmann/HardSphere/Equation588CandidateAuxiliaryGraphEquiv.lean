module

public import Boltzmann.HardSphere.Equation588CandidateExactLayerEquiv
public import Boltzmann.HardSphere.Equation588CandidateClauseB
public import Boltzmann.HardSphere.Equation588CandidateInitialLinkGraphEquiv

/-!
# Auxiliary cluster forests of the equation-(5.88) candidate

Source: Definition 3.11, printed page 29; Definition 3.20(1c), printed
pages 31--32; Definition 5.7(3c), printed page 41; and the gluing
correspondence after equation (5.88), printed page 58, in the locked
arXiv:2408.07818v3 paper.

An explicit O-atom equivalence preserves each literal auxiliary edge.
A complete bottom-port equivalence transports both branches and their
cluster owners, giving a multigraph isomorphism with the explicit cluster
equivalence as its vertex map.  Forest status is preserved, including loops
and parallel edge identities.  The source representative certificates then
prove the candidate auxiliary graph is a forest at every physical layer.
The complete clause (1c) is consequently equivalent to the first source
piece's bottom initial-link forest certificate.  That source certificate
and the C-skeleton recollision comparison remain separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

def equation588PieceLayerOAtomToCandidate
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (atom : (sequence.pieces piece).1.data.LayerOAtom
      (sequence.pieces piece).1.data.layers.bounds.top) :
    (equation588CandidateMoleculeData sequence).LayerOAtom
      (equation588CandidatePieceLayer (ell := ell) piece) :=
  ⟨⟨equation588CandidateRawAtom piece atom.1.1,
    (equation588CandidateRawAtom_kind sequence piece atom.1.1).trans
      atom.1.2⟩,
    equation588PieceAtomEquivCandidateAtomsAt_layer sequence piece atom.1.1⟩

def equation588PieceLayerOAtomEquiv
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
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

@[simp] theorem equation588PieceLayerOAtomEquiv_value
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (atom : (sequence.pieces piece).1.data.LayerOAtom
      (sequence.pieces piece).1.data.layers.bounds.top) :
    (equation588PieceLayerOAtomEquiv sequence piece atom).1.1 =
      equation588CandidateRawAtom piece atom.1.1 := rfl

def equation588ExactLayerOBottomPortEquiv
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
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

@[simp] theorem equation588ExactLayerOBottomPortEquiv_value
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (atom : (sequence.pieces piece).1.data.LayerOAtom
      (sequence.pieces piece).1.data.layers.bounds.top)
    (port : (sequence.pieces piece).1.data.ExactLayerOBottomPort
      (sequence.pieces piece).1.data.layers.bounds.top atom) :
    (equation588ExactLayerOBottomPortEquiv sequence piece atom port).1 =
      equation588CandidateRawPort piece port.1 := rfl

theorem equation588ExactLayerOBottomPortEquiv_lineOwner
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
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

theorem equation588ExactLayerClusterOfOBottomPort_map
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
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

def equation588BottomPortPairToCandidate
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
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

theorem equation588ExactLayerAuxiliaryClusterEndpoints_map
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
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

def equation588ExactLayerAuxiliaryClusterGraphIso
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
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
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1) :
    (sequence.pieces piece).1.data.ExactLayerClusterGraphIsForest
        (sequence.pieces piece).1.wellFormed
        (sequence.pieces piece).1.data.layers.bounds.top ↔
      (equation588CandidateMoleculeData sequence).ExactLayerClusterGraphIsForest
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer (ell := ell) piece) :=
  (equation588ExactLayerAuxiliaryClusterGraphIso sequence piece).isForest_iff

theorem equation588CandidateExactLayerClusterGraphIsForest_atPiece
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1) :
    (equation588CandidateMoleculeData sequence).ExactLayerClusterGraphIsForest
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer (ell := ell) piece) := by
  apply (equation588ExactLayerClusterGraphForest_iff sequence piece).mp
  apply (definition57320ClusterGraphForest_iff
    (equation588Piece_singleLayerAt sequence piece)).mp
  exact (sequence.pieces piece).2.1.2.2.2.2.2

theorem equation588CandidateExactLayerClusterGraphIsForest
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (layer : AtomLayer (equation588CandidateLayerBounds (ell := ell))) :
    (equation588CandidateMoleculeData sequence).ExactLayerClusterGraphIsForest
      (equation588CandidateMoleculeData_wellFormed sequence) layer := by
  obtain ⟨piece, equal⟩ :=
    (equation588PieceIndexEquivCandidateLayer (ell := ell)).surjective layer
  rw [← equal]
  exact equation588CandidateExactLayerClusterGraphIsForest_atPiece sequence piece

/-- With every layer auxiliary forest already proved, complete clause (1c)
is equivalent to the first source piece's bottom initial-link forest. -/
theorem equation588Candidate_exactDefinition320ClauseC_iff
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) :
    (equation588CandidateMoleculeData sequence).ExactDefinition320ClauseC
        (equation588CandidateMoleculeData_wellFormed sequence) ↔
      (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.BottomInitialLinkGraphIsForest
        (sequence.pieces (equation588FirstPositiveLayer ell)).1.wellFormed := by
  constructor
  · intro hclause
    exact (equation588BottomInitialLinkGraphIsForest_iff sequence).mpr hclause.2
  · intro hforest
    exact ⟨equation588CandidateExactLayerClusterGraphIsForest sequence,
      (equation588BottomInitialLinkGraphIsForest_iff sequence).mp hforest⟩

end

end Boltzmann.HardSphere
