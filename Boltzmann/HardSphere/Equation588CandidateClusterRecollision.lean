module

public import Boltzmann.HardSphere.Equation588CandidateCSkeletonEquiv
public import Boltzmann.HardSphere.Equation588CandidateExactLayerEquiv
public import Boltzmann.Combinatorics.FiniteMultigraphIso

/-!
# Exact candidate cluster recollision transport and source bounds

Source: the cluster C-skeleton and recollision number in Definitions
3.11--3.13, printed pages 29--30; Definition 3.20(1a), printed page 31;
Definition 5.7(3b), printed page 41; and the correspondence following
equation (5.88), printed page 58, of the locked v3 paper.

The exact C-atom cluster-owner law restricts the literal layer C-skeleton
equivalences to complete cluster vertex and bond fibers. Their multigraph
isomorphism preserves both endpoint slots, loops, parallel bonds, and graph
component counts. It proves recollision-number equality, after which the
actual source representative certificate yields the Gamma bound at every
candidate layer and cluster. No extra recollision or graph premise is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Combinatorics

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

theorem equation588ExactLayerClusterOfCAtom_map
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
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

def equation588ExactLayerClusterCAtomEquiv
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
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

def equation588ExactLayerClusterBondEquiv
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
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

def equation588ExactLayerClusterBondMultigraphIso
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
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

theorem equation588ExactLayerClusterRecollisionNumber_map
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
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

theorem equation588Candidate_exactLayerClusterRecollisionNumber_le_piece
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (cluster : (equation588CandidateMoleculeData sequence).ExactLayerCluster
      (equation588CandidatePieceLayer (ell := ell) piece)) :
    (equation588CandidateMoleculeData sequence).exactLayerClusterRecollisionNumber
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer (ell := ell) piece) cluster ≤
      (parameters.Gamma : ℤ) := by
  let source := (equation588ExactLayerClusterEquiv sequence piece).symm cluster
  have hsource :=
    ((definition57320CanonicalCarrierBridge
      (equation588Piece_singleLayerAt sequence piece)).clusterBounds_to_definition320
      (sequence.pieces piece).2.1.2.2.2.2.1 source).2
  rw [equation588ExactLayerClusterRecollisionNumber_map
    sequence piece source] at hsource
  simpa only [source, Equiv.apply_symm_apply,
    Proposition325Parameters.definition57ParametersAt_Gamma] using hsource

theorem equation588Candidate_exactLayerClusterRecollisionNumber_le
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (layer : AtomLayer (equation588CandidateLayerBounds (ell := ell))) :
    ∀ cluster : (equation588CandidateMoleculeData sequence).ExactLayerCluster layer,
      (equation588CandidateMoleculeData sequence).exactLayerClusterRecollisionNumber
        (equation588CandidateMoleculeData_wellFormed sequence) layer cluster ≤
          (parameters.Gamma : ℤ) := by
  obtain ⟨piece, hpiece⟩ :=
    (equation588PieceIndexEquivCandidateLayer (ell := ell)).surjective layer
  subst layer
  exact equation588Candidate_exactLayerClusterRecollisionNumber_le_piece
    sequence piece

end

end Boltzmann.HardSphere
