module

public import Boltzmann.Molecule.AllODeletionSourcePieceCutComparison
public import Boltzmann.HardSphere.Equation588FullPiecesLayerCutRecovery
public import Boltzmann.HardSphere.Equation588CandidateLayerCutIsomorphism
public import Boltzmann.Molecule.Cutting.ToyPathCandidateStructure

/-!
# Complete Figure-11 comparison on the original full source pieces

The existing full-piece consumed-end theorem constructs the actual complete
isomorphism from the native temporal cut of the original glued mixed
molecule to its ORIGINAL selected piece. The actual source-isomorphism
chain transport and constructed physical comparison then give a complete
isomorphism from the whole O-deleted native cut to the independently
O-deleted original piece, with literal original line and link maps.

Fullness of the original whole and the consumed-end premise are derived
from original piece fullness. No target isomorphism, target history,
physical-reader alignment, no-link or all-root premise is supplied. This
is the actual data correspondence on a regular original mixed state, not
yet the selected geometric dynamics certificate or either support identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- The original full Figure-11 source pieces commute with genuine whole
and piece O deletion on original regular coordinates. Both complete raw
and decorated molecule data are retained, with the exact independently
constructed source-piece line and initial-link maps. -/
theorem section5OriginalPieceCutAllO_dataIso
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (full : ∀ piece, (sequence.pieces piece).1.data.IsFull)
    (piece : PositiveCumulantLayerIndex ell.1)
    {target pieceTarget : MoleculeData} {d : ℕ}
    (wholeDeletion : AllODeletion (equation588CandidateMoleculeData sequence) target)
    (pieceDeletion : AllODeletion (sequence.pieces piece).1.data pieceTarget)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (presentations : (equation588CandidateMoleculeData sequence).incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (positive : 0 < epsilon) (dimension : 2 ≤ d)
    (state : Definition73AllEdgeRealAssociatedVariables d (equation588CandidateMoleculeData sequence).incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain
      (equation588CandidateMoleculeData sequence).layers tau)
    (distinct : Function.Injective state.2) :
    ∃ iso : MoleculeDataIso
        (target.layerCutMoleculeData wholeDeletion.target_wellFormed
          (AtomLayer.cast wholeDeletion.bounds_eq (equation588CandidatePieceLayer piece))) pieceTarget,
      iso.incidenceIso.lineEquiv =
        (wholeDeletion.layerCutOriginalLineEquiv (equation588CandidatePieceLayer piece)).symm.trans
          ((equation588CandidateLayerCutLineEquiv sequence piece).trans pieceDeletion.lineEquiv) ∧
      iso.incidenceIso.linkEquiv =
        (wholeDeletion.layerCutOriginalLinkEquiv (equation588CandidatePieceLayer piece)).symm.trans
          ((equation588CandidateLayerCutLinkEquiv sequence piece).trans pieceDeletion.linkEquiv) := by
  have wholeFull : (equation588CandidateMoleculeData sequence).IsFull :=
    toy_equation588Candidate_isFull sequence full
  have free := equation588TaggedEdgeConsumed_free_of_isFull sequence piece (full piece)
  let cutIso := equation588CandidateLayerCutMoleculeDataIsoOfConsumedFree sequence piece free
  have lowest : 1 ≤ (equation588CandidatePieceLayer piece).1 :=
    (Finset.mem_Icc.mp piece.2).1
  exact wholeDeletion.exists_originalSourcePiece_cutAllO_dataIso wholeFull
    (equation588CandidatePieceLayer piece) lowest cutIso pieceDeletion labels presentations
    tau positive dimension state regular domain distinct

end
end Boltzmann.HardSphere
