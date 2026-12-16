module

public import Boltzmann.Molecule.AllODeletionSourcePieceCutComparison
public import Boltzmann.HardSphere.Equation588CandidateLayerCutInitialLinks
public import Boltzmann.Molecule.Definition317GeometricPrescriptionNaturality

/-!
# Exact original-particle history of the complete Figure-11 comparison

The constructed complete comparison has a literal original-line square.
That square identifies its reindexed native history with the original
piece particles inside the original whole-deletion target. The equality
is pointwise and retains every empty line and both closed endpoints. No
selected-flow equality or original-piece history alignment is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
  (piece : PositiveCumulantLayerIndex ell.1)
  {target pieceTarget : MoleculeData}
  (wholeDeletion : AllODeletion (equation588CandidateMoleculeData sequence) target)
  (pieceDeletion : AllODeletion (sequence.pieces piece).1.data pieceTarget)
  (iso : MoleculeDataIso
    (target.layerCutMoleculeData wholeDeletion.target_wellFormed
      (AtomLayer.cast wholeDeletion.bounds_eq (equation588CandidatePieceLayer piece))) pieceTarget)
  (lines : iso.incidenceIso.lineEquiv =
    (wholeDeletion.layerCutOriginalLineEquiv (equation588CandidatePieceLayer piece)).symm.trans
      ((equation588CandidateLayerCutLineEquiv sequence piece).trans pieceDeletion.lineEquiv))

include lines in
/-- The exact inverse source-piece particle name, including empty lines,
is the original whole-deletion image of that original piece line. -/
theorem section5OriginalPieceCutAllO_lineReader (line : pieceTarget.incidence.Line) :
    ((target.layerCutLineEquivIdentity
      (AtomLayer.cast wholeDeletion.bounds_eq (equation588CandidatePieceLayer piece))).symm
        (iso.incidenceIso.lineEquiv.symm line)).1 =
      wholeDeletion.lineEquiv (equation588PieceLineToCandidateRaw sequence piece
        (pieceDeletion.lineEquiv.symm line)) := by
  let original := (equation588CandidateLayerCutLineEquiv sequence piece).symm
    (pieceDeletion.lineEquiv.symm line)
  let native := wholeDeletion.layerCutOriginalLineEquiv (equation588CandidatePieceLayer piece) original
  have forward : iso.incidenceIso.lineEquiv native = line := by
    rw [lines]
    simp only [native, original, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  have inverse : iso.incidenceIso.lineEquiv.symm line = native :=
    (iso.incidenceIso.lineEquiv.symm_apply_eq).mpr forward.symm
  rw [inverse]
  have mapped := wholeDeletion.layerCutOriginalLineEquiv_source
    (equation588CandidatePieceLayer piece) original
  have encoded := equation588CandidateLayerCutLineEquiv_encoded sequence piece original
  have originalName : equation588CandidateLayerCutLineEquiv sequence piece original =
      pieceDeletion.lineEquiv.symm line :=
    (equation588CandidateLayerCutLineEquiv sequence piece).apply_symm_apply _
  rw [originalName] at encoded
  exact mapped.trans (congrArg wholeDeletion.lineEquiv encoded.symm)

include lines in
/-- Reindexing the actual native closed history yields exactly the whole
trajectory on the ORIGINAL source-piece particles. The start and terminal
are unchanged; in particular a partial layer remains partial. -/
theorem section5OriginalPieceCutAllO_historyReader
    {d : ℕ} (labels : NormalizedLineLabeling target.incidence)
    (gamma : RawTrajectory d target.incidence.lineCount) (start terminal : ℝ≥0) :
    let nativeData := target.layerCutMoleculeData wholeDeletion.target_wellFormed
      (AtomLayer.cast wholeDeletion.bounds_eq (equation588CandidatePieceLayer piece))
    let cutLabels := MoleculeDataIso.canonicalNormalizedLineLabeling nativeData
    finiteLabelHistoryEquiv iso.lineFinEquiv terminal
      (restrictTrajectory (fun time particle => gamma (time + start)
        (labels ((target.layerCutLineEquivIdentity
          (AtomLayer.cast wholeDeletion.bounds_eq (equation588CandidatePieceLayer piece))).symm
            (cutLabels.symm particle)).1)) terminal) =
      restrictTrajectory (fun time particle => gamma (time + start)
        (labels (wholeDeletion.lineEquiv (equation588PieceLineToCandidateRaw sequence piece
          (pieceDeletion.lineEquiv.symm (Identity.equivFin.symm particle)))))) terminal := by
  funext time particle
  change gamma (time.1 + start)
      (labels ((target.layerCutLineEquivIdentity
        (AtomLayer.cast wholeDeletion.bounds_eq (equation588CandidatePieceLayer piece))).symm
          (iso.incidenceIso.lineEquiv.symm (Identity.equivFin.symm particle))).1) = _
  exact congrArg (fun line => gamma (time.1 + start) (labels line))
    (section5OriginalPieceCutAllO_lineReader sequence piece wholeDeletion pieceDeletion iso lines
      (Identity.equivFin.symm particle))

end
end Boltzmann.HardSphere
