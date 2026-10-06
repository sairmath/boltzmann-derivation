module

public import Boltzmann.HardSphere.Section5OriginalPieceCutAllOHistory
public import Boltzmann.Molecule.OriginalPieceGeometricContact

/-!
# Original supported-piece histories in arbitrary original particle charts

The existing physical whole/piece reader identifies the canonical history
of the constructed Figure-11 test with the SAME piece trajectory in its
original supplied labels. Its actual admissibility then transports the
genuine prefix/next test by the already proved geometric Boolean law.
No selected-certificate or additional exceptional-set construction is used.
The physical reader remains an explicit intermediate input, to be supplied
by the existing original supported-history theorem.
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
  {target pieceTarget : MoleculeData} {d : ℕ}
  (wholeDeletion : AllODeletion (equation588CandidateMoleculeData sequence) target)
  (pieceDeletion : AllODeletion (sequence.pieces piece).1.data pieceTarget)
  (labels : NormalizedLineLabeling target.incidence)
  (pieceLabels : NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
  (gamma : RawTrajectory d target.incidence.lineCount)
  (pieceGamma : RawTrajectory d (sequence.pieces piece).1.data.incidence.lineCount)
  (start terminal : ℝ≥0)
  (reader : ∀ time ≤ terminal, ∀ line : (sequence.pieces piece).1.data.incidence.Line,
    gamma (time + start)
        (labels (wholeDeletion.lineEquiv (equation588PieceLineToCandidateRaw sequence piece line))) =
      pieceGamma time (pieceLabels line))

include reader in
/-- Exact closed-history equality in the ORIGINAL supplied piece labels,
including every original particle and both closed endpoints. -/
theorem section5OriginalPieceHistory_arbitraryLabels :
    finiteLabelHistoryEquiv
      ((MoleculeDataIso.canonicalNormalizedLineLabeling pieceTarget).symm.trans
        (pieceDeletion.transportNormalizedLineLabeling pieceLabels)) terminal
      (restrictTrajectory (fun time particle => gamma (time + start)
        (labels (wholeDeletion.lineEquiv (equation588PieceLineToCandidateRaw sequence piece
          (pieceDeletion.lineEquiv.symm (Identity.equivFin.symm particle)))))) terminal) =
      finiteLabelHistoryEquiv (finCongr pieceDeletion.lineCount_eq) terminal
        (restrictTrajectory pieceGamma terminal) := by
  funext time particle
  obtain ⟨line, rfl⟩ :=
    (pieceDeletion.lineEquiv.trans (pieceDeletion.transportNormalizedLineLabeling pieceLabels)).surjective particle
  change gamma (time.1 + start)
      (labels (wholeDeletion.lineEquiv (equation588PieceLineToCandidateRaw sequence piece
        (pieceDeletion.lineEquiv.symm
          ((pieceDeletion.transportNormalizedLineLabeling pieceLabels).symm
            (pieceDeletion.transportNormalizedLineLabeling pieceLabels (pieceDeletion.lineEquiv line))))))) =
    pieceGamma time.1 ((finCongr pieceDeletion.lineCount_eq).symm
      (pieceDeletion.transportNormalizedLineLabeling pieceLabels (pieceDeletion.lineEquiv line)))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    pieceDeletion.transportNormalizedLineLabeling_apply, Equiv.symm_apply_apply]
  exact reader time.1 time.2.2 line

include reader in
/-- Actual piece admissibility and the physical history reader put the
constructed canonical geometric test into the existing source-support
collision iff, in its ORIGINAL arbitrary particle labels. -/
theorem section5OriginalPiece_geometricNext_arbitraryLabels
    {epsilon : ℝ} (tau : ℝ≥0) (admissible : AdmissibleTrajectory epsilon pieceGamma)
    (pair : DistinctParticlePair pieceTarget.incidence.lineCount)
    (tested : ∃ completed,
      Definition317GeometricPrefix (epsilon := epsilon) tau
        (MoleculeDataIso.canonicalNormalizedLineLabeling pieceTarget)
        (restrictTrajectory (fun time particle => gamma (time + start)
          (labels (wholeDeletion.lineEquiv (equation588PieceLineToCandidateRaw sequence piece
            (pieceDeletion.lineEquiv.symm (Identity.equivFin.symm particle)))))) terminal) completed ∧
      MoleculePrescribedGate pieceTarget (MoleculeDataIso.canonicalNormalizedLineLabeling pieceTarget)
        completed pair) :
    ∃ completed,
      Definition317GeometricPrefix (epsilon := epsilon) tau
        (pieceDeletion.transportNormalizedLineLabeling pieceLabels)
        (finiteLabelHistoryEquiv (finCongr pieceDeletion.lineCount_eq) terminal
          (restrictTrajectory pieceGamma terminal)) completed ∧
      MoleculePrescribedGate pieceTarget (pieceDeletion.transportNormalizedLineLabeling pieceLabels)
        completed (distinctLabelPairCongr
          ((MoleculeDataIso.canonicalNormalizedLineLabeling pieceTarget).symm.trans
            (pieceDeletion.transportNormalizedLineLabeling pieceLabels)) pair) := by
  let pieceHistory : AdmissibleHistory d (sequence.pieces piece).1.data.incidence.lineCount epsilon terminal :=
    ⟨restrictTrajectory pieceGamma terminal, ⟨pieceGamma, admissible, rfl⟩⟩
  let targetHistory := admissibleHistoryEquiv (finCongr pieceDeletion.lineCount_eq) epsilon terminal pieceHistory
  have history := section5OriginalPieceHistory_arbitraryLabels sequence piece wholeDeletion pieceDeletion
    labels pieceLabels gamma pieceGamma start terminal reader
  exact originalPiece_geometricNext_of_canonical tau
    (pieceDeletion.transportNormalizedLineLabeling pieceLabels) terminal _ pair targetHistory history tested

end
end Boltzmann.HardSphere
