module

public import Boltzmann.HardSphere.Section5OriginalPieceCutAllOHistory
public import Boltzmann.Molecule.Section5LayerCutPhysicalGate

/-!
# Exact particle charts from original pieces to the native C cut

The original piece chart passes through the actual full cut-line carrier
and actual whole deletion. Its ambient particle is the original source
particle's genuine deletion image. The constructed complete comparison
then sends that same particle to the independently deleted original piece
with its ORIGINAL supplied labeling, using the literal count cast.
No compatibility equation is assumed beyond the complete comparison's
already proved line map. Empty lines and arbitrary original labels remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule
open MoleculeData.Section5LayerCutGoverning
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
  (piece : PositiveCumulantLayerIndex ell.1)
  {target : MoleculeData}
  (wholeDeletion : AllODeletion (equation588CandidateMoleculeData sequence) target)
  (pieceLabels : NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)

/-- Exact original piece particles as particles of the genuine native
whole-deletion cut; all original occurring lines, including empty, remain. -/
def section5OriginalPieceNativeParticles :
    Fin (sequence.pieces piece).1.data.incidence.lineCount ≃
      Fin (target.layerCutMoleculeData wholeDeletion.target_wellFormed
        (AtomLayer.cast wholeDeletion.bounds_eq (equation588CandidatePieceLayer piece))).incidence.lineCount :=
  pieceLabels.symm.trans ((equation588CandidateLayerCutLineEquiv sequence piece).symm.trans
    ((wholeDeletion.layerCutOriginalLineEquiv (equation588CandidatePieceLayer piece)).trans
      (MoleculeDataIso.canonicalNormalizedLineLabeling _)))

/-- The actual native-cut particle embedding reads the ORIGINAL source
piece particle inside the genuine whole-deletion target. -/
theorem section5OriginalPieceNativeParticles_ambient
    (labels : NormalizedLineLabeling target.incidence)
    (particle : Fin (sequence.pieces piece).1.data.incidence.lineCount) :
    particleEmbedding target wholeDeletion.target_wellFormed
        (AtomLayer.cast wholeDeletion.bounds_eq (equation588CandidatePieceLayer piece))
        (MoleculeDataIso.canonicalNormalizedLineLabeling _) labels
        (section5OriginalPieceNativeParticles sequence piece wholeDeletion pieceLabels particle) =
      labels (wholeDeletion.lineEquiv (equation588PieceLineToCandidateRaw sequence piece
        (pieceLabels.symm particle))) := by
  let original := (equation588CandidateLayerCutLineEquiv sequence piece).symm (pieceLabels.symm particle)
  change labels (((target.layerCutLineEquivIdentity
    (AtomLayer.cast wholeDeletion.bounds_eq (equation588CandidatePieceLayer piece))).symm
      (wholeDeletion.layerCutOriginalLineEquiv (equation588CandidatePieceLayer piece) original)).1) = _
  have reader := wholeDeletion.layerCutOriginalLineEquiv_source (equation588CandidatePieceLayer piece) original
  have encoded := equation588CandidateLayerCutLineEquiv_encoded sequence piece original
  have name : equation588CandidateLayerCutLineEquiv sequence piece original = pieceLabels.symm particle :=
    (equation588CandidateLayerCutLineEquiv sequence piece).apply_symm_apply _
  rw [name] at encoded
  exact congrArg labels (reader.trans (congrArg wholeDeletion.lineEquiv encoded.symm))

/-- Through the actual complete comparison, the same particle has exactly
its original piece's deletion count name. Arbitrary piece labels survive. -/
theorem section5OriginalPieceNativeParticles_target
    {pieceTarget : MoleculeData}
    (pieceDeletion : AllODeletion (sequence.pieces piece).1.data pieceTarget)
    (iso : MoleculeDataIso
      (target.layerCutMoleculeData wholeDeletion.target_wellFormed
        (AtomLayer.cast wholeDeletion.bounds_eq (equation588CandidatePieceLayer piece))) pieceTarget)
    (lines : iso.incidenceIso.lineEquiv =
      (wholeDeletion.layerCutOriginalLineEquiv (equation588CandidatePieceLayer piece)).symm.trans
        ((equation588CandidateLayerCutLineEquiv sequence piece).trans pieceDeletion.lineEquiv))
    (particle : Fin (sequence.pieces piece).1.data.incidence.lineCount) :
    ((MoleculeDataIso.canonicalNormalizedLineLabeling pieceTarget).symm.trans
      (pieceDeletion.transportNormalizedLineLabeling pieceLabels))
        (iso.lineFinEquiv
          (section5OriginalPieceNativeParticles sequence piece wholeDeletion pieceLabels particle)) =
      finCongr pieceDeletion.lineCount_eq particle := by
  change pieceDeletion.transportNormalizedLineLabeling pieceLabels
    (iso.incidenceIso.lineEquiv
      (wholeDeletion.layerCutOriginalLineEquiv (equation588CandidatePieceLayer piece)
        ((equation588CandidateLayerCutLineEquiv sequence piece).symm (pieceLabels.symm particle)))) = _
  rw [lines]
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply,
    pieceDeletion.transportNormalizedLineLabeling_apply]

end
end Boltzmann.HardSphere
