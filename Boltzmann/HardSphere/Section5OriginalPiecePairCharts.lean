module

public import Boltzmann.HardSphere.Section5OriginalPiecePhysicalCharts

/-!
# The same unordered physical pair across original piece charts

Lift the proved single-particle readers through the literal unordered pair
map. Native-cut inclusion matches the original whole particle pair after
its deletion count cast. The full native/piece comparison followed by the
original piece labeling is exactly its own deletion count cast. Neither
pair identity is an extra compatibility premise.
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

/-- The native cut's physical pair is the SAME original whole pair, with
only the genuine whole-deletion count transport applied. -/
theorem section5OriginalPieceNativePair_ambient
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pair : DistinctParticlePair (sequence.pieces piece).1.data.incidence.lineCount) :
    (particlePair target wholeDeletion.target_wellFormed
      (AtomLayer.cast wholeDeletion.bounds_eq (equation588CandidatePieceLayer piece))
      (MoleculeDataIso.canonicalNormalizedLineLabeling _)
      (wholeDeletion.transportNormalizedLineLabeling labels)
      (distinctLabelPairCongr
        (section5OriginalPieceNativeParticles sequence piece wholeDeletion pieceLabels) pair)).1 =
      Sym2.map (fun particle => finCongr wholeDeletion.lineCount_eq
        (labels (equation588PieceLineToCandidateRaw sequence piece (pieceLabels.symm particle))))
        pair.1 := by
  change Sym2.map _ (Sym2.map _ pair.1) = _
  rw [Sym2.map_map]
  apply congrArg (fun reader => Sym2.map reader pair.1)
  funext particle
  exact (section5OriginalPieceNativeParticles_ambient sequence piece wholeDeletion pieceLabels
    (wholeDeletion.transportNormalizedLineLabeling labels) particle).trans
      (wholeDeletion.transportNormalizedLineLabeling_apply labels
        (equation588PieceLineToCandidateRaw sequence piece (pieceLabels.symm particle)))

/-- The native comparison's physical pair in the ORIGINAL piece labels
is precisely the independently deleted source-piece pair. -/
theorem section5OriginalPieceNativePair_target
    {pieceTarget : MoleculeData}
    (pieceDeletion : AllODeletion (sequence.pieces piece).1.data pieceTarget)
    (iso : MoleculeDataIso
      (target.layerCutMoleculeData wholeDeletion.target_wellFormed
        (AtomLayer.cast wholeDeletion.bounds_eq (equation588CandidatePieceLayer piece))) pieceTarget)
    (lines : iso.incidenceIso.lineEquiv =
      (wholeDeletion.layerCutOriginalLineEquiv (equation588CandidatePieceLayer piece)).symm.trans
        ((equation588CandidateLayerCutLineEquiv sequence piece).trans pieceDeletion.lineEquiv))
    (pair : DistinctParticlePair (sequence.pieces piece).1.data.incidence.lineCount) :
    distinctLabelPairCongr
        ((MoleculeDataIso.canonicalNormalizedLineLabeling pieceTarget).symm.trans
          (pieceDeletion.transportNormalizedLineLabeling pieceLabels))
      (distinctLabelPairCongr iso.lineFinEquiv
        (distinctLabelPairCongr
          (section5OriginalPieceNativeParticles sequence piece wholeDeletion pieceLabels) pair)) =
      distinctLabelPairCongr (finCongr pieceDeletion.lineCount_eq) pair := by
  apply Subtype.ext
  change Sym2.map _ (Sym2.map _ (Sym2.map _ pair.1)) = Sym2.map _ pair.1
  rw [Sym2.map_map, Sym2.map_map]
  apply congrArg (fun reader => Sym2.map reader pair.1)
  funext particle
  exact section5OriginalPieceNativeParticles_target sequence piece wholeDeletion pieceLabels
    pieceDeletion iso lines particle

end
end Boltzmann.HardSphere
