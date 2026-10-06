module

public import Boltzmann.HardSphere.Section5StructuralPieceAllOReplayAE
public import Boltzmann.Molecule.Section5ActualAllOLayerReplay
public import Boltzmann.Molecule.AssociatedIntegralNaturality

/-!
# Prescribed AllO flow of an original source piece on the actual mixed history

The layer start is fixed before the original-initial AE quantifier. The
actual whole AllO history and the actual source-piece AllO replay are
identified through every original source-piece line, including empty lines.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5SourcePieceTrajectory
open Classical Boltzmann.Molecule MeasureTheory
open scoped NNReal
noncomputable section

private theorem allO_occurs_iff {source target : MoleculeData}
    (deletion : AllODeletion source target) :
    ∀ (sourceLayer : AtomLayer source.layers.bounds) (targetLayer : AtomLayer target.layers.bounds),
      sourceLayer.1 = targetLayer.1 → ∀ line : source.incidence.Line,
      target.layers.LineOccursAt (deletion.lineEquiv line) targetLayer ↔
        source.layers.LineOccursAt line sourceLayer := by
  induction deletion with
  | done =>
      intro sourceLayer targetLayer same line
      have equal : sourceLayer = targetLayer := Subtype.ext same
      rw [equal]
      rfl
  | step first rest ih =>
      intro sourceLayer targetLayer same line
      let middleLayer := AtomLayer.cast first.bounds_eq sourceLayer
      change _ ↔ _
      rw [show (AllODeletion.step first rest).lineEquiv line =
        rest.lineEquiv (first.lineEquiv line) from rfl,
        ih middleLayer targetLayer (by simpa only [middleLayer, AtomLayer.val_cast] using same)]
      unfold LayerData.LineOccursAt
      rw [first.startLayer_map, first.finishLayer_map]
      have casts {a b : LayerBounds} (equal : a = b) (start layer : AtomLayer a)
          (finish : FinishLayer a) :
          ((AtomLayer.cast equal start).1 ≤ (AtomLayer.cast equal layer).1 ∧
            (FinishLayer.cast equal finish).Contains (AtomLayer.cast equal layer)) ↔
          (start.1 ≤ layer.1 ∧ finish.Contains layer) := by
        cases equal
        rfl
      exact casts first.bounds_eq _ _ _

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- Every original source piece follows its genuine prescribed AllO flow
from its original physical layer start, along the same mixed global
trajectory. One original-initial conull set precedes all actual reductions
and all closed local queries. No regular-terminal or free-consumed-end
condition is imposed. -/
theorem ae_actualReduction_sourcePieceAllO_selectedTrajectory
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    {globalTarget pieceTarget : MoleculeData}
    (globalDeletion : AllODeletion (equation588CandidateMoleculeData sequence) globalTarget)
    (pieceDeletion : AllODeletion (sequence.pieces piece).1.data pieceTarget)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : NormalizedLineLabeling pieceTarget.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d (equation588CandidateMoleculeData sequence).incidence.lineCount)
        (r : AssociatedTopologicalReduction (equation588CandidateMoleculeData sequence) epsilon gamma tau.1),
        gamma 0 = initial → r.lineParticleEquiv = labels →
        let start : ℝ≥0 := ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1
        ∀ time ≤ tau.1, ∀ line : (sequence.pieces piece).1.data.incidence.Line,
          (alexanderModifiedDynamicsRegularRealization hd positive
            (section5CausalReplayGoverning pieceLabels)).trajectory
            (fun p => gamma start (labels (equation588PieceLineToCandidateRaw sequence piece
              (pieceDeletion.lineEquiv.symm (pieceLabels.symm p)))))
            time (pieceLabels (pieceDeletion.lineEquiv line)) =
              gamma (time + start) (labels (equation588PieceLineToCandidateRaw sequence piece line)) := by
  let source := equation588CandidateMoleculeData sequence
  let wf := equation588CandidateMoleculeData_wellFormed sequence
  let layer := AtomLayer.cast globalDeletion.bounds_eq (equation588CandidatePieceLayer piece)
  have layerValue : piece.1 = layer.1 :=
    (AtomLayer.val_cast globalDeletion.bounds_eq (equation588CandidatePieceLayer piece)).symm
  let cutLabels : NormalizedLineLabeling
      (globalTarget.layerCutMoleculeData globalDeletion.target_wellFormed layer).incidence := Identity.equivFin
  let start : ℝ≥0 := ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1
  have startBound : start ≤ associatedTransportTime source tau.1 := by
    have indices : piece.1 - 1 ≤ source.layers.bounds.ellHi - source.layers.bounds.ellLo + 1 := by
      change piece.1 - 1 ≤ ell.1 - 1 + 1
      have limits := Finset.mem_Icc.mp piece.2
      omega
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast indices) zero_le
  obtain ⟨particles, naming, comparison⟩ :=
    Section5PieceAllOReplayAE.ae_actualReduction_query_nativeAllOLayer_eq_sourcePieceAllO
      sequence piece globalDeletion pieceDeletion layer layerValue labels cutLabels pieceLabels
      hd positive tau.1 start startBound
  have native := AllODeletion.Section5ActualLayer.ae_actualReduction_allO_nativeLayer_selectedReplay
    globalDeletion hd positive tau (show source.layers.bounds.ellLo = 1 from rfl) labels
    wf.definition73AtomBranchPresentationFamily wf.parentAcyclic.definition73AtomLinearization
  filter_upwards [comparison, native] with initial comparisonGood nativeGood
  intro gamma r initialized labelsEq
  let cutReader := fun particle => labels (globalDeletion.lineEquiv.symm
    ((globalTarget.layerCutLineEquivIdentity layer).symm (cutLabels.symm particle)).1)
  let embedding := MoleculeData.Section5LayerCutGoverning.particleEmbedding
    globalTarget globalDeletion.target_wellFormed layer cutLabels
    (globalDeletion.transportNormalizedLineLabeling labels)
  have embeddingName (p) : (finCongr globalDeletion.lineCount_eq).symm (embedding p) = cutReader p := by
    change (finCongr globalDeletion.lineCount_eq).symm
      (finCongr globalDeletion.lineCount_eq (cutReader p)) = cutReader p
    exact Equiv.symm_apply_apply _ _
  have targetLowest : globalTarget.layers.bounds.ellLo = 1 := by
    rw [← globalDeletion.bounds_eq]
    rfl
  have startName : ((layer.1 - globalTarget.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau.1 = start := by
    rw [← layerValue, targetLowest]
  have actualNative (time : ℝ≥0) (before : time ≤ tau.1) (particle) :
      (alexanderModifiedDynamicsRegularRealization hd positive
        (section5CausalReplayGoverning cutLabels)).trajectory
        (fun p => gamma start (cutReader p)) time particle = gamma (time + start) (cutReader particle) := by
    have result := nativeGood gamma r initialized labelsEq layer cutLabels time before particle
    change (alexanderModifiedDynamicsRegularRealization hd positive
      (section5CausalReplayGoverning cutLabels)).trajectory
      (fun p => gamma (((layer.1 - globalTarget.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau.1)
        ((finCongr globalDeletion.lineCount_eq).symm (embedding p))) time particle =
      gamma (time + ((layer.1 - globalTarget.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau.1)
        ((finCongr globalDeletion.lineCount_eq).symm (embedding particle)) at result
    simpa only [startName, embeddingName] using result
  dsimp only
  intro time before line
  have occurs : globalDeletion.lineEquiv (equation588PieceLineToCandidateRaw sequence piece line) ∈
      globalTarget.layers.linesOccurringAt layer := by
    apply (globalTarget.layers.mem_linesOccurringAt _ _).mpr
    apply (allO_occurs_iff globalDeletion (equation588CandidatePieceLayer piece) layer layerValue _).mpr
    exact equation588PieceLineToCandidateRaw_lineOccursAt sequence piece line
  let occurrence : globalTarget.ExactLayerLine layer := ⟨_, occurs⟩
  let particle := cutLabels (globalTarget.layerCutLineEquivIdentity layer occurrence)
  have particleName : particles particle = pieceLabels (pieceDeletion.lineEquiv line) :=
    naming line occurrence rfl
  have lineName : cutReader particle = labels (equation588PieceLineToCandidateRaw sequence piece line) := by
    change labels (globalDeletion.lineEquiv.symm
      (((globalTarget.layerCutLineEquivIdentity layer).symm
        (cutLabels.symm (cutLabels (globalTarget.layerCutLineEquivIdentity layer occurrence)))).1)) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact congrArg labels (globalDeletion.lineEquiv.symm_apply_apply _)
  have replay := comparisonGood gamma r initialized time particle
  have result := replay.symm.trans (actualNative time before particle)
  simpa only [particleName, lineName] using result

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5SourcePieceTrajectory
