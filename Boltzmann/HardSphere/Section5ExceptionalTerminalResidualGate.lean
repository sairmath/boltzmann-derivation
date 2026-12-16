module

public import Boltzmann.HardSphere.Section5ExceptionalTerminalCutAllO
public import Boltzmann.Molecule.Definition317ResidualLocalGeometricGate
public import Boltzmann.Molecule.Definition317GeometricPrescriptionNaturality
public import Boltzmann.Molecule.Section5LayerCutPhysicalGate

/-!
# Actual original-piece residual test for an exceptional-terminal source

The complete structural cut/deletion comparison constructs the original
piece test directly in its supplied physical labels. The same closed
history and unordered pair are proved through the original line reader;
all original initial links remain inside the complete data isomorphism.
This is the deterministic witness consumed by the existing structural
supported-piece collision theorem. No terminal regularity is required.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5ExceptionalTerminalResidualGate
open Classical Boltzmann.Molecule
open MoleculeData.Section5LayerCutGoverning Definition317GeometricGateNormalForm
open scoped NNReal
noncomputable section

/-- A whole residual on the actual original full structural splice gives
its original piece's geometric next test on the SAME closed history and
physical pair. The partial duration stays `query`, and the terminal piece
need not have regular-family qualification or root descent. -/
theorem full_sourcePieceResidual_physicalGeometricNext
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence : Section15StructuralSequence parameters ell H)
    (full : ∀ piece, (sequence.pieces piece).1.data.IsFull)
    (piece : PositiveCumulantLayerIndex ell.1)
    {target pieceTarget : MoleculeData} {d : ℕ}
    (wholeDeletion : AllODeletion (equation588CandidateMoleculeData sequence) target)
    (pieceDeletion : AllODeletion (sequence.pieces piece).1.data pieceTarget)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    (presentations : (equation588CandidateMoleculeData sequence).incidence.Definition73AtomBranchPresentationFamily)
    {tau : PositiveLayerWidth} {epsilon : ℝ}
    (state : Definition73AllEdgeRealAssociatedVariables d (equation588CandidateMoleculeData sequence).incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (stateDomain : state.2 ∈ definition73RealAssociatedTimeDomain
      (equation588CandidateMoleculeData sequence).layers tau)
    (distinct : Function.Injective state.2)
    {gamma : RawTrajectory d target.incidence.lineCount}
    (admissible : AdmissibleTrajectory epsilon gamma)
    (whole : AssociatedTopologicalReduction target epsilon gamma tau.1)
    (actualDomain : whole.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain target.layers tau)
    (pieceGamma : RawTrajectory d (sequence.pieces piece).1.data.incidence.lineCount)
    (pieceAdmissible : AdmissibleTrajectory epsilon pieceGamma)
    (query : ℝ≥0) (queryPositive : 0 < query) (bounded : query ≤ tau.1)
    (reader : ∀ time ≤ query, ∀ line : (sequence.pieces piece).1.data.incidence.Line,
      gamma (time + ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1)
        (wholeDeletion.transportNormalizedLineLabeling labels
          (wholeDeletion.lineEquiv (equation588PieceLineToCandidateRaw sequence piece line))) =
      pieceGamma time (pieceLabels line))
    (piecePair : DistinctParticlePair (sequence.pieces piece).1.data.incidence.lineCount)
    (wholePair : DistinctParticlePair (equation588CandidateMoleculeData sequence).incidence.lineCount)
    (pairReader : wholePair.1 = Sym2.map
      (fun particle => labels (equation588PieceLineToCandidateRaw sequence piece (pieceLabels.symm particle)))
      piecePair.1)
    (residual : InitialPastResidual (wholeDeletion.transportNormalizedLineLabeling labels) whole
      (query + ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1)
      (distinctLabelPairCongr (finCongr wholeDeletion.lineCount_eq) wholePair)) :
    ∃ completed,
      Definition317GeometricPrefix (epsilon := epsilon) tau.1
        (pieceDeletion.transportNormalizedLineLabeling pieceLabels)
        (finiteLabelHistoryEquiv (finCongr pieceDeletion.lineCount_eq) query
          (restrictTrajectory pieceGamma query)) completed ∧
      MoleculePrescribedGate pieceTarget (pieceDeletion.transportNormalizedLineLabeling pieceLabels)
        completed (distinctLabelPairCongr (finCongr pieceDeletion.lineCount_eq) piecePair) := by
  obtain ⟨iso, lineReader, _linkReader⟩ :=
    Section5ExceptionalTerminalCutAllO.full_sourcePiece_cutAllO_dataIso sequence full piece
      wholeDeletion pieceDeletion labels presentations tau whole.epsilon_pos whole.dimension_at_least_two
      state regular stateDomain distinct
  let layer := AtomLayer.cast wholeDeletion.bounds_eq (equation588CandidatePieceLayer piece)
  let cut := target.layerCutMoleculeData wholeDeletion.target_wellFormed layer
  let cutLabels := MoleculeDataIso.canonicalNormalizedLineLabeling cut
  let targetLabels := pieceDeletion.transportNormalizedLineLabeling pieceLabels
  let ambientLabels := wholeDeletion.transportNormalizedLineLabeling labels
  let particles := cutLabels.symm.trans (iso.incidenceIso.lineEquiv.trans targetLabels)
  let castPiece := finCongr pieceDeletion.lineCount_eq
  let start := ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1
  let nativePair := (distinctLabelPairCongr particles).symm (distinctLabelPairCongr castPiece piecePair)
  have embedded (particle : Fin (sequence.pieces piece).1.data.incidence.lineCount) :
      particleEmbedding target wholeDeletion.target_wellFormed layer cutLabels ambientLabels
          (particles.symm (castPiece particle)) =
        finCongr wholeDeletion.lineCount_eq
          (labels (equation588PieceLineToCandidateRaw sequence piece (pieceLabels.symm particle))) := by
    change ambientLabels ((target.layerCutLineEquivIdentity layer).symm
      (cutLabels.symm (cutLabels (iso.incidenceIso.lineEquiv.symm
        (targetLabels.symm (castPiece particle)))))).1 = _
    rw [Equiv.symm_apply_apply, lineReader]
    have name : pieceDeletion.lineEquiv.symm (targetLabels.symm (castPiece particle)) =
        pieceLabels.symm particle := by
      apply pieceDeletion.lineEquiv.injective
      rw [Equiv.apply_symm_apply]
      apply targetLabels.injective
      rw [Equiv.apply_symm_apply]
      change castPiece particle =
        pieceDeletion.transportNormalizedLineLabeling pieceLabels
          (pieceDeletion.lineEquiv (pieceLabels.symm particle))
      rw [pieceDeletion.transportNormalizedLineLabeling_apply, Equiv.apply_symm_apply]
    rw [name]
    exact wholeDeletion.transportNormalizedLineLabeling_apply labels _
  have pairEq : particlePair target wholeDeletion.target_wellFormed layer cutLabels ambientLabels nativePair =
      distinctLabelPairCongr (finCongr wholeDeletion.lineCount_eq) wholePair := by
    apply Subtype.ext
    change Sym2.map (particleEmbedding target wholeDeletion.target_wellFormed layer cutLabels ambientLabels)
      (Sym2.map particles.symm (Sym2.map castPiece piecePair.1)) =
        Sym2.map (finCongr wholeDeletion.lineCount_eq) wholePair.1
    rw [pairReader]
    simp only [Sym2.map_map]
    exact congrArg (fun f => Sym2.map f piecePair.1) (funext embedded)
  have targetLowest : target.layers.bounds.ellLo = 1 := by
    rw [← wholeDeletion.bounds_eq]
    rfl
  have layerValue : layer.1 = piece.1 := AtomLayer.val_cast wholeDeletion.bounds_eq _
  have startEq : ((layer.1 - target.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau.1 = start := by
    rw [layerValue, targetLowest]
  have finish : tau.1 + start = (piece.1 : ℝ≥0) * tau.1 := by
    calc
      _ = ((piece.1 - 1 + 1 : ℕ) : ℝ≥0) * tau.1 := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
      _ = _ := by rw [Nat.sub_add_cancel (Finset.mem_Icc.mp piece.2).1]
  have upper : query + start ≤ ((layer.1 - target.layers.bounds.ellLo + 1 : ℕ) : ℝ≥0) * tau.1 := by
    rw [layerValue, targetLowest, Nat.sub_add_cancel (Finset.mem_Icc.mp piece.2).1, ← finish]
    exact add_le_add bounded le_rfl
  have totalBound : query + start ≤ associatedTransportTime target tau.1 := by
    rw [← associatedTransportTime_eq_of_bounds wholeDeletion.bounds_eq]
    change _ ≤ ((ell.1 - 1 + 1 : ℕ) : ℝ≥0) * tau.1
    rw [Nat.sub_add_cancel (Finset.mem_Icc.mp ell.2).1]
    calc
      _ ≤ tau.1 + start := add_le_add bounded le_rfl
      _ = _ := finish
      _ ≤ _ := by gcongr; exact_mod_cast (Finset.mem_Icc.mp piece.2).2
  have nativeResidual : InitialPastResidual ambientLabels whole (query + start)
      (particlePair target wholeDeletion.target_wellFormed layer cutLabels ambientLabels nativePair) := by
    rw [pairEq]
    exact residual
  have tested := initialPastResidual_local_geometricNext admissible whole wholeDeletion.target_isCMolecule
    actualDomain layer (query + start) totalBound (by rw [startEq]; exact lt_add_of_pos_left start queryPositive)
    upper cutLabels nativePair nativeResidual
  dsimp only at tested
  rw [startEq, add_tsub_cancel_right] at tested
  let localHistory : TrajectoryHistory d cut.incidence.lineCount query :=
    restrictTrajectory (fun time particle => gamma (time + start)
      (ambientLabels (((target.layerCutLineEquivIdentity layer).symm (cutLabels.symm particle)).1))) query
  change ∃ completed, Definition317GeometricPrefix (epsilon := epsilon) tau.1 cutLabels localHistory completed ∧
    MoleculePrescribedGate cut cutLabels completed nativePair at tested
  let pieceHistory : AdmissibleHistory d (sequence.pieces piece).1.data.incidence.lineCount epsilon query :=
    ⟨restrictTrajectory pieceGamma query, ⟨pieceGamma, pieceAdmissible, rfl⟩⟩
  let targetHistory := admissibleHistoryEquiv castPiece epsilon query pieceHistory
  have same : finiteLabelHistoryEquiv particles query localHistory = targetHistory.1 := by
    funext time particle
    obtain ⟨line, rfl⟩ := (pieceDeletion.lineEquiv.trans targetLabels).surjective particle
    change gamma (time.1 + start)
      (ambientLabels ((target.layerCutLineEquivIdentity layer).symm
        (cutLabels.symm (cutLabels (iso.incidenceIso.lineEquiv.symm
          (targetLabels.symm (targetLabels (pieceDeletion.lineEquiv line))))))).1) =
      pieceGamma time.1 (castPiece.symm (targetLabels (pieceDeletion.lineEquiv line)))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, lineReader, Equiv.symm_apply_apply]
    change gamma (time.1 + start)
      (ambientLabels (wholeDeletion.lineEquiv (equation588PieceLineToCandidateRaw sequence piece line))) =
      pieceGamma time.1 (castPiece.symm
        (pieceDeletion.transportNormalizedLineLabeling pieceLabels (pieceDeletion.lineEquiv line)))
    rw [pieceDeletion.transportNormalizedLineLabeling_apply, Equiv.symm_apply_apply]
    exact reader time.1 time.2.2 line
  let sourceHistory := (admissibleHistoryEquiv particles epsilon query).symm targetHistory
  have original : sourceHistory.1 = localHistory :=
    (finiteLabelHistoryEquiv particles query).symm_apply_eq.mpr same.symm
  have compatible (line : cut.incidence.Line) :
      targetLabels (iso.incidenceIso.lineEquiv line) = particles (cutLabels line) := by
    change _ = targetLabels (iso.incidenceIso.lineEquiv (cutLabels.symm (cutLabels line)))
    rw [Equiv.symm_apply_apply]
  have accepted : definition317GeometricGoverning tau.1 cutLabels query sourceHistory nativePair = true := by
    apply (definition317GeometricGoverning_eq_true_iff tau.1 cutLabels query sourceHistory nativePair).mpr
    rw [original]
    exact tested
  have natural := iso.definition317GeometricGoverning_particles tau.1 cutLabels targetLabels particles
    compatible query sourceHistory nativePair
  have mapped : admissibleHistoryEquiv particles epsilon query sourceHistory = targetHistory :=
    (admissibleHistoryEquiv particles epsilon query).apply_symm_apply _
  have mappedPair : distinctLabelPairCongr particles nativePair = distinctLabelPairCongr castPiece piecePair :=
    (distinctLabelPairCongr particles).apply_symm_apply _
  rw [mapped, mappedPair] at natural
  exact (definition317GeometricGoverning_eq_true_iff tau.1 targetLabels query targetHistory
    (distinctLabelPairCongr castPiece piecePair)).mp (natural.symm.trans accepted)

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5ExceptionalTerminalResidualGate
