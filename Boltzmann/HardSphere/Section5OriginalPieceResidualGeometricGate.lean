module

public import Boltzmann.HardSphere.Section5OriginalPieceCutAllOComparison
public import Boltzmann.HardSphere.Section5OriginalPieceCutAllOHistory
public import Boltzmann.Molecule.Definition317ResidualSourcePieceGate

/-!
# The actual original-piece geometric test from a whole residual

The original full Figure-11 source, its genuine deletion chains and its
regular mixed state construct the complete native-cut/piece isomorphism.
An arbitrary actual whole C-reader residual then constructs the literal
original-piece geometric prefix and next-atom test. The mapped history is
read back as the SAME whole trajectory on the original piece particles.
No target isomorphism, local witness or history equality is assumed.

This supplies the original-piece witness-transfer step. Matching that
history and pair to the selected supported piece trajectory and consuming
the physical contact equivalence remain separate support consumers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule
open MoleculeData.Section5LayerCutGoverning Definition317GeometricGateNormalForm
open scoped NNReal
noncomputable section

/-- A genuine whole residual produces the original source-piece geometric
next test on the literal original particle history. All target data and
history correspondence are constructed; the original partial duration
`query - start` and original width remain unchanged. -/
theorem section5OriginalPieceResidual_geometricNext
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (full : ∀ piece, (sequence.pieces piece).1.data.IsFull)
    (piece : PositiveCumulantLayerIndex ell.1)
    {target pieceTarget : MoleculeData} {d : ℕ}
    (wholeDeletion : AllODeletion (equation588CandidateMoleculeData sequence) target)
    (pieceDeletion : AllODeletion (sequence.pieces piece).1.data pieceTarget)
    (presentations : (equation588CandidateMoleculeData sequence).incidence.Definition73AtomBranchPresentationFamily)
    {tau : PositiveLayerWidth} {epsilon : ℝ}
    (state : Definition73AllEdgeRealAssociatedVariables d (equation588CandidateMoleculeData sequence).incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (stateDomain : state.2 ∈ definition73RealAssociatedTimeDomain
      (equation588CandidateMoleculeData sequence).layers tau)
    (distinct : Function.Injective state.2)
    {gamma : RawTrajectory d target.incidence.lineCount}
    (labels : NormalizedLineLabeling target.incidence)
    (admissible : AdmissibleTrajectory epsilon gamma)
    (whole : AssociatedTopologicalReduction target epsilon gamma tau.1)
    (actualDomain : whole.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain target.layers tau)
    (query : ℝ≥0) (bounded : query ≤ associatedTransportTime target tau.1)
    (afterLower : ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1 < query)
    (beforeUpper : query ≤ (piece.1 : ℝ≥0) * tau.1)
    (pair : DistinctParticlePair
      (target.layerCutMoleculeData wholeDeletion.target_wellFormed
        (AtomLayer.cast wholeDeletion.bounds_eq (equation588CandidatePieceLayer piece))).incidence.lineCount)
    (residual : InitialPastResidual labels whole query
      (particlePair target wholeDeletion.target_wellFormed
        (AtomLayer.cast wholeDeletion.bounds_eq (equation588CandidatePieceLayer piece))
        (MoleculeDataIso.canonicalNormalizedLineLabeling
          (target.layerCutMoleculeData wholeDeletion.target_wellFormed
            (AtomLayer.cast wholeDeletion.bounds_eq (equation588CandidatePieceLayer piece)))) labels pair)) :
    ∃ iso : MoleculeDataIso
        (target.layerCutMoleculeData wholeDeletion.target_wellFormed
          (AtomLayer.cast wholeDeletion.bounds_eq (equation588CandidatePieceLayer piece))) pieceTarget,
      iso.incidenceIso.lineEquiv =
        (wholeDeletion.layerCutOriginalLineEquiv (equation588CandidatePieceLayer piece)).symm.trans
          ((equation588CandidateLayerCutLineEquiv sequence piece).trans pieceDeletion.lineEquiv) ∧
      iso.incidenceIso.linkEquiv =
        (wholeDeletion.layerCutOriginalLinkEquiv (equation588CandidatePieceLayer piece)).symm.trans
          ((equation588CandidateLayerCutLinkEquiv sequence piece).trans pieceDeletion.linkEquiv) ∧
      let start : ℝ≥0 := ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1
      ∃ completed,
        Definition317GeometricPrefix (epsilon := epsilon) tau.1
          (MoleculeDataIso.canonicalNormalizedLineLabeling pieceTarget)
          (restrictTrajectory (fun time particle => gamma (time + start)
            (labels (wholeDeletion.lineEquiv (equation588PieceLineToCandidateRaw sequence piece
              (pieceDeletion.lineEquiv.symm (Identity.equivFin.symm particle))))))
            (query - start)) completed ∧
        MoleculePrescribedGate pieceTarget (MoleculeDataIso.canonicalNormalizedLineLabeling pieceTarget)
          completed (distinctLabelPairCongr iso.lineFinEquiv pair) := by
  obtain ⟨iso, lines, links⟩ := section5OriginalPieceCutAllO_dataIso sequence full piece wholeDeletion
    pieceDeletion Identity.equivFin presentations tau whole.epsilon_pos whole.dimension_at_least_two
    state regular stateDomain distinct
  let layer := AtomLayer.cast wholeDeletion.bounds_eq (equation588CandidatePieceLayer piece)
  let start : ℝ≥0 := ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1
  have targetLowest : target.layers.bounds.ellLo = 1 := by
    rw [← wholeDeletion.bounds_eq]
    rfl
  have layerValue : layer.1 = piece.1 := AtomLayer.val_cast wholeDeletion.bounds_eq _
  have startEq : ((layer.1 - target.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau.1 = start := by
    exact congrArg₂ (fun index low : ℕ => ((index - low : ℕ) : ℝ≥0) * tau.1)
      layerValue targetLowest
  have lower : ((layer.1 - target.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau.1 < query := by
    rw [startEq]
    exact afterLower
  have upper : query ≤ ((layer.1 - target.layers.bounds.ellLo + 1 : ℕ) : ℝ≥0) * tau.1 := by
    have indexEq : layer.1 - target.layers.bounds.ellLo + 1 = piece.1 :=
      (congrArg₂ (fun index low : ℕ => index - low + 1) layerValue targetLowest).trans
        (Nat.sub_add_cancel (Finset.mem_Icc.mp piece.2).1)
    exact (congrArg (fun index : ℕ => query ≤ (index : ℝ≥0) * tau.1) indexEq).mpr beforeUpper
  have tested := initialPastResidual_sourcePiece_geometricNext admissible whole
    wholeDeletion.target_isCMolecule actualDomain layer query bounded lower upper iso pair residual
  dsimp only at tested
  rw [startEq] at tested
  have history := section5OriginalPieceCutAllO_historyReader sequence piece wholeDeletion pieceDeletion
    iso lines labels gamma start (query - start)
  rw [history] at tested
  exact ⟨iso, lines, links, tested⟩

end
end Boltzmann.HardSphere
