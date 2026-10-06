module

public import Boltzmann.HardSphere.Section5GeometricSpliceInitialReadback

/-!
# Original global reductions from actual ordered source-piece supports

On one original-initial conull set, original mixed reductions on all actual
source-piece geometric prefix trajectories assemble into a genuine reduction of
the original global molecule. The construction recovers the original
initial state and labels, retaining every original C/O atom clock.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5GeometricSupportAssembly
open Classical Boltzmann.Molecule MeasureTheory
open Section5GeometricSourceStages Section5SpliceState Section5GeometricSpliceInitialReadback
open Section5GeometricSourceStagesAE Definition322323GeometricDynamicsIntegral
open scoped NNReal
noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

private theorem ae_matching_piece_reductions_assemble
    (sequence : Section15StructuralSequence parameters ell H)
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount ∂volume,
      ∀ (trajectories : ∀ piece, RawTrajectory d (sequence.pieces piece).1.data.incidence.lineCount)
        (reductions : ∀ piece, AssociatedTopologicalReduction (sequence.pieces piece).1.data epsilon
          (trajectories piece) tau.1),
        (∀ piece, (reductions piece).lineParticleEquiv = pieceLabels piece) →
        (∀ piece, trajectories piece 0 = (fun particle =>
          stage sequence deleted labels pieceLabels hd positive tau
            (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
            (labels (equation588PieceLineToCandidateRaw sequence piece ((pieceLabels piece).symm particle))))) →
        (∀ (current next : PositiveCumulantLayerIndex ell.1) (adjacent : current.1 + 1 = next.1)
          (line : RootLine (sequence.pieces current).1.data.layers),
          trajectories next 0 ((reductions next).lineParticleEquiv
            (sequence.interfaceLineEquiv current next adjacent line).1) =
          trajectories current tau.1 ((reductions current).lineParticleEquiv line.1)) →
        ∃ (gamma : RawTrajectory d (equation588CandidateMoleculeData sequence).incidence.lineCount)
          (actual : AssociatedTopologicalReduction (equation588CandidateMoleculeData sequence) epsilon gamma tau.1),
          gamma 0 = initial ∧ actual.lineParticleEquiv = labels ∧
          ∀ piece atom, actual.absoluteClockAtomTimes (equation588CandidateRawAtom piece atom) =
            (reductions piece).absoluteClockAtomTimes atom := by
  let presentations := fun piece => (sequence.pieces piece).1.wellFormed.definition73AtomBranchPresentationFamily
  filter_upwards [ae_actualReduction_genericity sequence deleted labels pieceLabels
    presentations hd positive tau] with initial generic
  intro trajectories reductions named initialized matching
  have regular := fun piece => (generic piece (trajectories piece) (reductions piece) (initialized piece)).1
  have domains := fun piece => (generic piece (trajectories piece) (reductions piece) (initialized piece)).2.1
  have injective := fun piece => (generic piece (trajectories piece) (reductions piece) (initialized piece)).2.2
  have compatible := Section5CompressionPhases.actualPieceReductions_compressionEndPhases
    sequence trajectories reductions domains matching
  let states := fun piece => ((reductions piece).absoluteClockEdgePhase, (reductions piece).absoluteClockAtomTimes)
  let emptyPhases := fun line => initial (labels line)
  let state := structuralSpliceState sequence states emptyPhases
  let source := equation588CandidateMoleculeData sequence
  let wf := equation588CandidateMoleculeData_wellFormed sequence
  let shifted := (definition73AllEdgeClockOriginMeasurableEquiv
    (((source.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm state
  let gamma := wf.linePathWellFormed.definition73AssembledTrajectory labels shifted.1 shifted.2
  obtain ⟨actual, actualNamed, actualPhases, actualTimes⟩ :=
    structuralSpliceState_actualReduction sequence labels hd positive tau states emptyPhases compatible
      presentations regular domains injective
  have bottomRead := actualGeometricPieceReductions_splice_bottomPhases sequence deleted labels pieceLabels
    hd positive tau initial trajectories reductions named initialized domains matching
  have originZero : actual.realClockOrigin = 0 := by
    simp only [AssociatedTopologicalReduction.realClockOrigin,
      show (equation588CandidateMoleculeData sequence).layers.bounds.ellLo = 1 from rfl,
      Nat.cast_one, sub_self, zero_mul]
  refine ⟨gamma, actual, ?_, actualNamed, ?_⟩
  · funext particle
    let line := labels.symm particle
    have read := actual.absoluteClockEdgePhase_bottomEndOf_eq_initial line
    change actual.absoluteClockEdgePhase _ = Kinetic.freeTransport (-actual.realClockOrigin)
      (gamma 0 (actual.lineParticleEquiv line)) at read
    rw [actualPhases, originZero, neg_zero, Kinetic.freeTransport_zero, actualNamed] at read
    rw [bottomRead line] at read
    simpa only [line, Equiv.apply_symm_apply] using read.symm
  · intro piece atom
    rw [actualTimes]
    exact congrArg (fun tagged : Equation588TaggedAtom sequence => (reductions tagged.1).absoluteClockAtomTimes tagged.2)
      ((equation588TaggedAtomEquivIdentity sequence).symm_apply_apply ⟨piece, atom⟩)

/-- Genuine original mixed supports on the actual ordered piece geometric
trajectories produce an actual reduction of the original global molecule,
on ONE original-initial conull set before ALL choices of piece reductions.
The physical endpoint matching is proved from the literal prefix fold;
neither it, regularity, nor the global support is a premise. -/
theorem ae_geometricStages_originalReduction
    (sequence : Section15StructuralSequence parameters ell H)
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount ∂volume,
      let trajectories := fun piece =>
        geometricAllOTrajectory (deleted piece) (pieceLabels piece) hd positive tau
          (fun particle => stage sequence deleted labels pieceLabels hd positive tau
            (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
            (labels (equation588PieceLineToCandidateRaw sequence piece ((pieceLabels piece).symm particle))))
      ∀ reductions : ∀ piece, AssociatedTopologicalReduction (sequence.pieces piece).1.data epsilon
          (trajectories piece) tau.1,
        (∀ piece, (reductions piece).lineParticleEquiv = pieceLabels piece) →
        ∃ (gamma : RawTrajectory d (equation588CandidateMoleculeData sequence).incidence.lineCount)
          (actual : AssociatedTopologicalReduction (equation588CandidateMoleculeData sequence) epsilon gamma tau.1),
          gamma 0 = initial ∧ actual.lineParticleEquiv = labels ∧
          ∀ piece atom, actual.absoluteClockAtomTimes (equation588CandidateRawAtom piece atom) =
            (reductions piece).absoluteClockAtomTimes atom := by
  filter_upwards [ae_matching_piece_reductions_assemble sequence deleted labels pieceLabels
    hd positive tau] with initial assemble
  dsimp only
  intro reductions named
  apply assemble _ reductions named
  · intro piece
    funext particle
    rw [geometricAllOTrajectory_zero]
  · intro current next adjacent line
    rw [named current, named next]
    exact adjacent_matching sequence deleted labels pieceLabels hd positive tau initial
      current next adjacent line

/-- Actual geometric support on EVERY complete original piece supplies
an original whole-molecule reduction on one original-initial conull set.
No global geometric support or global selected trajectory is presumed or
concluded here: the result is the physically assembled original reduction. -/
theorem ae_geometricPieceSupport_originalReduction
    (sequence : Section15StructuralSequence parameters ell H)
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount ∂volume,
      (∀ piece : PositiveCumulantLayerIndex ell.1,
        (fun particle => stage sequence deleted labels pieceLabels hd positive tau
          (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
          (labels (equation588PieceLineToCandidateRaw sequence piece ((pieceLabels piece).symm particle)))) ∈
            geometricReductionSupport (deleted piece) (pieceLabels piece) hd positive tau) →
      ∃ (gamma : RawTrajectory d (equation588CandidateMoleculeData sequence).incidence.lineCount)
        (actual : AssociatedTopologicalReduction (equation588CandidateMoleculeData sequence) epsilon gamma tau.1),
        gamma 0 = initial ∧ actual.lineParticleEquiv = labels := by
  filter_upwards [ae_geometricStages_originalReduction sequence deleted labels pieceLabels hd positive tau]
    with initial assemble
  intro supported
  choose reductions named using supported
  obtain ⟨gamma, actual, initialized, actualNamed, _clocks⟩ := assemble reductions named
  exact ⟨gamma, actual, initialized, actualNamed⟩

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5GeometricSupportAssembly
