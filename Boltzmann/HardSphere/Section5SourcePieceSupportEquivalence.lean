module

public import Boltzmann.HardSphere.Section5SourcePieceAllOStagesForward
public import Boltzmann.HardSphere.Section5SourcePieceReverseSupport
public import Boltzmann.HardSphere.Section5ActualSourcePieceSupport

/-!
# Original mixed support on the actual ordered source-piece inputs

The forward whole-to-piece support construction is placed on the literal
prefix inputs, using their proved whole-trajectory reader and the genuine
AllO physical relabeling. Together with the reverse construction this
retains the original mixed molecules and all of their C/O clocks.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5SupportEquivalence
open Classical Boltzmann.Molecule MeasureTheory
open Section5SourcePieceStages Section5ReverseSupport
open scoped NNReal
noncomputable section

private theorem physical_input_eq
    {source target : MoleculeData} (deletion : AllODeletion source target)
    (labels : NormalizedLineLabeling source.incidence) {d : ℕ}
    (reader : source.incidence.Line → PhasePoint d) :
    (fun p => reader (deletion.lineEquiv.symm ((deletion.transportNormalizedLineLabeling labels).symm p))) =
      deletion.definition73PhysicalConfigurationMeasurableEquiv d (fun p => reader (labels.symm p)) := by
  funext particle
  obtain ⟨line, rfl⟩ := (deletion.lineEquiv.trans (deletion.transportNormalizedLineLabeling labels)).surjective particle
  change reader (deletion.lineEquiv.symm ((deletion.transportNormalizedLineLabeling labels).symm
    (deletion.transportNormalizedLineLabeling labels (deletion.lineEquiv line)))) = _
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  rw [deletion.transportNormalizedLineLabeling_apply labels line,
    deletion.definition73PhysicalConfigurationMeasurableEquiv_apply, Equiv.symm_apply_apply]

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- ONE original-initial conull set puts every actual original whole
reduction's source-piece supports on their exact ordered prefix AllO
trajectories, retaining all original particle labels and C/O clocks. -/
theorem ae_actualReduction_sourcePieceAllOStage_support
    (sequence : Section15StructuralSequence parameters ell H)
    (globalDeleted : AllODeletedCMolecule (equation588CandidateMoleculeData sequence))
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (originalLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    let pieceLabels := fun piece => (deleted piece).deletion.transportNormalizedLineLabeling (originalLabels piece)
    ∀ᵐ initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount ∂volume,
      let trajectories := fun piece time particle =>
        (alexanderModifiedDynamicsRegularRealization hd positive
          (section5CausalReplayGoverning (pieceLabels piece))).trajectory
          (fun p => equation594SourcePieceAllOStage sequence deleted labels pieceLabels hd positive tau
            (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
            (labels (equation588PieceLineToCandidateRaw sequence piece
              ((deleted piece).deletion.lineEquiv.symm ((pieceLabels piece).symm p))))) time
          ((pieceLabels piece) ((deleted piece).deletion.lineEquiv ((originalLabels piece).symm particle)))
      ∀ (gamma : RawTrajectory d (equation588CandidateMoleculeData sequence).incidence.lineCount)
        (r : AssociatedTopologicalReduction (equation588CandidateMoleculeData sequence) epsilon gamma tau.1),
        gamma 0 = initial → r.lineParticleEquiv = labels →
        ∀ piece, ∃ actual : AssociatedTopologicalReduction (sequence.pieces piece).1.data epsilon
          (trajectories piece) tau.1,
          actual.lineParticleEquiv = originalLabels piece ∧ actual.absoluteClockAtomTimes =
            fun atom => r.absoluteClockAtomTimes (equation588CandidateRawAtom piece atom) := by
  let pieceLabels := fun piece => (deleted piece).deletion.transportNormalizedLineLabeling (originalLabels piece)
  filter_upwards [ae_actualReduction_sourcePieceAllOStage_inputs sequence globalDeleted deleted labels pieceLabels
    hd positive tau,
    ae_all_iff.mpr (fun piece => Section5SourcePieceSupport.ae_actualReduction_sourcePieceAllO_support
      sequence piece (deleted piece).deletion labels (originalLabels piece) hd positive tau)]
    with initial inputs supports
  dsimp only
  intro gamma r initialized named piece
  have result := supports piece gamma r initialized named
  have inputEq : (fun p => equation594SourcePieceAllOStage sequence deleted labels pieceLabels hd positive tau
      (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
      (labels (equation588PieceLineToCandidateRaw sequence piece
        ((deleted piece).deletion.lineEquiv.symm ((pieceLabels piece).symm p))))) =
      (deleted piece).deletion.definition73PhysicalConfigurationMeasurableEquiv d
        (fun p => gamma (((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1)
          (labels (equation588PieceLineToCandidateRaw sequence piece ((originalLabels piece).symm p)))) := by
    refine (physical_input_eq (deleted piece).deletion (originalLabels piece)
      (fun line => equation594SourcePieceAllOStage sequence deleted labels pieceLabels hd positive tau
        (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
        (labels (equation588PieceLineToCandidateRaw sequence piece line)))).trans ?_
    apply congrArg ((deleted piece).deletion.definition73PhysicalConfigurationMeasurableEquiv d)
    funext p
    exact inputs gamma r initialized named piece ((originalLabels piece).symm p)
  have trajectoryEq :
      (fun time particle =>
        (alexanderModifiedDynamicsRegularRealization hd positive
          (section5CausalReplayGoverning (pieceLabels piece))).trajectory
          (fun p => equation594SourcePieceAllOStage sequence deleted labels pieceLabels hd positive tau
            (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
            (labels (equation588PieceLineToCandidateRaw sequence piece
              ((deleted piece).deletion.lineEquiv.symm ((pieceLabels piece).symm p))))) time
          ((pieceLabels piece) ((deleted piece).deletion.lineEquiv ((originalLabels piece).symm particle)))) =
      (fun time particle =>
        (alexanderModifiedDynamicsRegularRealization hd positive
          (section5CausalReplayGoverning (pieceLabels piece))).trajectory
          ((deleted piece).deletion.definition73PhysicalConfigurationMeasurableEquiv d
            (fun p => gamma (((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1)
              (labels (equation588PieceLineToCandidateRaw sequence piece ((originalLabels piece).symm p)))))
          time (finCongr (deleted piece).deletion.lineCount_eq particle)) := by
    funext time particle
    rw [inputEq]
    have particleEq := (deleted piece).deletion.transportNormalizedLineLabeling_apply
      (originalLabels piece) ((originalLabels piece).symm particle)
    rw [Equiv.apply_symm_apply] at particleEq
    exact congrArg (fun p => (alexanderModifiedDynamicsRegularRealization hd positive
      (section5CausalReplayGoverning (pieceLabels piece))).trajectory
      ((deleted piece).deletion.definition73PhysicalConfigurationMeasurableEquiv d
        (fun q => gamma (((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1)
          (labels (equation588PieceLineToCandidateRaw sequence piece ((originalLabels piece).symm q))))) time p) particleEq
  erw [trajectoryEq]
  exact result

/-- The original whole AllO replay's ORIGINAL mixed reduction support is
exactly the conjunction of the original mixed piece supports at the actual
ordered prefix inputs. ONE original-initial AE set works before EVERY
prescribed global C/O clock profile. Each piece reads that same profile
through the true tagged-atom embedding, retaining empty particle lines. -/
theorem ae_globalAllOReplay_support_iff_sourcePieceAllOStage_support
    (sequence : Section15StructuralSequence parameters ell H)
    (globalDeleted : AllODeletedCMolecule (equation588CandidateMoleculeData sequence))
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (originalLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    let pieceLabels := fun piece => (deleted piece).deletion.transportNormalizedLineLabeling (originalLabels piece)
    ∀ᵐ initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount ∂volume,
      let whole := fun time particle =>
        (alexanderModifiedDynamicsRegularRealization hd positive
          (section5CausalReplayGoverning (globalDeleted.deletion.transportNormalizedLineLabeling labels))).trajectory
          (globalDeleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d initial)
          time (finCongr globalDeleted.deletion.lineCount_eq particle)
      let trajectories := fun piece time particle =>
        (alexanderModifiedDynamicsRegularRealization hd positive
          (section5CausalReplayGoverning (pieceLabels piece))).trajectory
          (fun p => equation594SourcePieceAllOStage sequence deleted labels pieceLabels hd positive tau
            (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
            (labels (equation588PieceLineToCandidateRaw sequence piece
              ((deleted piece).deletion.lineEquiv.symm ((pieceLabels piece).symm p))))) time
          ((pieceLabels piece) ((deleted piece).deletion.lineEquiv ((originalLabels piece).symm particle)))
      ∀ clocks : Definition73RealAtomTimes (equation588CandidateMoleculeData sequence).incidence,
        (∃ actual : AssociatedTopologicalReduction (equation588CandidateMoleculeData sequence) epsilon whole tau.1,
          actual.lineParticleEquiv = labels ∧ actual.absoluteClockAtomTimes = clocks) ↔
        ∀ piece, ∃ actual : AssociatedTopologicalReduction (sequence.pieces piece).1.data epsilon
          (trajectories piece) tau.1,
          actual.lineParticleEquiv = originalLabels piece ∧ actual.absoluteClockAtomTimes =
            fun atom => clocks (equation588CandidateRawAtom piece atom) := by
  let pieceLabels := fun piece => (deleted piece).deletion.transportNormalizedLineLabeling (originalLabels piece)
  filter_upwards [ae_actualReduction_sourcePieceAllOStage_support sequence globalDeleted deleted labels originalLabels
    hd positive tau,
    ae_sourcePieceAllOStage_globalAllO_support sequence globalDeleted.deletion deleted labels pieceLabels originalLabels
      hd positive tau] with initial forward reverse
  dsimp only
  intro clocks
  constructor
  · rintro ⟨actual, named, clockEq⟩
    have initialized :
        (fun particle => (alexanderModifiedDynamicsRegularRealization hd positive
          (section5CausalReplayGoverning (globalDeleted.deletion.transportNormalizedLineLabeling labels))).trajectory
          (globalDeleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d initial)
          0 (finCongr globalDeleted.deletion.lineCount_eq particle)) = initial := by
      funext particle
      rw [ModifiedDynamicsRegularRealization.trajectory_zero]
      exact globalDeleted.deletion.definition73PhysicalConfigurationMeasurableEquiv_apply initial particle
    intro piece
    obtain ⟨pieceActual, pieceNamed, pieceClocks⟩ := forward _ actual initialized named piece
    refine ⟨pieceActual, pieceNamed, ?_⟩
    rw [pieceClocks, clockEq]
  · intro supported
    choose reductions named pieceClocks using supported
    obtain ⟨actual, actualNamed, allClocks⟩ := reverse reductions named
    refine ⟨actual, actualNamed, ?_⟩
    funext atom
    obtain ⟨⟨piece, original⟩, rfl⟩ := (equation588TaggedAtomEquivIdentity sequence).surjective atom
    change actual.absoluteClockAtomTimes (equation588CandidateRawAtom piece original) = _
    rw [allClocks, pieceClocks piece]
    rfl

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5SupportEquivalence
