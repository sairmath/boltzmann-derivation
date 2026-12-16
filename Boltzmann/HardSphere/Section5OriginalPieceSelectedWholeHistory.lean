module

public import Boltzmann.HardSphere.Section5OriginalPieceGateCompatibility
public import Boltzmann.HardSphere.Section5GeometricHistoryFromGateCompatibility

/-!
# The selected whole geometric history on actual original piece supports

The original full-piece support construction supplies actual whole gate
compatibility. Existing finite local governing uniqueness identifies its
C-reader with the selected geometric trajectory on the ORIGINAL closed
horizon. The genuine count chart returns every original mixed particle,
and the already constructed T1/pieces/T2 endpoint becomes the selected
whole endpoint. No whole geometric support, target history agreement or
local witness is assumed. Transport of the complete original mixed
reduction onto this selected path remains a separate support consumer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5OriginalPieceSelectedWholeHistory
open Classical Boltzmann.Molecule MeasureTheory
open Section15StructuralEngine.Section5GeometricSourceStages Section15StructuralEngine.Section5GeometricSourceNullImages
open Definition322323GeometricDynamicsIntegral
open scoped NNReal
noncomputable section

/-- Actual original full-piece supports give the SAME selected whole
geometric closed history and literal composition endpoint, with all
original particles and both endpoints retained. -/
theorem ae_geometricPieceSupport_selected_whole_history
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (full : ∀ piece, (sequence.pieces piece).1.data.IsFull)
    (globalDeleted : AllODeletedCMolecule (equation588CandidateMoleculeData sequence))
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount ∂volume,
      let inputs := fun piece particle => stage (Section15StructuralSequence.ofRegular sequence) deleted labels pieceLabels hd positive tau
        (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
        (labels (equation588PieceLineToCandidateRaw sequence piece ((pieceLabels piece).symm particle)))
      (∀ piece : PositiveCumulantLayerIndex ell.1,
        inputs piece ∈ geometricReductionSupport (deleted piece) (pieceLabels piece) hd positive tau) →
      ∃ (gamma : RawTrajectory d (equation588CandidateMoleculeData sequence).incidence.lineCount)
        (whole : AssociatedTopologicalReduction (equation588CandidateMoleculeData sequence) epsilon gamma tau.1),
        gamma 0 = initial ∧ whole.lineParticleEquiv = labels ∧
        (∀ query ≤ associatedTransportTime (equation588CandidateMoleculeData sequence) tau.1,
          geometricAllOTrajectory globalDeleted labels hd positive tau initial query = gamma query) ∧
        composition (Section15StructuralSequence.ofRegular sequence) deleted labels pieceLabels hd positive tau initial =
          geometricAllOTrajectory globalDeleted labels hd positive tau initial
            (associatedTransportTime (equation588CandidateMoleculeData sequence) tau.1) := by
  let targetLabels := globalDeleted.deletion.transportNormalizedLineLabeling labels
  have lowest : 1 ≤ globalDeleted.target.layers.bounds.ellLo := by
    rw [← globalDeleted.deletion.bounds_eq]
    exact Nat.le_refl 1
  have preserving : MeasurePreserving (globalDeleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d)
      volume volume := volume_measurePreserving_piCongrLeft
        (fun _ : Fin globalDeleted.target.incidence.lineCount => PhasePoint d)
        (finCongr globalDeleted.deletion.lineCount_eq)
  have identification := ae_actualReduction_geometric_history_of_gate_compatibility
    globalDeleted.wellFormed globalDeleted.isCMolecule targetLabels hd positive tau lowest
  filter_upwards [Section5OriginalPieceGateCompatibility.ae_geometricPieceSupport_gate_compatibility
    sequence full globalDeleted deleted labels pieceLabels hd positive tau,
    preserving.quasiMeasurePreserving.ae identification] with initial assembled identify
  dsimp only
  intro supported
  obtain ⟨gamma, whole, targetGamma, actual, initialized, named, endpoint, targetInitial,
    _admissible, actualNamed, _domain, same, compatible⟩ := assembled supported
  have horizons : associatedTransportTime (equation588CandidateMoleculeData sequence) tau.1 =
      associatedTransportTime globalDeleted.target tau.1 :=
    associatedTransportTime_eq_of_bounds globalDeleted.deletion.bounds_eq tau.1
  have targetHistory := identify targetGamma actual targetInitial actualNamed (by
    intro query before pair precollisional history historyEq
    exact (compatible query (before.le.trans horizons.ge) pair precollisional).2 history historyEq)
  have history : ∀ query ≤ associatedTransportTime (equation588CandidateMoleculeData sequence) tau.1,
      geometricAllOTrajectory globalDeleted labels hd positive tau initial query = gamma query := by
    intro query bounded
    funext particle
    change (alexanderModifiedDynamicsRegularRealization hd positive
      (definition317GeometricGoverning tau.1 targetLabels)).trajectory
      (globalDeleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d initial)
      query (finCongr globalDeleted.deletion.lineCount_eq particle) = gamma query particle
    exact (congrFun ((trajectoryPrefixEquivalent_iff.mp targetHistory) query (bounded.trans horizons.le))
      (finCongr globalDeleted.deletion.lineCount_eq particle)).trans (same query bounded particle)
  exact ⟨gamma, whole, initialized, named, history, endpoint.trans (history _ le_rfl).symm⟩

end
end Boltzmann.HardSphere.Section5OriginalPieceSelectedWholeHistory
