module

public import Boltzmann.HardSphere.Section5ActualSourcePieceComposition
public import Boltzmann.HardSphere.Section5AllOReplayFinalRootIntegral

/-!
# Source-piece flow on the original reduction support

The original mixed replay's labeled reduction support is retained in full.
Its null measurability and the supported endpoint's AE measurability follow
from actual reductions. The original T1/source-piece AllO/T2 composition
therefore has the same weighted pushforward and nonnegative observations.
Weights and observations may have infinite integral.

This does not identify that support with a product of piece supports, or
identify literal raw fibers after changing a map on a source null set.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5SourcePieceComposition

open Classical Boltzmann.Molecule MeasureTheory
open scoped NNReal ENNReal

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- The original source-piece AllO composition transports every nonnegative
input weight on the original mixed reduction support to the same final
measure as the actual whole replay. Both endpoint maps are AE measurable
on that weighted support, and every nonnegative final observation agrees.
No finiteness, support factorization or fixed-root AE premise is supplied. -/
theorem sourcePieceAllO_supported_weighted_transport
    (sequence : Section15StructuralSequence parameters ell H)
    (globalDeleted : AllODeletedCMolecule (equation588CandidateMoleculeData sequence))
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (deleted piece).target.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (timeSet : Set (Definition73RealAtomTimes (equation588CandidateMoleculeData sequence).incidence))
    (inDomain : timeSet ⊆ definition73RealAssociatedTimeDomain
      (equation588CandidateMoleculeData sequence).layers tau)
    (timeMeasurable : MeasurableSet timeSet) :
    let source := equation588CandidateMoleculeData sequence
    let deletion := globalDeleted.deletion
    let replay := fun (initial : Configuration d source.incidence.lineCount) time particle =>
      (alexanderModifiedDynamicsRegularRealization hd positive
        (section5CausalReplayGoverning (deletion.transportNormalizedLineLabeling labels))).trajectory
        (deletion.definition73PhysicalConfigurationMeasurableEquiv d initial)
        time (finCongr deletion.lineCount_eq particle)
    let support := {initial | ∃ reduction : AssociatedTopologicalReduction source epsilon
      (replay initial) tau.1,
      reduction.lineParticleEquiv = labels ∧ reduction.absoluteClockAtomTimes ∈ timeSet}
    let composite := equation594SourcePieceAllOComposition sequence deleted labels pieceLabels hd positive tau
    let endpoint := fun initial => replay initial (associatedTransportTime source tau.1)
    NullMeasurableSet support volume ∧
      ∀ weight : Configuration d source.incidence.lineCount → ℝ≥0∞,
        let weighted := (volume.restrict support).withDensity weight
        AEMeasurable composite weighted ∧ AEMeasurable endpoint weighted ∧
          Measure.map composite weighted = Measure.map endpoint weighted ∧
          ∀ observe : Configuration d source.incidence.lineCount → ℝ≥0∞,
            (∫⁻ initial, observe (composite initial) ∂weighted) =
              ∫⁻ initial, observe (endpoint initial) ∂weighted := by
  let source := equation588CandidateMoleculeData sequence
  let deletion := globalDeleted.deletion
  let wf := equation588CandidateMoleculeData_wellFormed sequence
  let presentations := wf.definition73AtomBranchPresentationFamily
  let schedule := wf.parentAcyclic.definition73AtomLinearization
  have lowest : 1 ≤ source.layers.bounds.ellLo := le_rfl
  let replay := fun (initial : Configuration d source.incidence.lineCount) time particle =>
    (alexanderModifiedDynamicsRegularRealization hd positive
      (section5CausalReplayGoverning (deletion.transportNormalizedLineLabeling labels))).trajectory
      (deletion.definition73PhysicalConfigurationMeasurableEquiv d initial)
      time (finCongr deletion.lineCount_eq particle)
  let support := {initial | ∃ reduction : AssociatedTopologicalReduction source epsilon
    (replay initial) tau.1,
    reduction.lineParticleEquiv = labels ∧ reduction.absoluteClockAtomTimes ∈ timeSet}
  let composite := equation594SourcePieceAllOComposition sequence deleted labels pieceLabels hd positive tau
  let endpoint := fun initial => replay initial (associatedTransportTime source tau.1)
  change NullMeasurableSet support volume ∧ ∀ weight, _
  have initialized (initial) : replay initial 0 = initial := by
    funext particle
    dsimp only [replay]
    rw [ModifiedDynamicsRegularRealization.trajectory_zero]
    exact deletion.definition73PhysicalConfigurationMeasurableEquiv_apply initial particle
  have supportEq : definition73PhysicalLabeledReductionTimeSet source epsilon tau labels timeSet
      =ᵐ[volume] support := by
    filter_upwards [deletion.section5_ae_initial_labeledReduction_iff_allOReplay
      hd lowest labels presentations tau positive schedule] with initial same
    exact propext (same timeSet)
  have supportMeasurable : NullMeasurableSet support volume :=
    (wf.nullMeasurableSet_definition73PhysicalLabeledReductionTimeSet
      hd lowest labels presentations tau positive timeSet inDomain schedule timeMeasurable).congr supportEq
  have agrees : composite =ᵐ[volume.restrict support] endpoint := by
    filter_upwards [ae_restrict_of_ae
      (ae_actualReduction_equation594_sourcePieceAllOComposition
        sequence globalDeleted deleted labels pieceLabels hd positive tau),
      ae_restrict_mem₀ supportMeasurable] with initial selected inside
    obtain ⟨reduction, named, _⟩ := inside
    exact selected (replay initial) reduction (initialized initial) named
  obtain ⟨reader, readerMeasurable, reads⟩ :=
    schedule.exists_measurable_ae_actualReduction_final_reader
      wf.linePathWellFormed presentations labels
      (lt_of_lt_of_le (by decide : 0 < 2) hd) positive tau
  have readerAgrees : reader =ᵐ[volume.restrict support] endpoint := by
    filter_upwards [ae_restrict_of_ae reads, ae_restrict_mem₀ supportMeasurable]
      with initial readsHere inside
    obtain ⟨reduction, named, _⟩ := inside
    exact readsHere (replay initial) reduction (initialized initial) named
  refine ⟨supportMeasurable, ?_⟩
  intro weight
  let weighted := (volume.restrict support).withDensity weight
  have weightedAgrees : composite =ᵐ[weighted] endpoint :=
    (withDensity_absolutelyContinuous _ weight).ae_eq agrees
  have endpointMeasurable : AEMeasurable endpoint weighted :=
    readerMeasurable.aemeasurable.congr
      ((withDensity_absolutelyContinuous _ weight).ae_eq readerAgrees)
  refine ⟨endpointMeasurable.congr weightedAgrees.symm, endpointMeasurable,
    Measure.map_congr weightedAgrees, ?_⟩
  intro observe
  exact lintegral_congr_ae (weightedAgrees.fun_comp observe)

end

end Boltzmann.HardSphere.Section15StructuralEngine.Section5SourcePieceComposition
