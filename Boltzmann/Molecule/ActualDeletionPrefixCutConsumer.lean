module

public import Boltzmann.Molecule.ActualODeletionPrefixClockBlock
public import Boltzmann.Molecule.ActualPartialDeletionSplitConsumer

/-!
# Original literal Q_M indicator through actual deletion, splitting and cutting

The event is on the ORIGINAL full molecule's STAR phases and ALL signed
clocks; it may depend on any removed clock. The original strict-time
zero extension and literal (7.8) input are pulled to the complete all-edge
source BEFORE the finite certified deletion prefix restores them. Nothing
is asserted to descend after forgetting deleted coordinates.

The resulting target observable is split by the existing measurable
classifier, then evaluated by each subcase's actual mixed-C/O CutTree
positive joint measure. Its complete original fixed/clock information is
read through the actual joint chart, not an independent fixed volume.
The original epsilon factor is retained, using the existing one-deletion
factor identity and the original fullness already needed for literal Q_M.

This is an actual regular-source Q_M 1_P operation consumer. The restored
test is NOT the target's literal Q_M, and the terminal positive measure is
NOT silently identified with a canonical native-kernel composition.
General legal words, physical acceptance, (9.77) and full P8.18 remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualDeletionPrefixCutConsumer

open Classical MeasureTheory Set
open ActualProfileCutTree ActualTerminalDistributionRealization
open ActualODeletionPrefixClockBlock NonfullFixedCoordinateTransfer
open scoped ENNReal

noncomputable section

private theorem epsilonFactor_eq {source target : MoleculeData}
    (trace : ODeletionPrefix source target) (d : ℕ)
    (hfull : source.IsFull) (epsilon : ℝ) :
    definition73AssociatedEpsilonFactor d source.incidence epsilon =
      definition73AssociatedEpsilonFactor d target.incidence epsilon := by
  induction trace with
  | done _ _ => rfl
  | step first _ ih =>
      exact (first.definition73AssociatedEpsilonFactor_eq_of_full d hfull epsilon).trans
        (ih (first.target_isFull hfull))

/-- Actual original literal Q_M 1_P, with P allowed to depend on EVERY
deleted signed clock, equals the finite sum of branch-dependent terminal
joint integrals of its proved full clock restoration. There is no event-
descent, source-equality, target-Q_M or native-kernel identification premise. -/
theorem literal_indicator_eq_sum_restored_terminal
    {source target : MoleculeData} {d : ℕ}
    (trace : ODeletionPrefix source target) (hfull : source.IsFull)
    (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) {epsilon : ℝ}
    (initialLinks : AdmissibleInitialLinkFactor (d := d)
      trace.source_wellFormed labels epsilon)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) (hepsilon : 0 < epsilon)
    (vectorProfiles : target.incidence.Atom → Bool → PhasePoint d → ℝ)
    (radialProfiles : target.incidence.Atom → ℝ → ℝ)
    (vectorNonnegative : ∀ atom branch point, 0 ≤ vectorProfiles atom branch point)
    (radialNonnegative : ∀ atom radius, 0 ≤ radialProfiles atom radius)
    (vectorCompact : ∀ atom branch, HasCompactSupport (vectorProfiles atom branch))
    (radialCompact : ∀ atom, HasCompactSupport (radialProfiles atom))
    (vectorMass : ∀ atom branch, ∫ point : PhasePoint d, vectorProfiles atom branch point = 1)
    (radialMass : ∀ atom, ∫ radius : ℝ, radialProfiles atom radius = 1)
    (event : Set (Definition73RealAssociatedVariables d source.incidence))
    (hevent : MeasurableSet event)
    (splitting : RawIncidence.Splitting
      (Definition73RealAssociatedVariables d target.incidence))
    (measurableClassifier : Measurable splitting.subCase)
    (trees : Fin splitting.numCases → CutTree target trace.target_wellFormed) :
    let originalQ := event.indicator (fun input => ENNReal.ofReal
      (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input hfull lowest labels tau fA initialLinks) input))
    let allEdgeQ := fun state : Definition73AllEdgeRealAssociatedVariables d source.incidence =>
      originalQ ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm state)
    let targetQ := restoredObservable trace sourceSchedule sourcePresentations epsilon allEdgeQ
    sourceSchedule.definition73FullRegularAssociatedLIntegral hfull
        trace.source_wellFormed.linePathWellFormed sourcePresentations epsilon originalQ =
      ∑ j : Fin splitting.numCases, ∫⁻ joint,
        {input | splitting.Part j input.1}.indicator
          (fun input => targetQ
            ((nonfullFixedCoordinateMeasurableEquiv (d := d) (M := target.incidence)).symm input))
          joint
          ∂terminalDistributionMeasure (trees j) targetSchedule targetPresentations hd hepsilon
            vectorProfiles radialProfiles vectorNonnegative radialNonnegative
            vectorCompact radialCompact vectorMass radialMass := by
  intro originalQ allEdgeQ targetQ
  let sourceChart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
    (d := d) hfull
  let targetChart := nonfullFixedCoordinateMeasurableEquiv (d := d) (M := target.incidence)
  let Joint := Definition73RealAssociatedVariables d target.incidence ×
    Definition73FixedPhaseConfiguration d target.incidence
  let R : Joint → ℝ≥0∞ := fun joint => targetQ (targetChart.symm joint)
  let cells : Fin splitting.numCases → Set Joint :=
    fun j => {joint | splitting.Part j joint.1}
  have originalMeasurable : Measurable originalQ :=
    (ENNReal.measurable_ofReal.comp
      (measurable_definition73RealTimeZeroExtension
        (measurable_definition73FullLiteralEquation78Input
          hfull lowest labels tau fA initialLinks))).indicator hevent
  have allEdgeMeasurable : Measurable allEdgeQ :=
    originalMeasurable.comp sourceChart.symm.measurable
  have targetMeasurable : Measurable targetQ :=
    measurable_restoredObservable trace sourceSchedule sourcePresentations epsilon
      allEdgeMeasurable
  have measurableR : Measurable R := targetMeasurable.comp targetChart.symm.measurable
  have measurableCells (j : Fin splitting.numCases) : MeasurableSet (cells j) :=
    (OriginalSplittingIntegralSemantics.measurableSet_part
      splitting measurableClassifier j).preimage measurable_fst
  have disjointCells : ((Finset.univ : Finset (Fin splitting.numCases)) :
      Set (Fin splitting.numCases)).PairwiseDisjoint cells := by
    intro i _ j _ different
    exact Set.disjoint_left.mpr fun joint hi hj =>
      different (splitting.part_unique joint.1 hi hj)
  have cover : Function.support R ⊆
      ⋃ j ∈ (Finset.univ : Finset (Fin splitting.numCases)), cells j := by
    intro joint _
    exact Set.mem_iUnion.mpr ⟨splitting.subCase joint.1,
      Set.mem_iUnion.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have partition : R = fun joint => ∑ j ∈ (Finset.univ : Finset (Fin splitting.numCases)),
      (cells j).indicator R joint :=
    (Set.indicator_eq_self.mpr cover).symm.trans
      (Finset.indicator_biUnion Finset.univ cells (f := R) disjointCells)
  have sourcePairing :
      (∫⁻ input, originalQ input
        ∂sourceSchedule.definition73FullRegularAssociatedMeasure hfull
          trace.source_wellFormed.linePathWellFormed sourcePresentations epsilon) =
      ∫⁻ state, allEdgeQ state
        ∂sourceSchedule.definition73ScheduledRegularJointMeasure sourcePresentations epsilon := by
    rw [← sourceSchedule.definition73FullRegularAssociatedMeasure_map_allEdge hfull
      trace.source_wellFormed.linePathWellFormed sourcePresentations epsilon,
      lintegral_map allEdgeMeasurable sourceChart.measurable]
    apply lintegral_congr
    intro input
    exact congrArg originalQ (sourceChart.symm_apply_apply input).symm
  have targetPairing :
      (∫⁻ state, targetQ state
        ∂targetSchedule.definition73ScheduledRegularJointMeasure targetPresentations epsilon) =
      ∫⁻ joint, R joint
        ∂nonfullFixedRegularJointMeasure targetSchedule targetPresentations epsilon := by
    rw [nonfullFixedRegularJointMeasure, lintegral_map measurableR targetChart.measurable]
    apply lintegral_congr
    intro state
    exact congrArg targetQ (targetChart.symm_apply_apply state).symm
  have splitPairing :
      (∫⁻ joint, R joint
        ∂nonfullFixedRegularJointMeasure targetSchedule targetPresentations epsilon) =
      ∑ j : Fin splitting.numCases, ∫⁻ joint, (cells j).indicator R joint
        ∂nonfullFixedRegularJointMeasure targetSchedule targetPresentations epsilon := by
    calc
      _ = ∫⁻ joint, ∑ j ∈ (Finset.univ : Finset (Fin splitting.numCases)),
          (cells j).indicator R joint
          ∂nonfullFixedRegularJointMeasure targetSchedule targetPresentations epsilon :=
        congrArg (fun F : Joint → ℝ≥0∞ => ∫⁻ joint, F joint
          ∂nonfullFixedRegularJointMeasure targetSchedule targetPresentations epsilon) partition
      _ = _ := lintegral_finsetSum Finset.univ fun j _ =>
        measurableR.indicator (measurableCells j)
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.incidence epsilon) *
      (∫⁻ input, originalQ input
        ∂sourceSchedule.definition73FullRegularAssociatedMeasure hfull
          trace.source_wellFormed.linePathWellFormed sourcePresentations epsilon) =
    ∑ j : Fin splitting.numCases, ∫⁻ joint, (cells j).indicator R joint
      ∂terminalDistributionMeasure (trees j) targetSchedule targetPresentations hd hepsilon
        vectorProfiles radialProfiles vectorNonnegative radialNonnegative
        vectorCompact radialCompact vectorMass radialMass
  rw [sourcePairing,
    lintegral_actualRegular_eq_restoredObservable trace sourceSchedule targetSchedule
      sourcePresentations targetPresentations epsilon allEdgeMeasurable,
    targetPairing, splitPairing, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [terminalDistributionMeasure_eq_original, lintegral_smul_measure,
    epsilonFactor_eq trace d hfull epsilon]
  simp only [smul_eq_mul]

end

end Boltzmann.Molecule.ActualDeletionPrefixCutConsumer
