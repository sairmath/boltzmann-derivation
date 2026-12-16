module

public import Boltzmann.Molecule.Definition75StrictHeadTailTimeDomain
public import Boltzmann.Molecule.Definition75ConditionalKernelHeadRecursion

/-!
# Proposition 7.5: strict-time recursion for the actual conditional kernel

Locked source: arXiv:2408.07818v3, equations (7.5), (7.12), and the
smallest-atom step in Proposition 7.5, printed pages 64--67.

The existing all-real-time conditional recursion is restricted by the
literal original strict layered chronological domain. The exact inverse
conditional head/tail chart reads the original source time tuple, so this
restriction is precisely the strict original head window followed by the
actual target strict layered chronological domain at the head output time.

The outer measure is the original C/O head's local output kernel. The inner
measure is the actual inherited target conditional kernel with its exact
replacement-bottom boundary. The same inverse full conditional chart
reconstructs every source variable in the observable. No coordinate,
fixed bottom end, layer condition, chronological inequality, or external
lower bound is discarded, and the target may have no atoms.

Only literal measurable indicators and measure restrictions are used.
No strict/closed replacement, endpoint-null assertion, finite-observable
or finite-mass assumption, probability normalization, ordinary-volume
identification, global Delta formula, or physical-indicator recursion is
asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

noncomputable section

namespace Definition75SmallestAtomRemovalInput

variable {source : MoleculeData}
  (input : Definition75SmallestAtomRemovalInput source)

/-- The conditional chart's head and target time blocks are exactly the
original atom-time chart, independently of the phase representation. -/
private theorem conditionalHeadTailMeasurableEquiv_timePair {d : ℕ}
    (phaseTimes : Definition75IntegrationPhaseTimeConfiguration d source.incidence) :
    ((input.conditionalHeadTailMeasurableEquiv d phaseTimes).1.1,
        (input.conditionalHeadTailMeasurableEquiv d phaseTimes).2.2) =
      input.realAtomTimesHeadTailMeasurableEquiv phaseTimes.2 := by
  apply Prod.ext
  · exact (input.phaseTimesHeadTailMeasurableEquiv_headTime d phaseTimes).trans
      (input.realAtomTimesHeadTailMeasurableEquiv_fst phaseTimes.2).symm
  · funext atom
    exact (input.phaseTimesHeadTailMeasurableEquiv_targetTime d phaseTimes atom).trans
      (input.realAtomTimesHeadTailMeasurableEquiv_snd phaseTimes.2 atom).symm

/-- Reconstructing the actual conditional tuple preserves the strict time
domain exactly: the target starts strictly after the actual head time. -/
theorem conditionalHeadTailMeasurableEquiv_symm_mem_layeredChronological
    {d : ℕ} (tau : PositiveLayerWidth) (tMin : ℝ)
    (head : ℝ × (PhasePoint d × PhasePoint d))
    (tail : Definition75IntegrationPhaseTimeConfiguration d input.deletionTarget.incidence) :
    ((input.conditionalHeadTailMeasurableEquiv d).symm (head, tail)).2 ∈
        definition75LayeredChronologicalTimeDomain source.layers tau input.schedule tMin ↔
      head.1 ∈ definition75StrictInductionTimeWindow source.layers tau
          input.currentAtom tMin ∧
        tail.2 ∈ definition75LayeredChronologicalTimeDomain input.deletionTarget.layers
          tau input.inheritedTargetSchedule head.1 := by
  have h := input.mem_layeredChronologicalTimeDomain_iff_headTail tau tMin
    ((input.conditionalHeadTailMeasurableEquiv d).symm (head, tail)).2
  rw [← input.conditionalHeadTailMeasurableEquiv_timePair
      ((input.conditionalHeadTailMeasurableEquiv d).symm (head, tail)),
    MeasurableEquiv.apply_symm_apply] at h
  exact h

/-- The actual source conditional integral on its strict layered
chronological domain recurses through the original head kernel restricted
to the strict head window and the actual target conditional kernel on the
strict target domain with lower endpoint equal to the head output time.
Every source variable in the observable is reconstructed by the same full
conditional chart; no null-set or normalization premise is used. -/
theorem lintegral_conditionalIntegrationKernel_strict_headRecursion
    {d : ℕ} (tau : PositiveLayerWidth) (tMin epsilon : ℝ)
    (presentations : input.deletionTarget.incidence.Definition73AtomBranchPresentationFamily)
    (bottom : Definition73BottomEndPhaseConfiguration d source.incidence)
    (F : Definition75IntegrationPhaseTimeConfiguration d source.incidence → ℝ≥0∞)
    (hF : Measurable F) :
    ∫⁻ phaseTimes in
        {state : Definition75IntegrationPhaseTimeConfiguration d source.incidence |
          state.2 ∈ definition75LayeredChronologicalTimeDomain
            source.layers tau input.schedule tMin},
      F phaseTimes
      ∂input.schedule.definition75ConditionalIntegrationKernel
        (input.assembledPresentationFamily input.headPresentation presentations)
        epsilon bottom =
      ∫⁻ output in
          {output : Definition73LocalPhaseTimeOutput d |
            output.2 ∈ definition75StrictInductionTimeWindow source.layers tau
              input.currentAtom tMin},
        ∫⁻ targetPhaseTimes in
            {state : Definition75IntegrationPhaseTimeConfiguration d
                input.deletionTarget.incidence |
              state.2 ∈ definition75LayeredChronologicalTimeDomain
                input.deletionTarget.layers tau input.inheritedTargetSchedule output.2},
          F ((input.conditionalHeadTailMeasurableEquiv d).symm
            ((output.2, output.1), targetPhaseTimes))
        ∂input.inheritedTargetSchedule.definition75ConditionalIntegrationKernel
          presentations epsilon (input.headTargetBottomBoundary bottom output.1)
        ∂input.headPresentation.definition73RawAtomPhaseTimeKernel epsilon
          (definition73BottomSeed bottom) := by
  have hsource : MeasurableSet
      {state : Definition75IntegrationPhaseTimeConfiguration d source.incidence |
        state.2 ∈ definition75LayeredChronologicalTimeDomain
          source.layers tau input.schedule tMin} :=
    (measurableSet_definition75LayeredChronologicalTimeDomain
      source.layers tau input.schedule tMin).preimage measurable_snd
  have hhead : MeasurableSet
      {output : Definition73LocalPhaseTimeOutput d |
        output.2 ∈ definition75StrictInductionTimeWindow source.layers tau
          input.currentAtom tMin} :=
    (measurableSet_definition75StrictInductionTimeWindow
      source.layers tau input.currentAtom tMin).preimage measurable_snd
  rw [← lintegral_indicator hsource]
  rw [input.lintegral_conditionalIntegrationKernel_headRecursion epsilon
    presentations bottom _ (hF.indicator hsource)]
  rw [← lintegral_indicator hhead]
  apply lintegral_congr
  intro output
  by_cases hwindow : output.2 ∈ definition75StrictInductionTimeWindow
      source.layers tau input.currentAtom tMin
  · rw [Set.indicator_of_mem (show output ∈
        {output : Definition73LocalPhaseTimeOutput d |
          output.2 ∈ definition75StrictInductionTimeWindow source.layers tau
            input.currentAtom tMin} from hwindow)]
    have htarget : MeasurableSet
        {state : Definition75IntegrationPhaseTimeConfiguration d
            input.deletionTarget.incidence |
          state.2 ∈ definition75LayeredChronologicalTimeDomain
            input.deletionTarget.layers tau input.inheritedTargetSchedule output.2} :=
      (measurableSet_definition75LayeredChronologicalTimeDomain
        input.deletionTarget.layers tau input.inheritedTargetSchedule output.2).preimage
          measurable_snd
    rw [← lintegral_indicator
      (μ := input.inheritedTargetSchedule.definition75ConditionalIntegrationKernel
        presentations epsilon (input.headTargetBottomBoundary bottom output.1))
      htarget (fun targetPhaseTimes ↦
        F ((input.conditionalHeadTailMeasurableEquiv d).symm
          ((output.2, output.1), targetPhaseTimes)))]
    apply lintegral_congr
    intro targetPhaseTimes
    by_cases htail : targetPhaseTimes.2 ∈
        definition75LayeredChronologicalTimeDomain input.deletionTarget.layers
          tau input.inheritedTargetSchedule output.2
    · have hsourceMem : (input.conditionalHeadTailMeasurableEquiv d).symm
          ((output.2, output.1), targetPhaseTimes) ∈
          {state : Definition75IntegrationPhaseTimeConfiguration d source.incidence |
            state.2 ∈ definition75LayeredChronologicalTimeDomain
              source.layers tau input.schedule tMin} :=
        (input.conditionalHeadTailMeasurableEquiv_symm_mem_layeredChronological
          tau tMin (output.2, output.1) targetPhaseTimes).mpr ⟨hwindow, htail⟩
      have htargetMem : targetPhaseTimes ∈
          {state : Definition75IntegrationPhaseTimeConfiguration d
              input.deletionTarget.incidence |
            state.2 ∈ definition75LayeredChronologicalTimeDomain
              input.deletionTarget.layers tau input.inheritedTargetSchedule output.2} := htail
      simp only [Set.indicator_of_mem hsourceMem, Set.indicator_of_mem htargetMem]
    · have hsourceNotMem : (input.conditionalHeadTailMeasurableEquiv d).symm
          ((output.2, output.1), targetPhaseTimes) ∉
          {state : Definition75IntegrationPhaseTimeConfiguration d source.incidence |
            state.2 ∈ definition75LayeredChronologicalTimeDomain
              source.layers tau input.schedule tMin} := by
        intro hmem
        exact htail ((input.conditionalHeadTailMeasurableEquiv_symm_mem_layeredChronological
          tau tMin (output.2, output.1) targetPhaseTimes).mp hmem).2
      have htargetNotMem : targetPhaseTimes ∉
          {state : Definition75IntegrationPhaseTimeConfiguration d
              input.deletionTarget.incidence |
            state.2 ∈ definition75LayeredChronologicalTimeDomain
              input.deletionTarget.layers tau input.inheritedTargetSchedule output.2} := htail
      simp only [Set.indicator_of_notMem hsourceNotMem,
        Set.indicator_of_notMem htargetNotMem]
  · rw [Set.indicator_of_notMem (show output ∉
        {output : Definition73LocalPhaseTimeOutput d |
          output.2 ∈ definition75StrictInductionTimeWindow source.layers tau
            input.currentAtom tMin} from hwindow)]
    have hzero : (fun targetPhaseTimes :
        Definition75IntegrationPhaseTimeConfiguration d input.deletionTarget.incidence ↦
      {state : Definition75IntegrationPhaseTimeConfiguration d source.incidence |
        state.2 ∈ definition75LayeredChronologicalTimeDomain
          source.layers tau input.schedule tMin}.indicator F
        ((input.conditionalHeadTailMeasurableEquiv d).symm
          ((output.2, output.1), targetPhaseTimes))) = 0 := by
      funext targetPhaseTimes
      apply Set.indicator_of_notMem
      intro hmem
      exact hwindow ((input.conditionalHeadTailMeasurableEquiv_symm_mem_layeredChronological
        tau tMin (output.2, output.1) targetPhaseTimes).mp hmem).1
    rw [hzero]
    exact lintegral_zero

end Definition75SmallestAtomRemovalInput

end

end Boltzmann.Molecule
