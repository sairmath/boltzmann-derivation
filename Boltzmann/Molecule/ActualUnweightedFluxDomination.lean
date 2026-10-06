module

public import Boltzmann.Molecule.ActualTerminalPhysicalFluxSource
public import Boltzmann.Molecule.ActualMixedUnweightedTrace

/-!
# Original physical flux dominates the same unweighted retained trace input

The joint original source observes its physical selected incoming-flux
product and complete regular state. Insert that measurable graph before
using weighted insertion into the SAME unweighted native word. Monotonicity
then enlarges the observable to the physical product times the original
regular-contact indicator. No zero-density sector is cancelled or assigned
an unweighted source equality. Current kept kernels and epsilon factors
retain their existing order, and only selected angles are terminal-named.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualUnweightedFluxDomination

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualProfileCutTree ActualNativeFreeSpine ActualGeneralFreeFullness
open ActualMixedSelectedSpine ActualMixedSelectedSource ActualMixedSelectedTerminalMap
open ActualMixedFluxObservation ActualMixedUnweightedTrace
open ActualTerminalNamedAngularSource ActualTerminalPhysicalFluxSource
open ActualNormalThreeAngularChart
open scoped ENNReal BigOperators

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}

/-- Pointwise monotonicity of the existing normalized unweighted word.
Every current-state kernel, fixed-child factor and selected restore remains
in place; neither measurability nor finite mass is required for monotonicity. -/
theorem normalizedUnweightedTracePairing_mono
    (selection : Selection tree) (d : ℕ) (epsilon : ℝ) :
    ∀ (full : data.IsFull) (choices : Choices selection) (theta : Angles selection d)
      (W V : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞),
      (∀ obs, W obs ≤ V obs) →
      normalizedUnweightedTracePairing selection choices full d epsilon theta W ≤
        normalizedUnweightedTracePairing selection choices full d epsilon theta V := by
  induction selection with
  | leaf data wf =>
      intro full choices theta W V bound
      exact mul_le_mul' le_rfl (lintegral_mono (fun state => bound (1, state)))
  | normalKeep deletion shape free next ih =>
      intro full choices theta W V bound
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices theta
        (fun obs => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) false).incidence epsilon) *
          ∫⁻ output, W (obs.1, output) ∂normalStepKernel deletion full shape d epsilon obs.2)
        (fun obs => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) false).incidence epsilon) *
          ∫⁻ output, V (obs.1, output) ∂normalStepKernel deletion full shape d epsilon obs.2)
        (fun obs => mul_le_mul' le_rfl (lintegral_mono (fun output => bound (obs.1, output))))
  | normalSelect deletion shape free next ih =>
      intro full choices theta W V bound
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices.2 theta.2
        (fun obs => W (flux deletion choices.1 obs.2 theta.1 * obs.1,
          restore deletion choices.1 epsilon obs.2 theta.1))
        (fun obs => V (flux deletion choices.1 obs.2 theta.1 * obs.1,
          restore deletion choices.1 epsilon obs.2 theta.1))
        (fun obs => bound (flux deletion choices.1 obs.2 theta.1 * obs.1,
          restore deletion choices.1 epsilon obs.2 theta.1))
  | sameSideTwo deletion shape sameSide free next ih =>
      intro full choices theta W V bound
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices theta
        (fun obs => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) false).incidence epsilon) *
          ∫⁻ output, W (obs.1, output)
            ∂sameSideStepKernel deletion full shape sameSide d epsilon obs.2)
        (fun obs => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) false).incidence epsilon) *
          ∫⁻ output, V (obs.1, output)
            ∂sameSideStepKernel deletion full shape sameSide d epsilon obs.2)
        (fun obs => mul_le_mul' le_rfl (lintegral_mono (fun output => bound (obs.1, output))))
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed free next ih =>
      intro full choices theta W V bound
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices theta
        (fun obs => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) false).incidence epsilon) *
          ∫⁻ output, W (obs.1, output) ∂mixedStepKernel deletion full shape upper lower
            upperSide lowerSide upperFixed lowerFixed d epsilon obs.2)
        (fun obs => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) false).incidence epsilon) *
          ∫⁻ output, V (obs.1, output) ∂mixedStepKernel deletion full shape upper lower
            upperSide lowerSide upperFixed lowerFixed d epsilon obs.2)
        (fun obs => mul_le_mul' le_rfl (lintegral_mono (fun output => bound (obs.1, output))))
  | collisionKeep path site kind shape free next ih =>
      intro full choices theta W V bound
      exact ih (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full)
        choices.2 theta
        (fun obs => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData _ path (Finset.univ.erase site) false).incidence epsilon) *
          ∫⁻ output, W (obs.1, output)
            ∂ActualNormalCRecoveredStep.stepKernel _ path site full kind shape choices.1
              d epsilon obs.2)
        (fun obs => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData _ path (Finset.univ.erase site) false).incidence epsilon) *
          ∫⁻ output, V (obs.1, output)
            ∂ActualNormalCRecoveredStep.stepKernel _ path site full kind shape choices.1
              d epsilon obs.2)
        (fun obs => mul_le_mul' le_rfl (lintegral_mono (fun output => bound (obs.1, output))))
  | collisionSelect path site kind shape free next ih =>
      intro full choices theta W V bound
      exact ih (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full)
        choices.2 theta.2
        (fun obs => W (ActualNormalCStepAngular.flux _ path site full kind shape choices.1
            obs.2 theta.1 * obs.1,
          ActualNormalCStepAngular.restore _ path site full kind shape choices.1
            epsilon obs.2 theta.1))
        (fun obs => V (ActualNormalCStepAngular.flux _ path site full kind shape choices.1
            obs.2 theta.1 * obs.1,
          ActualNormalCStepAngular.restore _ path site full kind shape choices.1
            epsilon obs.2 theta.1))
        (fun obs => bound (ActualNormalCStepAngular.flux _ path site full kind shape choices.1
            obs.2 theta.1 * obs.1,
          ActualNormalCStepAngular.restore _ path site full kind shape choices.1
            epsilon obs.2 theta.1))

private theorem measurable_originalProduct (atoms : Finset data.incidence.Atom)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (d : ℕ) (epsilon : ℝ) :
    Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      ∏ atom ∈ atoms, definition73IncomingFlux epsilon
        (state.2 atom, (presentations atom).incomingPhasePair state.1)) := by
  apply Finset.measurable_prod
  intro atom _
  have measurableFlux : Measurable (definition73IncomingFlux (d := d) epsilon) := by
    unfold definition73IncomingFlux HardSphere.collisionCoefficient definition73ContactNormal
    fun_prop
  exact measurableFlux.comp
    (((measurable_pi_apply atom).comp measurable_snd).prodMk
      ((presentations atom).measurable_incomingPhasePair.comp measurable_fst))

/-- The original normalized source is bounded by the SAME terminal-named
unweighted retained word of the physical selected product times the literal
original regular-contact indicator. Choices and the SAME incoming witness
precede all analytic inputs. No unweighted source equality is required. -/
theorem exists_original_le_terminal_unweighted_physicalFlux
    (selection : Selection tree) (full : data.IsFull)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    ∃ (choices : Choices selection) (orientations : Orientations selection),
      IncomingWitness selection choices orientations ∧
      ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
      Measurable Q →
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ state, Q state
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) ≤
          ∫⁻ named, normalizedUnweightedTracePairing selection choices full d epsilon
              ((terminalCoordinates selection d).symm named)
              (fun obs => (∏ atom ∈ selectedOriginalAtoms selection,
                  definition73IncomingFlux epsilon
                    (obs.2.2 atom, (presentations atom).incomingPhasePair obs.2.1)) *
                ({state : Definition73AllEdgeRealAssociatedVariables d data.incidence |
                  ∀ atom : data.incidence.Atom, state ∈
                    (presentations atom).definition73RegularContactStateSet epsilon}.indicator Q)
                  obs.2)
            ∂Measure.pi
              (fun _ : ↥(selectedTerminalComponents selection) => angularMeasure d) := by
  obtain ⟨choices, orientations, incoming, law⟩ :=
    exists_original_product_eq_terminal_trace selection full schedule presentations
  refine ⟨choices, orientations, incoming, ?_⟩
  intro d hd epsilon he Q hQ
  let Raw := Definition73AllEdgeRealAssociatedVariables d data.incidence
  let physicalProduct : Raw → ℝ≥0∞ := fun state =>
    ∏ atom ∈ selectedOriginalAtoms selection, definition73IncomingFlux epsilon
      (state.2 atom, (presentations atom).incomingPhasePair state.1)
  let regular : Set Raw := {state | ∀ atom : data.incidence.Atom,
    state ∈ (presentations atom).definition73RegularContactStateSet epsilon}
  have hProduct : Measurable physicalProduct :=
    measurable_originalProduct (selectedOriginalAtoms selection) presentations d epsilon
  have hRegular : MeasurableSet regular := by
    simp only [regular, Set.ofPred_forall]
    exact MeasurableSet.iInter fun atom =>
      (presentations atom).measurableSet_definition73RegularContactStateSet epsilon
  let good : Set (ℝ≥0∞ × Raw) :=
    {obs | obs.1 = physicalProduct obs.2 ∧ obs.2 ∈ regular}
  have hGood : MeasurableSet good :=
    (measurableSet_eq_fun measurable_fst (hProduct.comp measurable_snd)).inter
      (hRegular.preimage measurable_snd)
  let W : ℝ≥0∞ × Raw → ℝ≥0∞ := good.indicator (fun obs => Q obs.2)
  have hW : Measurable W := (hQ.comp measurable_snd).indicator hGood
  have sourceEqual :
      (∫⁻ state, Q state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ state, W (physicalProduct state, state)
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
    apply lintegral_congr_ae
    filter_upwards [schedule.ae_definition73ScheduledRegularJointMeasure_contact
      wf.linePathWellFormed presentations epsilon] with state regularState
    have member : (physicalProduct state, state) ∈ good := ⟨rfl, regularState⟩
    exact (Set.indicator_of_mem member (fun obs : ℝ≥0∞ × Raw => Q obs.2)).symm
  have domination (obs : ℝ≥0∞ × Raw) :
      obs.1 * W obs ≤ physicalProduct obs.2 * (regular.indicator Q) obs.2 := by
    by_cases member : obs ∈ good
    · have same : obs.1 = physicalProduct obs.2 := member.1
      have regularState : obs.2 ∈ regular := member.2
      apply le_of_eq
      rw [show W obs = Q obs.2 from Set.indicator_of_mem member _,
        same, Set.indicator_of_mem regularState]
    · rw [show W obs = 0 from Set.indicator_of_notMem member _, mul_zero]
      exact bot_le
  calc
    _ = ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ state, W (physicalProduct state, state)
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) :=
      congrArg (fun value : ℝ≥0∞ =>
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) * value)
        sourceEqual
    _ = ∫⁻ named, normalizedFluxTracePairing selection choices full d epsilon
        ((terminalCoordinates selection d).symm named) W
        ∂Measure.pi (fun _ : ↥(selectedTerminalComponents selection) => angularMeasure d) :=
      law d hd epsilon he W hW
    _ ≤ _ := by
      apply lintegral_mono
      intro named
      exact (normalizedFluxTracePairing_eq_unweighted_insert selection d epsilon full choices
        ((terminalCoordinates selection d).symm named) W hW).le.trans
          (normalizedUnweightedTracePairing_mono selection d epsilon full choices
            ((terminalCoordinates selection d).symm named)
            (fun obs => obs.1 * W obs)
            (fun obs => physicalProduct obs.2 * (regular.indicator Q) obs.2) domination)

end

end Boltzmann.Molecule.ActualUnweightedFluxDomination
