module

public import Boltzmann.Molecule.ActualMixedParameterObservation
public import Boltzmann.Molecule.ActualUnweightedFluxDomination

/-!
# Retain the actual mixed parameter graph before removing selected densities

The genuine original joint law observes the SAME selected time, partner
velocity and C normal vector with the full state and physical flux product.
Insert their measurable graph on that original law, then apply weighted
insertion and monotonicity. The enlarged unweighted word keeps the graph;
no source-AE assertion is transferred to an enlarged measure or fixed fiber.

This is the actual graph input for the existing Y application in (9.72)--
(9.74). Terminal factory-slot identification and that application remain
separate. Only the existing co-singleton mixed Selection is covered.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMixedParameterGraphMajorant

open Classical MeasureTheory
open ActualProfileCutTree ActualMixedSelectedSpine ActualMixedSelectedSource
open ActualMixedSelectedTerminalMap ActualMixedSelectedFluxWeight
open ActualMixedFluxObservation ActualMixedUnweightedTrace
open ActualMixedParameterReader ActualMixedParameterObservation
open ActualUnweightedFluxDomination
open scoped ENNReal BigOperators

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}

/-- Original regular contact and the literal selected parameter equality.
No T or Y membership, flux positivity or terminal-slot match is assumed. -/
def readbackGraph (selection : Selection tree) (choices : Choices selection)
    (orientations : Orientations selection) (full : data.IsFull) (d : ℕ)
    (epsilon : ℝ) (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    Set (Parameters selection d × Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
  {point | (∀ atom : data.incidence.Atom, point.2 ∈
      (presentations atom).definition73RegularContactStateSet epsilon) ∧
    point.1 = parameterReader selection choices orientations full d epsilon point.2}

theorem measurableSet_readbackGraph (selection : Selection tree) (choices : Choices selection)
    (orientations : Orientations selection) (full : data.IsFull) (d : ℕ)
    (epsilon : ℝ) (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    MeasurableSet (readbackGraph selection choices orientations full d epsilon presentations) := by
  have regular : MeasurableSet
      {state : Definition73AllEdgeRealAssociatedVariables d data.incidence |
        ∀ atom : data.incidence.Atom, state ∈
          (presentations atom).definition73RegularContactStateSet epsilon} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun atom =>
      (presentations atom).measurableSet_definition73RegularContactStateSet epsilon
  exact (regular.preimage measurable_snd).inter
    (measurableSet_eq_fun measurable_fst
      ((measurable_parameterReader selection d choices orientations full epsilon).comp
        measurable_snd))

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

/-- Actual original-source domination with the PROVED mixed parameter
graph retained inside the SAME unweighted native word. Choices and incoming
witnesses precede every analytic input. No graph-support premise is added. -/
theorem exists_original_le_unweighted_physicalFlux_graph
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
          ∫⁻ theta, normalizedUnweightedTracePairing selection choices full d epsilon theta
            (fun obs => (∏ atom ∈ selectedOriginalAtoms selection,
                definition73IncomingFlux epsilon
                  (obs.2.2 atom, (presentations atom).incomingPhasePair obs.2.1)) *
              if (parameterProjection selection d theta, obs.2) ∈
                readbackGraph selection choices orientations full d epsilon presentations
              then Q obs.2 else 0)
            ∂selectedAngleMeasure selection d := by
  obtain ⟨choices, orientations, incoming, law⟩ :=
    exists_lintegral_original_eq_parameter_observation selection full schedule presentations
  refine ⟨choices, orientations, incoming, ?_⟩
  intro d hd epsilon he Q hQ
  let Raw := Definition73AllEdgeRealAssociatedVariables d data.incidence
  let Obs := ℝ≥0∞ × Raw
  let physicalProduct : Raw → ℝ≥0∞ := fun state =>
    ∏ atom ∈ selectedOriginalAtoms selection, definition73IncomingFlux epsilon
      (state.2 atom, (presentations atom).incomingPhasePair state.1)
  let graph := readbackGraph selection choices orientations full d epsilon presentations
  let good : Set (Parameters selection d × Obs) :=
    {point | (point.1, point.2.2) ∈ graph ∧ point.2.1 = physicalProduct point.2.2}
  have hProduct : Measurable physicalProduct :=
    measurable_originalProduct (selectedOriginalAtoms selection) presentations d epsilon
  have hGraph : MeasurableSet graph :=
    measurableSet_readbackGraph selection choices orientations full d epsilon presentations
  have hGood : MeasurableSet good :=
    (hGraph.preimage (measurable_fst.prodMk measurable_snd.snd)).inter
      (measurableSet_eq_fun measurable_snd.fst (hProduct.comp measurable_snd.snd))
  let W : Parameters selection d × Obs → ℝ≥0∞ :=
    good.indicator (fun point => Q point.2.2)
  have hW : Measurable W := (hQ.comp measurable_snd.snd).indicator hGood
  have sourceEqual :
      (∫⁻ state, Q state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ state, W (parameterReader selection choices orientations full d epsilon state,
        (selectedFlux selection d epsilon state, state))
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
    apply lintegral_congr_ae
    filter_upwards [schedule.ae_definition73ScheduledRegularJointMeasure_contact
      wf.linePathWellFormed presentations epsilon] with state regular
    have member : (parameterReader selection choices orientations full d epsilon state,
        (selectedFlux selection d epsilon state, state)) ∈ good :=
      ⟨⟨regular, rfl⟩, selectedFlux_eq_original_product_of_regular_presentations
        selection d epsilon presentations state regular⟩
    exact (Set.indicator_of_mem member
      (fun point : Parameters selection d × Obs => Q point.2.2)).symm
  have domination (parameter : Parameters selection d) (obs : Obs) :
      obs.1 * W (parameter, obs) ≤
        physicalProduct obs.2 * if (parameter, obs.2) ∈ graph then Q obs.2 else 0 := by
    by_cases member : (parameter, obs) ∈ good
    · have same : obs.1 = physicalProduct obs.2 := member.2
      apply le_of_eq
      rw [show W (parameter, obs) = Q obs.2 from Set.indicator_of_mem member _,
        same, ite_eq_left member.1]
    · rw [show W (parameter, obs) = 0 from Set.indicator_of_notMem member _, mul_zero]
      exact bot_le
  calc
    _ = ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ state, W (parameterReader selection choices orientations full d epsilon state,
          (selectedFlux selection d epsilon state, state))
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) :=
      congrArg (fun value : ℝ≥0∞ =>
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) * value)
        sourceEqual
    _ = ∫⁻ theta, normalizedFluxTracePairing selection choices full d epsilon theta
        (fun obs => W (parameterProjection selection d theta, obs))
        ∂selectedAngleMeasure selection d := law d hd epsilon he W hW
    _ ≤ _ := by
      apply lintegral_mono
      intro theta
      exact (normalizedFluxTracePairing_eq_unweighted_insert selection d epsilon full choices
        theta (fun obs => W (parameterProjection selection d theta, obs))
        (hW.comp (measurable_const.prodMk measurable_id))).le.trans
          (normalizedUnweightedTracePairing_mono selection d epsilon full choices theta
            (fun obs => obs.1 * W (parameterProjection selection d theta, obs))
            (fun obs => physicalProduct obs.2 *
              if (parameterProjection selection d theta, obs.2) ∈ graph then Q obs.2 else 0)
            (domination (parameterProjection selection d theta)))

end

end Boltzmann.Molecule.ActualMixedParameterGraphMajorant
