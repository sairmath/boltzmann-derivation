module

public import Boltzmann.Molecule.ActualTerminalNamedAngularSource
public import Boltzmann.Molecule.ActualMixedFluxObservation

/-!
# Original physical selected product in terminal-named joint source coordinates

The observed scalar is the finite product of the ORIGINAL selected atoms'
incoming fluxes, with the caller's genuine presentation family. Its equality
to the recursive mixed weight is proved on this same original contact source,
not assumed in the angular law. Independent angles are then indexed by their
literal terminal owners. The literal input consumer retains the original
event, full real time domain, labels, density, links and epsilon factor.
This is a weighted joint-source statement, not unweighted support or a
chronological identification of the paper remainder R.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalPhysicalFluxSource

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualMixedSelectedSpine ActualMixedSelectedSource ActualMixedSelectedTerminalMap
open ActualMixedSelectedFluxWeight ActualMixedFluxObservation
open ActualTerminalNamedAngularSource ActualNormalThreeAngularChart
open ActualWholeThreeAngularSource
open scoped ENNReal BigOperators

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}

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

/-- The finite product at the exact ORIGINAL selected atoms is observed
together with the entire original state. Actual terminal names index the
independent angles; the original schedule/presentation and epsilon are kept.
Neither a product-matching identity nor a source equality is a premise. -/
theorem exists_original_product_eq_terminal_trace
    (selection : Selection tree) (full : data.IsFull)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    ∃ (choices : Choices selection) (orientations : Orientations selection),
      IncomingWitness selection choices orientations ∧
      ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ W : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
      Measurable W →
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ state, W ((∏ atom ∈ selectedOriginalAtoms selection,
            definition73IncomingFlux epsilon
              (state.2 atom, (presentations atom).incomingPhasePair state.1)), state)
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
          ∫⁻ named, normalizedFluxTracePairing selection choices full d epsilon
              ((terminalCoordinates selection d).symm named) W
            ∂Measure.pi
              (fun _ : ↥(selectedTerminalComponents selection) => angularMeasure d) := by
  obtain ⟨choices, orientations, incoming, law⟩ :=
    exists_lintegral_original_eq_flux_observation selection full schedule presentations
  refine ⟨choices, orientations, incoming, ?_⟩
  intro d hd epsilon he W hW
  have originalPairing :
      (∫⁻ state, W ((∏ atom ∈ selectedOriginalAtoms selection,
          definition73IncomingFlux epsilon
            (state.2 atom, (presentations atom).incomingPhasePair state.1)), state)
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ state, W (selectedFlux selection d epsilon state, state)
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
    apply lintegral_congr_ae
    filter_upwards [ae_scheduledRegularJointMeasure_selectedFlux_eq_original_product
      selection d epsilon schedule presentations] with state same
    rw [same]
  rw [originalPairing, law d hd epsilon he W hW]
  exact lintegral_selectedAngleMeasure_eq_terminal selection d
    (fun theta => normalizedFluxTracePairing selection choices full d epsilon theta W)

/-- The whole-three set is selected internally. Any measurable observation
of its actual ORIGINAL physical flux product is coupled to the literal Q_M
1_P input on the SAME normalized terminal-named source. Setting H to one
forgets only the observed scalar, not any density or native operator. -/
theorem exists_literal_wholeThree_physical_flux_observation
    (skeleton : Selection tree) (full : data.IsFull)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    let selected := wholeThreeTerminals tree
    let marked := markSelected skeleton selected
    ∃ (choices : Choices marked) (orientations : Orientations marked),
      selectedTerminalComponents marked = selected ∧
      selectedCount marked = selected.card ∧
      IncomingWitness marked choices orientations ∧
      ∀ (d : ℕ), 0 < d →
        ∀ (lowest : 1 ≤ data.layers.bounds.ellLo)
          (labels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth)
          (fA : ApproximateOneParticleDensity d) (epsilon : ℝ), 0 < epsilon →
          ∀ (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels epsilon)
            (event : Set (Definition73RealAssociatedVariables d data.incidence)),
            MeasurableSet event → ∀ H : ℝ≥0∞ → ℝ≥0∞, Measurable H →
            let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
            let originalQ := event.indicator (fun input => ENNReal.ofReal
              (definition73RealTimeZeroExtension
                (definition73FullLiteralEquation78Input full lowest labels tau fA initialLinks) input))
            let physicalProduct := fun state :
                Definition73AllEdgeRealAssociatedVariables d data.incidence =>
              ∏ atom ∈ selectedOriginalAtoms marked, definition73IncomingFlux epsilon
                (state.2 atom, (presentations atom).incomingPhasePair state.1)
            schedule.definition73FullRegularAssociatedLIntegral full wf.linePathWellFormed
                presentations epsilon
                (fun input => H (physicalProduct (chart input)) * originalQ input) =
              ∫⁻ named, normalizedFluxTracePairing marked choices full d epsilon
                  ((terminalCoordinates marked d).symm named)
                  (fun obs => H obs.1 * originalQ (chart.symm obs.2))
                ∂Measure.pi
                  (fun _ : ↥(selectedTerminalComponents marked) => angularMeasure d) := by
  dsimp only
  let marked := markSelected skeleton (wholeThreeTerminals tree)
  obtain ⟨choices, orientations, incoming, law⟩ :=
    exists_original_product_eq_terminal_trace marked full schedule presentations
  refine ⟨choices, orientations,
    selectedTerminalComponents_markSelected skeleton full _
      (fun terminal member => (mem_wholeThreeTerminals tree terminal).mp member),
    selectedCount_markSelected skeleton full _
      (fun terminal member => (mem_wholeThreeTerminals tree terminal).mp member), incoming, ?_⟩
  intro d hd lowest labels tau fA epsilon he initialLinks event hevent H hH
  let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
  let originalQ := event.indicator (fun input => ENNReal.ofReal
    (definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input full lowest labels tau fA initialLinks) input))
  let physicalProduct := fun state :
      Definition73AllEdgeRealAssociatedVariables d data.incidence =>
    ∏ atom ∈ selectedOriginalAtoms marked, definition73IncomingFlux epsilon
      (state.2 atom, (presentations atom).incomingPhasePair state.1)
  have hQ : Measurable originalQ :=
    (ENNReal.measurable_ofReal.comp
      (measurable_definition73RealTimeZeroExtension
        (measurable_definition73FullLiteralEquation78Input
          full lowest labels tau fA initialLinks))).indicator hevent
  have hB : Measurable physicalProduct :=
    measurable_originalProduct (selectedOriginalAtoms marked) presentations d epsilon
  let observed := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
    H (physicalProduct state) * originalQ (chart.symm state)
  have hObserved : Measurable observed := (hH.comp hB).mul (hQ.comp chart.symm.measurable)
  have fullPairing :
      (∫⁻ input, H (physicalProduct (chart input)) * originalQ input
        ∂schedule.definition73FullRegularAssociatedMeasure full
          wf.linePathWellFormed presentations epsilon) =
      ∫⁻ state, observed state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
    rw [← schedule.definition73FullRegularAssociatedMeasure_map_allEdge full
      wf.linePathWellFormed presentations epsilon,
      lintegral_map hObserved chart.measurable]
    apply lintegral_congr
    intro input
    simp only [observed, chart.symm_apply_apply]
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
    (∫⁻ input, H (physicalProduct (chart input)) * originalQ input
      ∂schedule.definition73FullRegularAssociatedMeasure full
        wf.linePathWellFormed presentations epsilon) = _
  rw [fullPairing]
  exact law d hd epsilon he (fun obs => H obs.1 * originalQ (chart.symm obs.2))
    ((hH.comp measurable_fst).mul
      ((hQ.comp chart.symm.measurable).comp measurable_snd))

end

end Boltzmann.Molecule.ActualTerminalPhysicalFluxSource
