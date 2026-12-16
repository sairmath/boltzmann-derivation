module

public import Boltzmann.Molecule.Definition73ScheduledWholeDomainTieNullity
public import Boltzmann.Molecule.Definition73RawScheduleIndependence

/-!
# Whole-domain time injectivity for every regular extension of almost every bottom

Locked source: arXiv:2408.07818v3, Definition 7.3, equation (7.5),
Remark 7.4(3), and the finite construction in Proposition 7.5, printed
pages 64--67. The actual scheduled regular joint measure gives zero mass
to noninjective original atom times inside the WHOLE original real domain.
Its defining integral over ALL original bottom phases therefore gives
zero terminal-kernel mass to that measurable event at almost every bottom.

The exceptional bottom set is fixed BEFORE quantifying over any original
all-edge/time state. Every fully regular state extending such a bottom
determines the actual terminal raw kernel as its exact Dirac measure.
Consequently its original time tuple, if in the whole domain, is injective.
No measurable existential projection or intersection over all states is
taken, and the Dirac coefficient one is the proved fixed-point law, not
an inference from support or a Markov assumption.

The two finite enumerations of the SAME bottom carrier are explicitly
identified inside ordinary product volume; no measure is rescaled or
replaced. Empty atoms, empty lines and all bottom ends remain. Positive
dimension and diameter are the existing joint-nullity hypotheses. No
existence, fullness, positive lowest layer, physical reduction, prescribed
dynamics, input nullity, or time-injectivity premise is supplied. This is
a regular-extension statement, not the full physical indicator or Delta.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization

open Classical MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- For almost every ordinary ALL-bottom phase configuration, EVERY
fully regular matching original state in the whole real domain has
injective atom times. The bottom exceptional set precedes the state. -/
theorem ae_definition73BottomEndPhase_regular_wholeDomain_time_injective
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (layers : LayerData M) (tau : PositiveLayerWidth) :
    ∀ᵐ bottom : Definition73BottomEndPhaseConfiguration d M ∂volume,
      ∀ state : Definition73AllEdgeRealAssociatedVariables d M,
        definition73BottomEndPhaseRestriction state.1 = bottom →
        (∀ atom : M.Atom,
          state ∈ (presentations atom).definition73RegularContactStateSet epsilon) →
        state.2 ∈ definition73RealAssociatedTimeDomain layers tau →
        Function.Injective state.2 := by
  let kernel := schedule.definition73RawBottomBoundaryKernel
    (d := d) presentations epsilon
  let event : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    {state | state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      ¬ Function.Injective state.2}
  have eventMeasurable : MeasurableSet event := by
    letI : Finite M.Definition73AtomLinearization := finite_definition73AtomLinearization
    change MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M |
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
        ¬ Function.Injective state.2}
    rw [definition73WholeDomainTieStateSet_eq_iUnion_scheduledAdjacent]
    exact MeasurableSet.iUnion fun other ↦ MeasurableSet.iUnion fun first ↦
      MeasurableSet.iUnion fun second ↦
        measurableSet_definition73ScheduledAdjacentTieStateSet layers tau other first second
  have bottomVolume :
      (letI : Fintype M.BottomEnd := Fintype.ofFinite M.BottomEnd
       (volume : Measure (Definition73BottomEndPhaseConfiguration d M))) =
        (volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
    have same : Fintype.ofFinite M.BottomEnd = Subtype.fintype M.IsBottomEnd :=
      Subsingleton.elim _ _
    exact congrArg (fun enumeration : Fintype M.BottomEnd ↦
      (show Measure (Definition73BottomEndPhaseConfiguration d M) from
      @volume (Definition73BottomEndPhaseConfiguration d M)
        (@MeasureSpace.pi M.BottomEnd enumeration (fun _ ↦ PhasePoint d)
          (fun _ ↦ inferInstance)))) same
  have bindNull :
      ((letI : Fintype M.BottomEnd := Fintype.ofFinite M.BottomEnd
        (volume : Measure (Definition73BottomEndPhaseConfiguration d M))).bind kernel)
          event = 0 :=
    schedule.definition73ScheduledRegularJointMeasure_wholeDomain_tie_null
      hpath presentations hd he layers tau
  have integratedNull :
      (∫⁻ bottom : Definition73BottomEndPhaseConfiguration d M,
        kernel bottom event ∂volume) = 0 := by
    rw [bottomVolume, Measure.bind_apply eventMeasurable kernel.aemeasurable] at bindNull
    exact bindNull
  have fibersNull :=
    (lintegral_eq_zero_iff (kernel.measurable_coe eventMeasurable)).mp integratedNull
  filter_upwards [fibersNull] with bottom fiberNull
  intro state boundary regular inDomain
  by_contra notInjective
  have inEvent : state ∈ event := ⟨inDomain, notInjective⟩
  have exactFiber : kernel bottom = Measure.dirac state :=
    schedule.definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
      hpath presentations epsilon bottom state boundary regular
  rw [exactFiber, Measure.dirac_apply_of_mem inEvent] at fiberNull
  exact one_ne_zero fiberNull

end

end Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization
