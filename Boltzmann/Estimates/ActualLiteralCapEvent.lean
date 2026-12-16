module

public import Boltzmann.Estimates.ActualOriginalEdgeEnergy
public import Boltzmann.Molecule.Definition73FullRegularAssociatedIntegral
public import Boltzmann.Molecule.Definition73InputMeasurability
public import Boltzmann.Molecule.Definition73LebesgueTimeCarrier

/-!
# The actual localized literal source admits its original all-edge cap

The bottom-energy support of the SAME event-localized literal equation-(7.8)
input implies an all-edge cap only on the original regular-contact source.
Pull that source's own joint support back through its exact full-real chart,
then intersect the original event with the measurable cap. The actual
associated lower integral is unchanged, including its original epsilon
factor. The new test has the pointwise ALL-raw cutoff used by C2466.

The bottom-energy bound is an explicit localized-input premise. It is not
inferred from measurability of fA, and no high-velocity tail is removed here.
There is no ambient-AE or unweighted-retained-word support assertion, no
position localization, and no terminal classification or general cut claim.
Real clocks, empty components, zero sources and infinite integrals remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualLiteralCapEvent

open Classical MeasureTheory
open ActualOriginalEdgeEnergy
open scoped ENNReal BigOperators

noncomputable section

/-- The cap is on every ORIGINAL edge, read through the actual full-real
source chart. It is not a cap on a replacement terminal or bottom carrier. -/
def fullAllEdgeVelocityCap {M : RawIncidence} (full : M.IsFull)
    (d : ℕ) (L : ℝ) : Set (Definition73RealAssociatedVariables d M) :=
  {input | ∀ edge : M.Edge,
    ‖((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      (d := d) full input).1 edge).2‖ ≤ L}

theorem measurableSet_fullAllEdgeVelocityCap {M : RawIncidence}
    (full : M.IsFull) (d : ℕ) (L : ℝ) :
    MeasurableSet (fullAllEdgeVelocityCap full d L) := by
  let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
    (d := d) full
  change MeasurableSet {input | ∀ edge : M.Edge, ‖((chart input).1 edge).2‖ ≤ L}
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro edge
  exact measurableSet_le
    (((measurable_pi_apply edge).comp chart.measurable.fst).snd.norm) measurable_const

/-- Exact original-source cap insertion for the actual literal input.
The intersected event is measurable, its pulled-back test satisfies the
pointwise all-edge cutoff, and its original associated lower integral is
identical. The bottom-energy premise refers to the original event/test,
not a new source law or a retained-word almost-everywhere assertion. -/
theorem literal_lintegral_eq_cap_inter
    (data : MoleculeData) (wf : data.WellFormed) (full : data.IsFull)
    (d : ℕ) (schedule : data.incidence.Definition73AtomLinearization)
    (hpath : data.incidence.LinePathWellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (lowestPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels epsilon)
    (event : Set (Definition73RealAssociatedVariables d data.incidence))
    (eventMeasurable : MeasurableSet event) (L : ℝ) (nonnegative : 0 ≤ L) :
    let originalQ := event.indicator (fun input => ENNReal.ofReal
      (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input full lowestPositive
          labels tau fA initialLinks) input))
    let cappedEvent := event ∩ fullAllEdgeVelocityCap full d L
    let cappedQ := cappedEvent.indicator (fun input => ENNReal.ofReal
      (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input full lowestPositive
          labels tau fA initialLinks) input))
    (∀ state : Definition73AllEdgeRealAssociatedVariables d data.incidence,
      originalQ
          ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).symm state) ≠ 0 →
        (∑ bottom ∈ data.incidence.bottomEndEdges, ‖(state.1 bottom).2‖ ^ 2) ≤ L ^ 2) →
    MeasurableSet cappedEvent ∧
      (∀ state : Definition73AllEdgeRealAssociatedVariables d data.incidence,
        cappedQ
            ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).symm state) ≠ 0 →
          ∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ L) ∧
      schedule.definition73FullRegularAssociatedLIntegral full hpath presentations epsilon
          originalQ =
        schedule.definition73FullRegularAssociatedLIntegral full hpath presentations epsilon
          cappedQ := by
  intro originalQ cappedEvent cappedQ bottomBound
  let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
    (d := d) full
  refine ⟨eventMeasurable.inter (measurableSet_fullAllEdgeVelocityCap full d L), ?_, ?_⟩
  · intro state nonzero
    have member : chart.symm state ∈ cappedEvent := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside _)
    have cap : ∀ edge : data.incidence.Edge,
        ‖((chart (chart.symm state)).1 edge).2‖ ≤ L := member.2
    simpa only [chart.apply_symm_apply] using cap
  · have ownRegular : ∀ᵐ input ∂schedule.definition73FullRegularAssociatedMeasure
        (d := d) full hpath presentations epsilon,
        ∀ atom : data.incidence.Atom,
          chart input ∈ (presentations atom).definition73RegularContactStateSet epsilon := by
      apply ae_of_ae_map
        (μ := schedule.definition73FullRegularAssociatedMeasure
          (d := d) full hpath presentations epsilon)
        (p := fun state => ∀ atom : data.incidence.Atom,
          state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
        chart.measurable.aemeasurable
      rw [schedule.definition73FullRegularAssociatedMeasure_map_allEdge
        full hpath presentations epsilon]
      exact schedule.ae_definition73ScheduledRegularJointMeasure_contact
        hpath presentations epsilon
    have agrees : originalQ =ᵐ[schedule.definition73FullRegularAssociatedMeasure
        full hpath presentations epsilon] cappedQ := by
      filter_upwards [ownRegular] with input regular
      by_cases member : input ∈ event
      · by_cases inside : input ∈ fullAllEdgeVelocityCap full d L
        · have cappedMember : input ∈ cappedEvent := ⟨member, inside⟩
          simp only [originalQ, cappedQ, Set.indicator_of_mem member,
            Set.indicator_of_mem cappedMember]
        · have zero : originalQ input = 0 := by
            by_contra nonzero
            have inputBound :
                (∑ bottom ∈ data.incidence.bottomEndEdges,
                  ‖((chart input).1 bottom).2‖ ^ 2) ≤ L ^ 2 :=
              bottomBound (chart input) (by
                change originalQ (chart.symm (chart input)) ≠ 0
                simpa only [chart.symm_apply_apply] using nonzero)
            have cap : input ∈ fullAllEdgeVelocityCap full d L :=
              original_edge_velocity_le_of_regularContact data.incidence schedule hpath
                presentations epsilon (chart input) regular L nonnegative inputBound
            exact inside cap
          have outside : input ∉ cappedEvent := fun h => inside h.2
          rw [zero]
          exact (Set.indicator_of_notMem outside _).symm
      · have outside : input ∉ cappedEvent := fun h => member h.1
        simp only [originalQ, cappedQ, Set.indicator_of_notMem member,
          Set.indicator_of_notMem outside]
    exact congrArg
      (fun value : ℝ≥0∞ =>
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) * value)
      (lintegral_congr_ae agrees)

end

end Boltzmann.Molecule.ActualLiteralCapEvent
