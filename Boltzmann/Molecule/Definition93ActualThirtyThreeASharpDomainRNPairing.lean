module

public import Boltzmann.Molecule.Definition93ActualThirtyThreeAWeightedMarginalAC
public import Boltzmann.Molecule.Definition73SignedWeightedMarginalRNPairing
public import Boltzmann.Molecule.Definition73NonfullFixedCoordinateTransfer
public import Boltzmann.Molecule.Definition73AssociatedDomainNormalization
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector
public import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Actual signed sharp-domain source equals its normalized native RN pairing



Locked arXiv:2408.07818v3, Definition7.3/Remark7.4 printed64--65,
Remark8.15 printed73 and Proposition9.3(1) printed78--79. Actual whole33A
geometry identifies the ENTIRE weighted fixed-boundary marginal, not only
its RN part. Compact-source L1 derives finite signed weights and pairing
integrability. Every fixed label, the strict original D, signed Q, original
clock tuple and epsilon factor remain literal. No smallness, velocity
support, supplied absolute continuity or source-L1 assumption is added.

The output is the same native ALL-fixed signed RN expression bounded in
the earlier actual-source gain. This is a distributional test identity,
not an every-fixed-parameter physical fiber or unrestricted Delta claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualThirtyThreeASharpDomainRNPairing

open Classical MeasureTheory Set NonfullFixedCoordinateTransfer
open scoped ENNReal

noncomputable section

/-- The normalized original sharp-D compact source pairs with boundary
tests through the ENTIRE same signed native RN output. -/
theorem integrable_and_integral_compact_sharp_domain
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (regular : data.incidence.IsRegular)
    (shape : data.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ)
    (seven : data.incidence.edgeCount = 7)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (schedule : data.incidence.Definition73AtomLinearization)
    (tau : PositiveLayerWidth) (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (Q : Definition73RealAssociatedVariables d data.incidence ×
      Definition73FixedPhaseConfiguration d data.incidence → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q)
    (W : Definition73FixedPhaseConfiguration d data.incidence → ℝ)
    (continuousW : Continuous W) (compactW : HasCompactSupport W) :
    let source := schedule.definition73ScheduledRegularJointMeasure presentations epsilon
    let boundaryVolume : Measure (Definition73FixedPhaseConfiguration d data.incidence) := volume
    let event := {input : Definition73RealAssociatedVariables d data.incidence ×
        Definition73FixedPhaseConfiguration d data.incidence |
      input.1.2 ∈ definition73RealAssociatedTimeDomain data.layers tau}
    let q := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      event.indicator Q (nonfullFixedCoordinateMeasurableEquiv state)
    let reader := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      definition73RestrictFixedPhase d data.incidence state.1
    let positive := (source.withDensity (fun state => ENNReal.ofReal (q state))).map reader
    let negative := (source.withDensity (fun state => ENNReal.ofReal (-q state))).map reader
    let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
    let RQ := fun fixed => factor *
      ((positive.rnDeriv boundaryVolume fixed).toReal -
        (negative.rnDeriv boundaryVolume fixed).toReal)
    Integrable (fun fixed => W fixed * RQ fixed) boundaryVolume ∧
      (∫ fixed, W fixed * RQ fixed ∂boundaryVolume) =
        factor * ∫ input, event.indicator Q input * W input.2
          ∂nonfullFixedRegularJointMeasure schedule presentations epsilon := by
  let M := data.incidence
  let X := Definition73RealAssociatedVariables d M × Definition73FixedPhaseConfiguration d M
  let Raw := Definition73AllEdgeRealAssociatedVariables d M
  let Boundary := Definition73FixedPhaseConfiguration d M
  let source := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let boundaryVolume : Measure Boundary := volume
  let chart := nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M)
  let event : Set X := {input | input.1.2 ∈ definition73RealAssociatedTimeDomain data.layers tau}
  let q : Raw → ℝ := fun state => event.indicator Q (chart state)
  let reader : Raw → Boundary := fun state => definition73RestrictFixedPhase d M state.1
  let positive := (source.withDensity (fun state => ENNReal.ofReal (q state))).map reader
  let negative := (source.withDensity (fun state => ENNReal.ofReal (-q state))).map reader
  let factor := definition73AssociatedEpsilonFactor d M epsilon
  let difference : Boundary → ℝ := fun fixed =>
    (positive.rnDeriv boundaryVolume fixed).toReal - (negative.rnDeriv boundaryVolume fixed).toReal
  change Integrable (fun fixed => W fixed * (factor * difference fixed)) boundaryVolume ∧
    (∫ fixed, W fixed * (factor * difference fixed) ∂boundaryVolume) =
      factor * ∫ input, event.indicator Q input * W input.2
        ∂nonfullFixedRegularJointMeasure schedule presentations epsilon
  have eventMeasurable : MeasurableSet event :=
    (measurableSet_definition73RealAssociatedTimeDomain data.layers tau).preimage
      (measurable_snd.comp measurable_fst)
  have measurableQ : Measurable q :=
    (continuousQ.measurable.indicator eventMeasurable).comp chart.measurable
  have sourceL1 : Integrable q source := by
    have jointL1 := (integrable_nonfullFixedRegularJointMeasure_compact schedule
      wellFormed.linePathWellFormed presentations epsilon Q continuousQ compactQ).indicator
        eventMeasurable
    exact (integrable_map_equiv chart (event.indicator Q)).mp jointL1
  have readerMeasurable : Measurable reader :=
    (measurable_definition73RestrictFixedPhase d M).comp measurable_fst
  have positiveAC : positive ≪ boundaryVolume :=
    ActualThirtyThreeAWeightedMarginalAC.weighted_fixed_marginal_absolutelyContinuous
      data wellFormed regular shape seven presentations schedule hd he measurableQ.ennreal_ofReal
  have negativeAC : negative ≪ boundaryVolume :=
    ActualThirtyThreeAWeightedMarginalAC.weighted_fixed_marginal_absolutelyContinuous
      data wellFormed regular shape seven presentations schedule hd he measurableQ.neg.ennreal_ofReal
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite boundaryVolume := by
    change SigmaFinite (volume : Measure (Definition73FixedPhaseConfiguration d M))
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  obtain ⟨C, boundW⟩ := compactW.exists_bound_of_continuous continuousW
  have paired := SignedWeightedMarginalRNPairing.integrable_and_integral_rnDeriv_difference_eq
    source boundaryVolume reader readerMeasurable q measurableQ sourceL1
    positiveAC negativeAC W continuousW.measurable C (fun fixed => by
      simpa only [Real.norm_eq_abs] using boundW fixed)
  change Integrable (fun fixed => W fixed * difference fixed) boundaryVolume ∧
    (∫ fixed, W fixed * difference fixed ∂boundaryVolume) =
      ∫ state, q state * W (reader state) ∂source at paired
  refine ⟨(paired.1.const_mul factor).congr (Filter.Eventually.of_forall
    (fun fixed => by ring)), ?_⟩
  calc
    _ = ∫ fixed, factor * (W fixed * difference fixed) ∂boundaryVolume := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun fixed => by ring)
    _ = factor * (∫ fixed, W fixed * difference fixed ∂boundaryVolume) :=
      integral_const_mul factor _
    _ = factor * ∫ state, q state * W (reader state) ∂source := by rw [paired.2]
    _ = factor * ∫ input, event.indicator Q input * W input.2
        ∂nonfullFixedRegularJointMeasure schedule presentations epsilon := by
      congr 1
      exact (integral_map_equiv chart
        (fun input : X => event.indicator Q input * W input.2)).symm

end

end Boltzmann.Molecule.ActualThirtyThreeASharpDomainRNPairing
