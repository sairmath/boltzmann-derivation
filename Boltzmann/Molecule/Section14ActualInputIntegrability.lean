module

public import Boltzmann.Molecule.Section14InputTwist
public import Boltzmann.Molecule.Definition73RegularExtensionIntegral
public import Boltzmann.Molecule.Definition73RetainedFixedTopDisintegration
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Signed integrability of the original Section 14 input

The actual scheduled joint measure restricted to the original strict time
domain pushes all original bottom phases to ordinary bottom volume on its
genuine regular-extension event. The complete shifted product of g is
integrable there when g is measurable and integrable. This supplies joint
L1 of the unchanged section14InputQ before disintegration.

The original retained fixed-top law then gives integrability on a conull
set of fixed tuples and signed Fubini for this same input. These are the
measure prerequisites of the actual native I3 class readback, including
the single-C branch. No conull set is restricted to an arbitrary fixed
fiber, and no every-fixed integrability is asserted. The actual recursive
g receives its input qualifications from strictly earlier Proposition 6.1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ActualInputIntegrability

open Classical MeasureTheory ProbabilityTheory Set
open RetainedFixedTopDisintegration
open scoped BigOperators ProbabilityTheory

noncomputable section

section BottomInput

attribute [local instance 2000] Fintype.ofFinite

/-- The original whole signed input is integrable for its actual joint
measure. The strict clock domain and every original bottom end are kept. -/
theorem integrable_section14InputQ_joint
    {d : ℕ} (data : MoleculeData)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hpath : data.incidence.LinePathWellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (gMeasurable : Measurable g) (gIntegrable : Integrable g volume) :
    Integrable (data.section14InputQ tau g)
      (schedule.definition73ScheduledRegularJointMeasure presentations epsilon) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  let weight : Definition73BottomEndPhaseConfiguration d data.incidence → ℝ :=
    fun bottom => ∏ edge : data.incidence.BottomEnd,
      g (Kinetic.freeTransport origin (bottom edge))
  let states : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
    Prod.snd ⁻¹' definition73RealAssociatedTimeDomain data.layers tau
  let reader : Definition73AllEdgeRealAssociatedVariables d data.incidence →
      Definition73BottomEndPhaseConfiguration d data.incidence :=
    fun state => definition73BottomEndPhaseRestriction state.1
  let source := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  have hstates : MeasurableSet states :=
    (measurableSet_definition73RealAssociatedTimeDomain data.layers tau).preimage measurable_snd
  have hreader : Measurable reader :=
    measurable_definition73BottomEndPhaseRestriction.comp measurable_fst
  have hweight : Measurable weight := by
    apply Finset.measurable_prod
    intro edge _
    exact gMeasurable.comp ((Kinetic.measurable_freeTransport origin).comp (measurable_pi_apply edge))
  have shiftedL1 : Integrable (fun phase => g (Kinetic.freeTransport origin phase)) volume :=
    (Kinetic.measurePreserving_freeTransport origin).integrable_comp_of_integrable gIntegrable
  have bottomL1 : Integrable weight volume := by
    rw [volume_pi]
    exact Integrable.fintype_prod_dep (fun _ => shiftedL1)
  have bottomMap := schedule.definition73ScheduledRegularJointMeasure_restrict_map_bottom
    hpath presentations epsilon states hstates
  have mappedL1 : Integrable weight ((source.restrict states).map reader) := by
    rw [bottomMap]
    exact bottomL1.restrict
  have restrictedL1 : Integrable (weight ∘ reader) (source.restrict states) :=
    (integrable_map_measure hweight.aestronglyMeasurable hreader.aemeasurable).mp mappedL1
  have inputEq : data.section14InputQ tau g = states.indicator (weight ∘ reader) := by
    funext state
    by_cases inside : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau
    · simp [MoleculeData.section14InputQ, states, inside, weight, reader,
        definition73BottomEndPhaseRestriction, Kinetic.freeTransport, origin]
      apply Finset.prod_congr
      · ext edge
        simp only [Finset.mem_univ]
      · intro edge _
        rfl
    · simp [MoleculeData.section14InputQ, states, inside]
  rw [inputEq]
  exact (integrable_indicator_iff hstates).mpr restrictedL1

end BottomInput

private theorem integrable_section14InputQ_compProd
    {d : ℕ} (data : MoleculeData)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hpath : data.incidence.LinePathWellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (gMeasurable : Measurable g) (gIntegrable : Integrable g volume) :
    Integrable
      (fun pair : FixedTopPhase d data.incidence ×
          Definition73AllEdgeRealAssociatedVariables d data.incidence =>
        data.section14InputQ tau g pair.2)
      ((volume : Measure (FixedTopPhase d data.incidence)) ⊗ₘ
        retainedFixedTopKernel schedule hpath presentations epsilon) := by
  have htest : Measurable
      (fun pair : FixedTopPhase d data.incidence ×
          Definition73AllEdgeRealAssociatedVariables d data.incidence =>
        data.section14InputQ tau g pair.2) :=
    (data.section14InputQ_measurable tau g gMeasurable).comp measurable_snd
  have hread : Measurable
      (fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
        (fixedTopReader state, state)) :=
    measurable_fixedTopReader.prodMk measurable_id
  rw [← joint_map_retainedFixedTop_eq_compProd schedule hpath presentations hd positive]
  exact (integrable_map_measure htest.aestronglyMeasurable hread.aemeasurable).mpr
    (integrable_section14InputQ_joint data schedule hpath presentations epsilon tau g
      gMeasurable gIntegrable)

/-- True disintegration of joint L1 supplies a conull set of the original
fixed top tuples. This does not infer L1 at an arbitrary fixed tuple. -/
theorem ae_integrable_section14InputQ_retained
    {d : ℕ} (data : MoleculeData)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hpath : data.incidence.LinePathWellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (gMeasurable : Measurable g) (gIntegrable : Integrable g volume) :
    ∀ᵐ fixed : FixedTopPhase d data.incidence ∂volume,
      Integrable (data.section14InputQ tau g)
        (retainedFixedTopKernel schedule hpath presentations epsilon fixed) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure (FixedTopPhase d data.incidence)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI := isSFiniteKernel_retainedFixedTopKernel (d := d) schedule hpath presentations epsilon
  have jointL1 := integrable_section14InputQ_compProd data schedule hpath presentations hd
    positive tau g gMeasurable gIntegrable
  exact ((Measure.integrable_compProd_iff jointL1.aestronglyMeasurable).mp jointL1).1

/-- The same original signed retained marginal is integrable, and its
integral is the integral of the unchanged whole joint input. -/
theorem integral_section14InputQ_joint_eq_retained
    {d : ℕ} (data : MoleculeData)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hpath : data.incidence.LinePathWellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (gMeasurable : Measurable g) (gIntegrable : Integrable g volume) :
    Integrable
      (fun fixed : FixedTopPhase d data.incidence =>
        ∫ state, data.section14InputQ tau g state
          ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) volume ∧
      (∫ state, data.section14InputQ tau g state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
        ∫ fixed : FixedTopPhase d data.incidence, ∫ state, data.section14InputQ tau g state
          ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed ∂volume := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure (FixedTopPhase d data.incidence)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI := isSFiniteKernel_retainedFixedTopKernel (d := d) schedule hpath presentations epsilon
  let test := fun pair : FixedTopPhase d data.incidence ×
      Definition73AllEdgeRealAssociatedVariables d data.incidence =>
    data.section14InputQ tau g pair.2
  have jointL1 := integrable_section14InputQ_compProd data schedule hpath presentations hd
    positive tau g gMeasurable gIntegrable
  have normL1 := (Measure.integrable_compProd_iff jointL1.aestronglyMeasurable).mp jointL1
  have marginalL1 : Integrable
      (fun fixed : FixedTopPhase d data.incidence =>
        ∫ state, data.section14InputQ tau g state
          ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) volume :=
    normL1.2.mono'
      (((data.section14InputQ_measurable tau g gMeasurable).comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right').aestronglyMeasurable
      (Filter.Eventually.of_forall fun fixed => norm_integral_le_integral_norm _)
  refine ⟨marginalL1, ?_⟩
  have hread : Measurable
      (fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
        (fixedTopReader state, state)) :=
    measurable_fixedTopReader.prodMk measurable_id
  have htest : Measurable test :=
    (data.section14InputQ_measurable tau g gMeasurable).comp measurable_snd
  have law := joint_map_retainedFixedTop_eq_compProd schedule hpath presentations hd positive
  calc
    _ = ∫ pair, test pair ∂(schedule.definition73ScheduledRegularJointMeasure
          presentations epsilon).map (fun state => (fixedTopReader state, state)) :=
      (integral_map hread.aemeasurable htest.aestronglyMeasurable).symm
    _ = ∫ pair, test pair ∂((volume : Measure (FixedTopPhase d data.incidence)) ⊗ₘ
          retainedFixedTopKernel schedule hpath presentations epsilon) := by rw [law]
    _ = _ := Measure.integral_compProd jointL1

end
end Boltzmann.Molecule.Section14ActualInputIntegrability
