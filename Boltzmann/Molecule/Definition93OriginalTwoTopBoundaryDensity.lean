module

public import Boltzmann.Molecule.Definition93OriginalTwoTopFixedPairVolume
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Original two-top boundary density of the actual regular joint source

Locked arXiv:2408.07818v3, Definition 7.3,
equations (7.4)--(7.6), printed pages 64--65, and Proposition 9.3(1),
printed pages 78--79.

The original fixed labels are exactly F.top0 and G.top1. The existing
literal fixedTopChart identifies ALL-fixed phases with the actual
retained-top parameter carrier and preserves native volume with scalar
one. Transporting the proved original joint-test disintegration through
that chart yields the SAME arbitrary boundary/raw-state test.

For an arbitrary measurable nonnegative weight P, the original weighted
ALL-fixed marginal is native volume with density equal to the actual
retained-top lower integral at the supplied charted tuple. This density
is measurable and equals the native-volume RN derivative almost
everywhere. Native base sigma-finiteness is derived; neither finite weight,
finite target mass, target sigma-finiteness nor L1 is assumed.

No bond, two-atom exhaustiveness, kind, no-empty or source-law premise is
needed beyond the literal top-fixed shape and the existing positive
dimension/radius joint assembly. The original clocks and raw test are
unchanged. No epsilon normalization is inserted, no arbitrary physical
fiber or unrestricted Delta is identified, and RN equality is only AE.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalTwoTopBoundaryDensity

open Classical MeasureTheory
open RetainedFixedTopDisintegration OriginalTwoTopFixedPairVolume
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (F G : data.incidence.Atom)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (fixed_shape : ∀ edge : data.incidence.Edge,
    edge ∈ data.incidence.fixedEndEdges ↔
      edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)

/-- The existing actual retained-top joint law, expressed over the native
ORIGINAL ALL-fixed carrier with an arbitrary non-product joint test. -/
theorem lintegral_joint_allFixed_retainedTop_test
    {d : ℕ} (schedule : data.incidence.Definition73AtomLinearization)
    (hpath : data.incidence.LinePathWellFormed) (hd : 0 < d)
    {epsilon : ℝ} (he : 0 < epsilon)
    {Q : Definition73FixedPhaseConfiguration d data.incidence ×
      Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ state, Q (definition73RestrictFixedPhase d data.incidence state.1, state)
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ fixed : Definition73FixedPhaseConfiguration d data.incidence,
        ∫⁻ state, Q (fixed, state)
          ∂retainedFixedTopKernel schedule hpath presentations epsilon
            (fixedTopChart data F G presentations fixed_shape d fixed)
        ∂volume := by
  let chart := fixedTopChart data F G presentations fixed_shape d
  let test : FixedTopPhase d data.incidence ×
      Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞ :=
    fun pair => Q (chart.symm pair.1, pair.2)
  have htest : Measurable test :=
    hQ.comp ((chart.symm.measurable.comp measurable_fst).prodMk measurable_snd)
  have reader (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
      chart.symm (fixedTopReader state) =
        definition73RestrictFixedPhase d data.incidence state.1 := by
    apply chart.injective
    rw [chart.apply_symm_apply]
    rfl
  calc
    _ = ∫⁻ state, test (fixedTopReader state, state)
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
      apply lintegral_congr
      intro state
      change Q (definition73RestrictFixedPhase d data.incidence state.1, state) =
        Q (chart.symm (fixedTopReader state), state)
      rw [reader state]
    _ = ∫⁻ fixed : FixedTopPhase d data.incidence,
        ∫⁻ state, test (fixed, state)
          ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed
        ∂volume :=
      lintegral_joint_retainedFixedTop_test schedule hpath presentations hd he htest
    _ = ∫⁻ fixed : Definition73FixedPhaseConfiguration d data.incidence,
        ∫⁻ state, test (chart fixed, state)
          ∂retainedFixedTopKernel schedule hpath presentations epsilon (chart fixed)
        ∂volume :=
      MeasurePreserving.lintegral_map_equiv
        (fun fixed : FixedTopPhase d data.incidence => ∫⁻ state, test (fixed, state)
          ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed)
        chart (measurePreserving_fixedTopChart data F G presentations fixed_shape d)
    _ = _ := by
      apply lintegral_congr
      intro fixed
      apply lintegral_congr
      intro state
      change Q (chart.symm (chart fixed), state) = Q (fixed, state)
      rw [chart.symm_apply_apply]

/-- The original weighted ALL-fixed marginal has the actual retained-top
density, and its RN derivative agrees with that density almost everywhere.
The weight may be infinite; only the native base is required sigma-finite. -/
theorem measurable_map_withDensity_and_rnDeriv_eq_retainedTop_density
    {d : ℕ} (schedule : data.incidence.Definition73AtomLinearization)
    (hpath : data.incidence.LinePathWellFormed) (hd : 0 < d)
    {epsilon : ℝ} (he : 0 < epsilon)
    {P : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hP : Measurable P) :
    let density := fun originalFixed : Definition73FixedPhaseConfiguration d data.incidence =>
      ∫⁻ state, P state ∂retainedFixedTopKernel schedule hpath presentations epsilon
        (fixedTopChart data F G presentations fixed_shape d originalFixed)
    let marginal :=
      ((schedule.definition73ScheduledRegularJointMeasure presentations epsilon).withDensity P).map
        (fun state => definition73RestrictFixedPhase d data.incidence state.1)
    let boundaryVolume := (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
    Measurable density ∧ marginal = boundaryVolume.withDensity density ∧
      marginal.rnDeriv boundaryVolume =ᵐ[boundaryVolume] density := by
  let chart := fixedTopChart data F G presentations fixed_shape d
  let source := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let reader := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
    definition73RestrictFixedPhase d data.incidence state.1
  let density := fun originalFixed : Definition73FixedPhaseConfiguration d data.incidence =>
    ∫⁻ state, P state ∂retainedFixedTopKernel schedule hpath presentations epsilon
      (chart originalFixed)
  have readerMeasurable : Measurable reader :=
    (measurable_definition73RestrictFixedPhase d data.incidence).comp measurable_fst
  have hFiber : Measurable (fun fixed : FixedTopPhase d data.incidence =>
      ∫⁻ state, P state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) :=
    hP.lintegral_kernel
  have hDensity : Measurable density := hFiber.comp chart.measurable
  have law : (source.withDensity P).map reader =
      (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)).withDensity density := by
    apply Measure.ext
    intro s hs
    rw [Measure.map_apply readerMeasurable hs,
      withDensity_apply _ (hs.preimage readerMeasurable), withDensity_apply _ hs]
    have weightMeasurable : Measurable (s.indicator (fun _ => (1 : ℝ≥0∞))) :=
      measurable_const.indicator hs
    have jointMeasurable : Measurable (fun pair :
        Definition73FixedPhaseConfiguration d data.incidence ×
          Definition73AllEdgeRealAssociatedVariables d data.incidence =>
        s.indicator (fun _ => (1 : ℝ≥0∞)) pair.1 * P pair.2) :=
      (weightMeasurable.comp measurable_fst).mul (hP.comp measurable_snd)
    have test := lintegral_joint_allFixed_retainedTop_test
      data F G presentations fixed_shape schedule hpath hd he jointMeasurable
    change (∫⁻ state, s.indicator (fun _ => (1 : ℝ≥0∞)) (reader state) * P state ∂source) =
      ∫⁻ fixed : Definition73FixedPhaseConfiguration d data.incidence,
        ∫⁻ state, s.indicator (fun _ => (1 : ℝ≥0∞)) fixed * P state
          ∂retainedFixedTopKernel schedule hpath presentations epsilon (chart fixed)
        ∂volume at test
    calc
      (∫⁻ state in reader ⁻¹' s, P state ∂source) =
          ∫⁻ state, s.indicator (fun _ => (1 : ℝ≥0∞)) (reader state) * P state ∂source := by
        rw [← lintegral_indicator (hs.preimage readerMeasurable)]
        apply lintegral_congr
        intro state
        by_cases belongs : reader state ∈ s <;> simp [belongs]
      _ = ∫⁻ fixed : Definition73FixedPhaseConfiguration d data.incidence,
          ∫⁻ state, s.indicator (fun _ => (1 : ℝ≥0∞)) fixed * P state
            ∂retainedFixedTopKernel schedule hpath presentations epsilon (chart fixed)
          ∂volume := test
      _ = ∫⁻ fixed in s, density fixed ∂volume := by
        rw [← lintegral_indicator hs]
        apply lintegral_congr
        intro fixed
        by_cases belongs : fixed ∈ s <;> simp [density, belongs]
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite
      (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  change Measurable density ∧ (source.withDensity P).map reader = volume.withDensity density ∧
    ((source.withDensity P).map reader).rnDeriv volume =ᵐ[volume] density
  refine ⟨hDensity, law, ?_⟩
  rw [law]
  exact Measure.rnDeriv_withDensity volume hDensity

end

end Boltzmann.Molecule.OriginalTwoTopBoundaryDensity
