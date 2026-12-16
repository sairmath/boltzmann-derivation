module

public import Boltzmann.Molecule.Definition93OutgoingOriginalFixedBottomVolume
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Original all-bottom fixed boundary density



Locked arXiv:2408.07818v3, Definition 7.3, equations (7.4)--(7.6),
printed pages 64--65, and Proposition 9.3(1), printed pages 78--79.

The original fixed labels are F.bottom0 and G.bottom1. The existing
fixedBottomChart retains exactly these original labels and transports
native ALL-fixed volume to actual fixed-bottom volume with scalar one.
The proved arbitrary joint-test law, not a supplied disintegration,
identifies the weighted original scheduled-joint ALL-fixed marginal.

For every measurable nonnegative Q, including infinite weights, its
density is the actual retainedFixedBottomKernel lower integral at the
charted original tuple. Actual kernel s-finiteness and chart measurability
give measurable density. Measurable indicator tests identify the measure;
native base sigma-finiteness then identifies its RN derivative only AE.
The whole original raw state and signed clocks in Q remain unchanged.

All natural dimensions and real radii are allowed. No atom-kind, bond,
two-atom exhaustiveness, no-empty, positive-radius, finite target mass,
target sigma-finiteness, L1 or source-law premise is added. No epsilon
normalization or analytic gain is asserted, and no independently defined
physical conditional fiber or unrestricted Delta is identified.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingOriginalBoundaryDensity

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedBottomDisintegration OutgoingOriginalFixedBottomVolume
open scoped ENNReal

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

/-- An arbitrary original nonnegative weight has the measurable actual
retained-bottom boundary density, with native-volume RN equality AE.
Neither finiteness of the weight nor finiteness of its marginal is assumed. -/
theorem measurable_map_withDensity_and_rnDeriv_eq_retainedBottom_density
    (data : MoleculeData) (F G : data.incidence.Atom)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
    {d : ℕ} (schedule : data.incidence.Definition73AtomLinearization)
    (hpath : data.incidence.LinePathWellFormed) (epsilon : ℝ)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    let density := fun originalFixed : Definition73FixedPhaseConfiguration d data.incidence =>
      ∫⁻ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon
        (fixedBottomChart data F G presentations fixed_shape d originalFixed)
    let marginal :=
      ((schedule.definition73ScheduledRegularJointMeasure presentations epsilon).withDensity Q).map
        (fun state => definition73RestrictFixedPhase d data.incidence state.1)
    let boundaryVolume := (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
    Measurable density ∧ marginal = boundaryVolume.withDensity density ∧
      marginal.rnDeriv boundaryVolume =ᵐ[boundaryVolume] density := by
  let chart := fixedBottomChart data F G presentations fixed_shape d
  let source := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let reader := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
    definition73RestrictFixedPhase d data.incidence state.1
  let density := fun originalFixed : Definition73FixedPhaseConfiguration d data.incidence =>
    ∫⁻ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon
      (chart originalFixed)
  letI : IsSFiniteKernel
      (retainedFixedBottomKernel (d := d) schedule presentations epsilon) :=
    isSFiniteKernel_retainedFixedBottomKernel schedule presentations epsilon
  have readerMeasurable : Measurable reader :=
    (measurable_definition73RestrictFixedPhase d data.incidence).comp measurable_fst
  have hFiber : Measurable (fun fixed : FixedBottomPhase d data.incidence =>
      ∫⁻ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed) :=
    hQ.lintegral_kernel
  have hDensity : Measurable density := hFiber.comp chart.measurable
  have law : (source.withDensity Q).map reader =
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
        s.indicator (fun _ => (1 : ℝ≥0∞)) pair.1 * Q pair.2) :=
      (weightMeasurable.comp measurable_fst).mul (hQ.comp measurable_snd)
    have test := lintegral_joint_allFixed_retainedBottom_test
      data F G presentations fixed_shape schedule hpath epsilon jointMeasurable
    change (∫⁻ state, s.indicator (fun _ => (1 : ℝ≥0∞)) (reader state) * Q state ∂source) =
      ∫⁻ fixed : Definition73FixedPhaseConfiguration d data.incidence,
        ∫⁻ state, s.indicator (fun _ => (1 : ℝ≥0∞)) fixed * Q state
          ∂retainedFixedBottomKernel schedule presentations epsilon (chart fixed)
        ∂volume at test
    calc
      (∫⁻ state in reader ⁻¹' s, Q state ∂source) =
          ∫⁻ state, s.indicator (fun _ => (1 : ℝ≥0∞)) (reader state) * Q state ∂source := by
        rw [← lintegral_indicator (hs.preimage readerMeasurable)]
        apply lintegral_congr
        intro state
        by_cases belongs : reader state ∈ s <;> simp [belongs]
      _ = ∫⁻ fixed : Definition73FixedPhaseConfiguration d data.incidence,
          ∫⁻ state, s.indicator (fun _ => (1 : ℝ≥0∞)) fixed * Q state
            ∂retainedFixedBottomKernel schedule presentations epsilon (chart fixed)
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
  change Measurable density ∧ (source.withDensity Q).map reader = volume.withDensity density ∧
    ((source.withDensity Q).map reader).rnDeriv volume =ᵐ[volume] density
  refine ⟨hDensity, law, ?_⟩
  rw [law]
  exact Measure.rnDeriv_withDensity volume hDensity

end

end Boltzmann.Molecule.OutgoingOriginalBoundaryDensity
