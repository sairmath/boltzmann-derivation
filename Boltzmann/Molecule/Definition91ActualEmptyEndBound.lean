module

public import Boltzmann.Molecule.Definition91ActualEmptyEndSource
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# A finite signed bound on the original single-empty-end source

Locked source: arXiv:2408.07818v3, Proposition 9.1(4),
equations (9.8)--(9.9), printed pages 75--77. The exact source identity is
already proved; here the original real observable has a pointwise bound
and closed position/velocity support on its literal empty-star coordinate.

Its actual source norm integral is bounded by the genuine finite phase-box
volume. This proves source integrability, rather than assuming it or
cancelling a possibly zero epsilon scalar. The existing signed associated
functional then has the explicit bound with the absolute inverse radius
factor. All real epsilon, natural dimensions and closed-ball radii remain
allowed, including degenerate or empty support boxes.

The SAME original star/time Q is transported through the existing full-real
chart and actual map-seed source. No ambient AE bound, logarithmic-radius
simplification, sphere/flux variable, physical indicator, unrestricted Delta,
native cut composition or complete Proposition 9.1/6.2 claim is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualEmptyEndBound

open Classical MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- Pointwise bounded, literally supported original Q is integrable under
the ACTUAL unnormalized source. Its existing signed associated functional
is bounded by the original inverse prefactor and explicit closed-ball
volumes. No L1, source identity or positivity-of-epsilon premise is assumed. -/
theorem integrable_and_abs_associatedIntegral_le
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (edge : M.Edge) (only : ∀ other : M.Edge, other = edge)
    (empty : M.edgeForm edge = .emptyEnd) (zero : M.atomCount = 0)
    (epsilon B : ℝ) (center : Position d) (positionRadius velocityRadius : ℝ)
    (hB : 0 ≤ B)
    {Q : Definition73RealAssociatedVariables d M → ℝ} (hQ : Measurable Q)
    (bound : ∀ input, |Q input| ≤ B)
    (support : ∀ input, Q input ≠ 0 →
      (input.1 (⟨edge, (M.mem_starEdges edge).mpr (Or.inr (Or.inr empty))⟩ :
        Definition73StarEdge M)).1 ∈ Metric.closedBall center positionRadius ∧
      (input.1 (⟨edge, (M.mem_starEdges edge).mpr (Or.inr (Or.inr empty))⟩ :
        Definition73StarEdge M)).2 ∈ Metric.closedBall (0 : Velocity d) velocityRadius) :
    Integrable Q (schedule.definition73FullRegularAssociatedMeasure
      (ActualEmptyEndSource.isFull edge only empty) hpath presentations epsilon) ∧
      |schedule.definition73FullRegularAssociatedIntegral
        (ActualEmptyEndSource.isFull edge only empty) hpath presentations epsilon Q| ≤
        |(epsilon ^ (d - 1))⁻¹| *
          (B * ((volume : Measure (Position d))
              (Metric.closedBall center positionRadius)).toReal *
            ((volume : Measure (Velocity d))
              (Metric.closedBall (0 : Velocity d) velocityRadius)).toReal) := by
  let full := ActualEmptyEndSource.isFull edge only empty
  let mu := schedule.definition73FullRegularAssociatedMeasure
    (d := d) full hpath presentations epsilon
  let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
    (d := d) full
  let seed : PhasePoint d → Definition73AllEdgeRealAssociatedVariables d M :=
    fun phase => definition73BottomSeed (fun _ : M.BottomEnd => phase)
  let decode : PhasePoint d → Definition73RealAssociatedVariables d M :=
    fun phase => chart.symm (seed phase)
  let star : Definition73StarEdge M :=
    ⟨edge, (M.mem_starEdges edge).mpr (Or.inr (Or.inr empty))⟩
  let box : Set (PhasePoint d) :=
    Metric.closedBall center positionRadius ×ˢ
      Metric.closedBall (0 : Velocity d) velocityRadius
  have seedMeasurable : Measurable seed :=
    measurable_definition73BottomSeed.comp
      (measurable_pi_lambda _ (fun _ => measurable_id))
  have decodeMeasurable : Measurable decode :=
    chart.symm.measurable.comp seedMeasurable
  have sourceMap : mu = (volume : Measure (PhasePoint d)).map decode := by
    calc
      mu = (schedule.definition73ScheduledRegularJointMeasure
          (d := d) presentations epsilon).map chart.symm := by
        rw [← schedule.definition73FullRegularAssociatedMeasure_map_allEdge
          full hpath presentations epsilon]
        exact (MeasurableEquiv.map_symm_map chart).symm
      _ = _ := by
        rw [ActualEmptyEndSource.scheduledJointMeasure_eq_map_seed
          schedule presentations edge only empty zero epsilon,
          Measure.map_map chart.symm.measurable seedMeasurable]
        rfl
  have readback (phase : PhasePoint d) : (decode phase).1 star = phase := by
    change (definition73BottomSeed (fun _ : M.BottomEnd => phase)).1 edge = phase
    exact definition73BottomSeed_bottom (fun _ : M.BottomEnd => phase)
      ⟨edge, M.isBottomEnd_of_emptyEnd empty⟩
  have boxMeasurable : MeasurableSet box :=
    measurableSet_closedBall.prod measurableSet_closedBall
  have boxVolume : (volume : Measure (PhasePoint d)) box =
      (volume : Measure (Position d)) (Metric.closedBall center positionRadius) *
        (volume : Measure (Velocity d))
          (Metric.closedBall (0 : Velocity d) velocityRadius) := by
    change ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
      (Metric.closedBall center positionRadius ×ˢ
        Metric.closedBall (0 : Velocity d) velocityRadius) = _
    exact Measure.prod_prod _ _
  have pointwise (phase : PhasePoint d) :
      ENNReal.ofReal |Q (decode phase)| ≤
        box.indicator (fun _ => ENNReal.ofReal B) phase := by
    by_cases inside : phase ∈ box
    · rw [Set.indicator_of_mem inside]
      exact ENNReal.ofReal_le_ofReal (bound (decode phase))
    · have vanishes : Q (decode phase) = 0 := by
        by_contra nonzero
        have retained := support (decode phase) nonzero
        change ((decode phase).1 star).1 ∈ Metric.closedBall center positionRadius ∧
          ((decode phase).1 star).2 ∈
            Metric.closedBall (0 : Velocity d) velocityRadius at retained
        rw [readback phase] at retained
        exact inside retained
      rw [vanishes, abs_zero, ENNReal.ofReal_zero]
      exact bot_le
  have normBound : (∫⁻ input, ENNReal.ofReal |Q input| ∂mu) ≤
      ENNReal.ofReal B *
        (volume : Measure (Position d)) (Metric.closedBall center positionRadius) *
        (volume : Measure (Velocity d))
          (Metric.closedBall (0 : Velocity d) velocityRadius) := by
    calc
      _ = ∫⁻ phase : PhasePoint d, ENNReal.ofReal |Q (decode phase)| ∂volume := by
        rw [sourceMap, lintegral_map hQ.abs.ennreal_ofReal decodeMeasurable]
      _ ≤ ∫⁻ phase : PhasePoint d,
          box.indicator (fun _ => ENNReal.ofReal B) phase ∂volume :=
        lintegral_mono pointwise
      _ = _ := by
        rw [lintegral_indicator_const boxMeasurable, boxVolume, mul_assoc]
  have positionFinite : (volume : Measure (Position d))
      (Metric.closedBall center positionRadius) ≠ ∞ := measure_closedBall_lt_top.ne
  have velocityFinite : (volume : Measure (Velocity d))
      (Metric.closedBall (0 : Velocity d) velocityRadius) ≠ ∞ :=
    measure_closedBall_lt_top.ne
  have boundFinite : ENNReal.ofReal B *
      (volume : Measure (Position d)) (Metric.closedBall center positionRadius) *
      (volume : Measure (Velocity d))
        (Metric.closedBall (0 : Velocity d) velocityRadius) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top positionFinite) velocityFinite
  have finiteNorm : (∫⁻ input, ENNReal.ofReal |Q input| ∂mu) < ∞ :=
    normBound.trans_lt (lt_top_iff_ne_top.mpr boundFinite)
  have integrable : Integrable Q mu := by
    refine ⟨hQ.aestronglyMeasurable, (hasFiniteIntegral_iff_norm Q).mpr ?_⟩
    simpa only [Real.norm_eq_abs] using finiteNorm
  have realBound : (∫ input, |Q input| ∂mu) ≤
      B * ((volume : Measure (Position d))
          (Metric.closedBall center positionRadius)).toReal *
        ((volume : Measure (Velocity d))
          (Metric.closedBall (0 : Velocity d) velocityRadius)).toReal := by
    have converted := ENNReal.toReal_mono boundFinite normBound
    have normIntegral := ofReal_integral_eq_lintegral_ofReal integrable.abs
      (Filter.Eventually.of_forall (fun input => abs_nonneg (Q input)))
    rw [← normIntegral, ENNReal.toReal_ofReal
      (integral_nonneg (fun input => abs_nonneg (Q input))),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hB] at converted
    exact converted
  refine ⟨integrable, ?_⟩
  change |definition73AssociatedEpsilonFactor d M epsilon * (∫ input, Q input ∂mu)| ≤ _
  rw [abs_mul, ActualEmptyEndSource.associatedEpsilonFactor_eq_inv_pow
    edge only empty zero epsilon]
  exact mul_le_mul_of_nonneg_left
    (abs_integral_le_integral_abs.trans realBound) (abs_nonneg _)

end

end Boltzmann.Molecule.ActualEmptyEndBound
