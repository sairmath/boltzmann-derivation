module

public import Boltzmann.Molecule.Definition91ActualEmptyEndBound

/-!
# A near/far weighted bound on the actual single-empty-end source

Locked source: arXiv:2408.07818v3,
Proposition 9.2(3), equations (9.18)--(9.19), and its complete proof on
printed pages 77--78. This is the finite spatial-volume step, before any
logarithmic specialization or small-epsilon power comparison.

The weight is explicitly NEAR-CLOSED: it is one when the literal original
empty-star position has distance at most nearRadius from externalCenter,
and farWeight otherwise. No equivalence with the paper's overlapping
boundary cases is asserted. The near contribution is bounded by the whole
near ball, while the far contribution retains the original support box.

The original real test and actual regular source are unchanged. Their
exact map-seed identity, not a new source-law or support-volume premise,
supplies ordinary phase volume. Integrability is proved using the existing
pointwise empty-source theorem. The signed estimate retains the absolute
original inverse epsilon factor for every real epsilon and every natural
dimension. There is no ambient-AE transfer to a collision source, no
logarithmic corollary, and no complete Proposition 9.2 claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualEmptyWeightedBound

open Classical MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- An exact weighted phase-box majorant for the genuine single-empty-end
source, with source L1 and its existing signed associated-functional bound.
The external center is arbitrary; all displayed volumes are genuine
ordinary closed-ball volumes, not additional bound hypotheses. -/
theorem lintegral_integrable_and_abs_associatedIntegral_le
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (edge : M.Edge) (only : ∀ other : M.Edge, other = edge)
    (empty : M.edgeForm edge = .emptyEnd) (zero : M.atomCount = 0)
    (epsilon B : ℝ) (center : Position d) (positionRadius velocityRadius : ℝ)
    (externalCenter : Position d) (nearRadius farWeight : ℝ)
    (_hr : 0 ≤ nearRadius) (ha : 0 ≤ farWeight) (haOne : farWeight ≤ 1)
    (hB : 0 ≤ B)
    {Q : Definition73RealAssociatedVariables d M → ℝ} (hQ : Measurable Q)
    (bound : ∀ input, |Q input| ≤ B)
    (support : ∀ input, Q input ≠ 0 →
      (input.1 (⟨edge, (M.mem_starEdges edge).mpr (Or.inr (Or.inr empty))⟩ :
        Definition73StarEdge M)).1 ∈ Metric.closedBall center positionRadius ∧
      (input.1 (⟨edge, (M.mem_starEdges edge).mpr (Or.inr (Or.inr empty))⟩ :
        Definition73StarEdge M)).2 ∈ Metric.closedBall (0 : Velocity d) velocityRadius) :
    let star : Definition73StarEdge M :=
      ⟨edge, (M.mem_starEdges edge).mpr (Or.inr (Or.inr empty))⟩
    let W : Definition73RealAssociatedVariables d M → ℝ := fun input =>
      if ‖(input.1 star).1 - externalCenter‖ ≤ nearRadius then 1 else farWeight
    let mu := schedule.definition73FullRegularAssociatedMeasure
      (ActualEmptyEndSource.isFull edge only empty) hpath presentations epsilon
    let Vnear : ℝ≥0∞ := volume (Metric.closedBall externalCenter nearRadius)
    let Vx : ℝ≥0∞ := volume (Metric.closedBall center positionRadius)
    let Vv : ℝ≥0∞ := volume (Metric.closedBall (0 : Velocity d) velocityRadius)
    (∫⁻ input, ENNReal.ofReal |W input * Q input| ∂mu) ≤
        ENNReal.ofReal B * Vv * (Vnear + ENNReal.ofReal farWeight * Vx) ∧
      Integrable (fun input => W input * Q input) mu ∧
      |schedule.definition73FullRegularAssociatedIntegral
        (ActualEmptyEndSource.isFull edge only empty) hpath presentations epsilon
        (fun input => W input * Q input)| ≤
        |(epsilon ^ (d - 1))⁻¹| *
          (B * Vv.toReal * (Vnear.toReal + farWeight * Vx.toReal)) := by
  let full := ActualEmptyEndSource.isFull edge only empty
  let mu := schedule.definition73FullRegularAssociatedMeasure
    (d := d) full hpath presentations epsilon
  let star : Definition73StarEdge M :=
    ⟨edge, (M.mem_starEdges edge).mpr (Or.inr (Or.inr empty))⟩
  let W : Definition73RealAssociatedVariables d M → ℝ := fun input =>
    if ‖(input.1 star).1 - externalCenter‖ ≤ nearRadius then 1 else farWeight
  let weighted : Definition73RealAssociatedVariables d M → ℝ := fun input => W input * Q input
  have phaseMeasurable : Measurable
      (fun input : Definition73RealAssociatedVariables d M => input.1 star) :=
    (measurable_pi_apply star).comp measurable_fst
  have weightMeasurable : Measurable W :=
    Measurable.ite
      (measurableSet_le ((phaseMeasurable.fst.sub measurable_const).norm) measurable_const)
      measurable_const measurable_const
  have weightedMeasurable : Measurable weighted := weightMeasurable.mul hQ
  have weightNonnegative (input : Definition73RealAssociatedVariables d M) : 0 ≤ W input := by
    dsimp only [W]
    split_ifs
    · exact zero_le_one
    · exact ha
  have weightLeOne (input : Definition73RealAssociatedVariables d M) : W input ≤ 1 := by
    dsimp only [W]
    split_ifs
    · exact le_rfl
    · exact haOne
  have weightedBound (input : Definition73RealAssociatedVariables d M) :
      |weighted input| ≤ B := by
    rw [show weighted input = W input * Q input from rfl, abs_mul,
      abs_of_nonneg (weightNonnegative input)]
    calc
      W input * |Q input| ≤ W input * B :=
        mul_le_mul_of_nonneg_left (bound input) (weightNonnegative input)
      _ ≤ 1 * B := mul_le_mul_of_nonneg_right (weightLeOne input) hB
      _ = B := one_mul B
  have weightedSupport (input : Definition73RealAssociatedVariables d M)
      (nonzero : weighted input ≠ 0) :
      (input.1 star).1 ∈ Metric.closedBall center positionRadius ∧
        (input.1 star).2 ∈ Metric.closedBall (0 : Velocity d) velocityRadius := by
    apply support input
    intro vanishes
    apply nonzero
    simp only [weighted, vanishes, mul_zero]
  have actualIntegrable : Integrable weighted mu :=
    (ActualEmptyEndBound.integrable_and_abs_associatedIntegral_le
      schedule hpath presentations edge only empty zero epsilon B center
      positionRadius velocityRadius hB weightedMeasurable weightedBound weightedSupport).1
  let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
  let seed : PhasePoint d → Definition73AllEdgeRealAssociatedVariables d M :=
    fun phase => definition73BottomSeed (fun _ : M.BottomEnd => phase)
  let decode : PhasePoint d → Definition73RealAssociatedVariables d M :=
    fun phase => chart.symm (seed phase)
  have seedMeasurable : Measurable seed :=
    measurable_definition73BottomSeed.comp
      (Measurable.of_eval (fun _ => measurable_id))
  have decodeMeasurable : Measurable decode := chart.symm.measurable.comp seedMeasurable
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
  let near : Set (Position d) := Metric.closedBall externalCenter nearRadius
  let positions : Set (Position d) := Metric.closedBall center positionRadius
  let velocities : Set (Velocity d) := Metric.closedBall 0 velocityRadius
  let nearBox : Set (PhasePoint d) := near ×ˢ velocities
  let supportBox : Set (PhasePoint d) := positions ×ˢ velocities
  have nearBoxMeasurable : MeasurableSet nearBox :=
    measurableSet_closedBall.prod measurableSet_closedBall
  have supportBoxMeasurable : MeasurableSet supportBox :=
    measurableSet_closedBall.prod measurableSet_closedBall
  let majorant : PhasePoint d → ℝ≥0∞ := fun phase =>
    nearBox.indicator (fun _ => ENNReal.ofReal B) phase +
      supportBox.indicator (fun _ => ENNReal.ofReal (farWeight * B)) phase
  have pointwise (phase : PhasePoint d) :
      ENNReal.ofReal |weighted (decode phase)| ≤ majorant phase := by
    by_cases vanishes : Q (decode phase) = 0
    · simp only [weighted, vanishes, mul_zero, abs_zero, ENNReal.ofReal_zero]
      exact bot_le
    · have supported := support (decode phase) vanishes
      change ((decode phase).1 star).1 ∈ positions ∧
        ((decode phase).1 star).2 ∈ velocities at supported
      rw [readback] at supported
      by_cases close : phase.1 ∈ near
      · have closeNorm : ‖phase.1 - externalCenter‖ ≤ nearRadius := by
          simpa only [near, Metric.mem_closedBall, dist_eq_norm] using close
        have weightedRead : weighted (decode phase) = Q (decode phase) := by
          simp only [weighted, W, readback, ite_eq_left closeNorm, one_mul]
        have insideNear : phase ∈ nearBox := ⟨close, supported.2⟩
        have insideSupport : phase ∈ supportBox := supported
        rw [weightedRead]
        change ENNReal.ofReal |Q (decode phase)| ≤
          nearBox.indicator (fun _ => ENNReal.ofReal B) phase +
            supportBox.indicator (fun _ => ENNReal.ofReal (farWeight * B)) phase
        rw [Set.indicator_of_mem insideNear, Set.indicator_of_mem insideSupport]
        exact (ENNReal.ofReal_le_ofReal (bound (decode phase))).trans
          (le_add_of_nonneg_right (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal (farWeight * B) from bot_le))
      · have farNorm : ¬‖phase.1 - externalCenter‖ ≤ nearRadius := by
          simpa only [near, Metric.mem_closedBall, dist_eq_norm] using close
        have weightedRead : weighted (decode phase) = farWeight * Q (decode phase) := by
          simp only [weighted, W, readback, ite_eq_right farNorm]
        have outsideNear : phase ∉ nearBox := fun inside => close inside.1
        have insideSupport : phase ∈ supportBox := supported
        rw [weightedRead, abs_mul, abs_of_nonneg ha]
        change ENNReal.ofReal (farWeight * |Q (decode phase)|) ≤
          nearBox.indicator (fun _ => ENNReal.ofReal B) phase +
            supportBox.indicator (fun _ => ENNReal.ofReal (farWeight * B)) phase
        rw [Set.indicator_of_notMem outsideNear, Set.indicator_of_mem insideSupport, zero_add]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (bound (decode phase)) ha)
  let Vnear : ℝ≥0∞ := volume near
  let Vx : ℝ≥0∞ := volume positions
  let Vv : ℝ≥0∞ := volume velocities
  let K : ℝ≥0∞ := ENNReal.ofReal B * Vv * (Vnear + ENNReal.ofReal farWeight * Vx)
  have volumeBox (s : Set (Position d)) :
      (volume : Measure (PhasePoint d)) (s ×ˢ velocities) = volume s * Vv := by
    change ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
      (s ×ˢ velocities) = _
    exact Measure.prod_prod _ _
  have majorantIntegral : (∫⁻ phase : PhasePoint d, majorant phase ∂volume) = K := by
    have measurableNear : Measurable (nearBox.indicator (fun _ => ENNReal.ofReal B)) :=
      measurable_const.indicator nearBoxMeasurable
    dsimp only [majorant]
    rw [lintegral_add_left measurableNear,
      lintegral_indicator_const nearBoxMeasurable,
      lintegral_indicator_const supportBoxMeasurable]
    change ENNReal.ofReal B * volume (near ×ˢ velocities) +
      ENNReal.ofReal (farWeight * B) * volume (positions ×ˢ velocities) = K
    rw [volumeBox near, volumeBox positions, ENNReal.ofReal_mul ha]
    dsimp only [K, Vnear, Vx]
    rw [mul_add]
    ac_rfl
  have normBound : (∫⁻ input, ENNReal.ofReal |weighted input| ∂mu) ≤ K := by
    calc
      _ = ∫⁻ phase : PhasePoint d, ENNReal.ofReal |weighted (decode phase)| ∂volume := by
        rw [sourceMap, lintegral_map weightedMeasurable.abs.ennreal_ofReal decodeMeasurable]
      _ ≤ ∫⁻ phase : PhasePoint d, majorant phase ∂volume := lintegral_mono pointwise
      _ = K := majorantIntegral
  have nearFinite : Vnear ≠ ∞ := measure_closedBall_lt_top.ne
  have positionsFinite : Vx ≠ ∞ := measure_closedBall_lt_top.ne
  have velocitiesFinite : Vv ≠ ∞ := measure_closedBall_lt_top.ne
  have farFinite : ENNReal.ofReal farWeight * Vx ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top positionsFinite
  have Kfinite : K ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top velocitiesFinite)
      (ENNReal.add_ne_top.mpr ⟨nearFinite, farFinite⟩)
  have realBound : |∫ input, weighted input ∂mu| ≤
      B * Vv.toReal * (Vnear.toReal + farWeight * Vx.toReal) := by
    calc
      _ ≤ (∫⁻ input, ENNReal.ofReal |weighted input| ∂mu).toReal := by
        simpa only [Real.norm_eq_abs] using (norm_integral_le_lintegral_norm (μ := mu) weighted)
      _ ≤ K.toReal := ENNReal.toReal_mono Kfinite normBound
      _ = _ := by
        simp only [K, ENNReal.toReal_mul, ENNReal.toReal_add nearFinite farFinite,
          ENNReal.toReal_ofReal hB, ENNReal.toReal_ofReal ha]
  refine ⟨normBound, actualIntegrable, ?_⟩
  change |definition73AssociatedEpsilonFactor d M epsilon * (∫ input, weighted input ∂mu)| ≤ _
  rw [abs_mul, ActualEmptyEndSource.associatedEpsilonFactor_eq_inv_pow
    edge only empty zero epsilon]
  exact mul_le_mul_of_nonneg_left realBound (abs_nonneg _)

end

end Boltzmann.Molecule.ActualEmptyWeightedBound
