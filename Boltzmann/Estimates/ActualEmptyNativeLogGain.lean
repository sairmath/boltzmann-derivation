module

public import Boltzmann.Estimates.ActualEmptyNativeBoxWeight
public import Boltzmann.Estimates.ActualEmptyWeightedLogGain
public import Boltzmann.Estimates.Proposition325ExactRootFiberMainEstimateContextBoundary
public import Boltzmann.Molecule.Definition73FullRegularAssociatedIntegral
public import Boltzmann.Molecule.InitialLinkFactor

/-!
# One actual empty native box gains the original initial-link exponent

The SAME current-context epsilon, literal unique empty edge, own source,
position/velocity box and external center are retained. The original
epsilon-radius near-closed weight is bounded by the P9.2(3) weight with
radius epsilon^(1-upsilon). The existing public logarithmic source bound
supplies integrability; its nonnegative original integral is transported
through the proved full-real chart to the native lower integral.

No volume-sum bound is inferred backwards from an integral estimate.
No generic ball-volume/log-absorption proof, source identity premise,
finite continuation, joint factorization or independent per-empty gain
is added. Verification evidence is recorded in the accompanying source map.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualEmptyNativeLogGain

open Classical MeasureTheory Boltzmann.Molecule
open ActualNativeFreeSpine
open scoped ENNReal

noncomputable section

/-- The literal native empty box with the original epsilon-radius link
majorant gains epsilon^initialLinkUpsilon at the dimension-only threshold.
The actual radii need only be bounded by the displayed real log powers. -/
theorem normalized_actualSource_initialLink_box_log_gain
    {d : ℕ} (ctx : MainEstimateCommonContext d)
    (data : MoleculeData) (wf : data.WellFormed)
    (edge : data.incidence.Edge) (only : ∀ other : data.incidence.Edge, other = edge)
    (empty : data.incidence.edgeForm edge = .emptyEnd)
    (zero : data.incidence.atomCount = 0) (hd : 0 < d)
    (hsmall : ctx.parameters.epsilon ≤ Real.exp
      (-(max 1 (2 * (euclideanBallVolumeConstant d).toReal ^ 2))))
    (Cx Cv : ℝ) (hCx : 0 ≤ Cx)
    (center : Position d) (positionRadius velocityRadius : ℝ)
    (positionRadiusBound : positionRadius ≤ |Real.log ctx.parameters.epsilon| ^ Cx)
    (velocityRadiusBound : velocityRadius ≤ |Real.log ctx.parameters.epsilon| ^ Cv)
    (externalCenter : Position d) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence
        ctx.parameters.epsilon) *
      (∫⁻ state, ({state : Definition73AllEdgeRealAssociatedVariables d data.incidence |
          ‖(state.1 edge).1 - center‖ ≤ positionRadius ∧
            ‖(state.1 edge).2‖ ≤ velocityRadius}).indicator
        (fun output => ENNReal.ofReal
          (if ‖(output.1 edge).1 - externalCenter‖ ≤ ctx.parameters.epsilon
            then 1 else initialLinkFarFactor d ctx.parameters.epsilon)) state
        ∂actualSource data wf d ctx.parameters.epsilon) ≤
      ENNReal.ofReal ((ctx.parameters.epsilon ^ (d - 1))⁻¹ *
        ctx.parameters.epsilon ^ initialLinkUpsilon d *
        |Real.log ctx.parameters.epsilon| ^ ((d : ℝ) * (Cx + Cv) + 1)) := by
  let epsilon := ctx.parameters.epsilon
  let u := initialLinkUpsilon d
  have he : 0 < epsilon := ctx.parameters.epsilon_positive
  have heOne : epsilon ≤ 1 := ctx.parameters.epsilon_lt_one.le
  have upper : u ≤ (1 / 3 : ℝ) := by
    calc
      u = (3 : ℝ) ^ (-(d : ℤ) - 1) := rfl
      _ ≤ (3 : ℝ) ^ (-1 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = (1 / 3 : ℝ) := by norm_num
  have hu : 0 < u ∧ u < 1 / 2 :=
    ⟨initialLinkUpsilon_pos d, by linarith⟩
  have farNonnegative : 0 ≤ epsilon ^ u := Real.rpow_nonneg he.le u
  have farLeOne : epsilon ^ u ≤ 1 := Real.rpow_le_one he.le heOne hu.1.le
  have radiusEnlargement : epsilon ≤ epsilon ^ (1 - u) := by
    calc
      epsilon = epsilon ^ (1 : ℝ) := (Real.rpow_one epsilon).symm
      _ ≤ epsilon ^ (1 - u) :=
        Real.rpow_le_rpow_of_exponent_ge he heOne (by linarith [hu.1])
  let full := ActualEmptyEndSource.isFull edge only empty
  let star : Definition73StarEdge data.incidence :=
    ⟨edge, (data.incidence.mem_starEdges edge).mpr (Or.inr (Or.inr empty))⟩
  let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
  let box : Set (Definition73RealAssociatedVariables d data.incidence) :=
    {input | (input.1 star).1 ∈ Metric.closedBall center positionRadius ∧
      (input.1 star).2 ∈ Metric.closedBall (0 : Velocity d) velocityRadius}
  let Q : Definition73RealAssociatedVariables d data.incidence → ℝ :=
    box.indicator (fun _ => 1)
  let W : Definition73RealAssociatedVariables d data.incidence → ℝ := fun input =>
    if ‖(input.1 star).1 - externalCenter‖ ≤ epsilon ^ (1 - u)
      then 1 else epsilon ^ u
  have phaseMeasurable : Measurable
      (fun input : Definition73RealAssociatedVariables d data.incidence => input.1 star) :=
    (measurable_pi_apply star).comp measurable_fst
  have boxMeasurable : MeasurableSet box :=
    (measurableSet_closedBall.preimage phaseMeasurable.fst).inter
      (measurableSet_closedBall.preimage phaseMeasurable.snd)
  have hQ : Measurable Q := measurable_const.indicator boxMeasurable
  have bounded (input : Definition73RealAssociatedVariables d data.incidence) :
      |Q input| ≤ 1 := by
    by_cases inside : input ∈ box
    · rw [show Q input = 1 from Set.indicator_of_mem inside _]
      norm_num
    · rw [show Q input = 0 from Set.indicator_of_notMem inside _]
      norm_num
  have qNonnegative (input : Definition73RealAssociatedVariables d data.incidence) :
      0 ≤ Q input := by
    by_cases inside : input ∈ box
    · rw [show Q input = 1 from Set.indicator_of_mem inside _]
      exact zero_le_one
    · simpa only [show Q input = 0 from Set.indicator_of_notMem inside _] using
        (le_refl (0 : ℝ))
  have supported (input : Definition73RealAssociatedVariables d data.incidence)
      (nonzero : Q input ≠ 0) (other : Definition73StarEdge data.incidence) :
      ‖(input.1 other).1 - center‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(input.1 other).2‖ ≤ |Real.log epsilon| ^ Cv := by
    have inside : input ∈ box := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside _)
    have same : other = star := Subtype.ext (only other.1)
    subst other
    have position : ‖(input.1 star).1 - center‖ ≤ positionRadius := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using inside.1
    have velocity : ‖(input.1 star).2‖ ≤ velocityRadius := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using inside.2
    exact ⟨position.trans positionRadiusBound, velocity.trans velocityRadiusBound⟩
  have weightNonnegative (input : Definition73RealAssociatedVariables d data.incidence) :
      0 ≤ W input := by
    dsimp only [W]
    split_ifs
    · exact zero_le_one
    · exact farNonnegative
  have weightMeasurable : Measurable W :=
    Measurable.ite
      (measurableSet_le ((phaseMeasurable.fst.sub measurable_const).norm) measurable_const)
      measurable_const measurable_const
  let mu := (canonicalSchedule wf).definition73FullRegularAssociatedMeasure
    (d := d) full wf.linePathWellFormed (canonicalFamily wf) epsilon
  have logResult := ActualEmptyWeightedLogGain.integrable_and_abs_associatedIntegral_le_log_gain
    hd (canonicalSchedule wf) wf.linePathWellFormed (canonicalFamily wf)
    edge only empty zero he hsmall u hu Cx Cv hCx (fun _ => center) externalCenter
    Q hQ 1 zero_le_one bounded supported
  have integrable : Integrable (fun input => W input * Q input) mu := logResult.1
  have weightedNonnegative (input : Definition73RealAssociatedVariables d data.incidence) :
      0 ≤ W input * Q input := mul_nonneg (weightNonnegative input) (qNonnegative input)
  have associatedNonnegative : 0 ≤
      (canonicalSchedule wf).definition73FullRegularAssociatedIntegral
        full wf.linePathWellFormed (canonicalFamily wf) epsilon
        (fun input => W input * Q input) := by
    change 0 ≤ definition73AssociatedEpsilonFactor d data.incidence epsilon *
      ∫ input, W input * Q input ∂mu
    exact mul_nonneg (le_of_lt (zpow_pos he _)) (integral_nonneg weightedNonnegative)
  let majorant : Definition73RealAssociatedVariables d data.incidence → ℝ≥0∞ :=
    fun input => ENNReal.ofReal (W input * Q input)
  have majorantMeasurable : Measurable majorant :=
    (weightMeasurable.mul hQ).ennreal_ofReal
  have lowerBound :
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
          (∫⁻ input, majorant input ∂mu) ≤
        ENNReal.ofReal ((epsilon ^ (d - 1))⁻¹ * epsilon ^ u *
          |Real.log epsilon| ^ ((d : ℝ) * (Cx + Cv) + 1)) := by
    have signed : |(canonicalSchedule wf).definition73FullRegularAssociatedIntegral
        full wf.linePathWellFormed (canonicalFamily wf) epsilon
        (fun input => W input * Q input)| ≤
      (epsilon ^ (d - 1))⁻¹ * epsilon ^ u * 1 *
        |Real.log epsilon| ^ ((d : ℝ) * (Cx + Cv) + 1) := logResult.2
    rw [abs_of_nonneg associatedNonnegative, mul_one] at signed
    have bridge := (canonicalSchedule wf).ofReal_definition73FullRegularAssociatedIntegral
      full wf.linePathWellFormed (canonicalFamily wf) he integrable
      (Filter.Eventually.of_forall weightedNonnegative)
    change (canonicalSchedule wf).definition73FullRegularAssociatedLIntegral
      full wf.linePathWellFormed (canonicalFamily wf) epsilon majorant ≤ _
    rw [← bridge]
    exact ENNReal.ofReal_le_ofReal signed
  let whole : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
    {state | ‖(state.1 edge).1 - center‖ ≤ positionRadius ∧
      ‖(state.1 edge).2‖ ≤ velocityRadius}
  let near : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞ :=
    fun state => ENNReal.ofReal
      (if ‖(state.1 edge).1 - externalCenter‖ ≤ epsilon
        then 1 else initialLinkFarFactor d epsilon)
  have pointwise (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
      whole.indicator near state ≤ majorant (chart.symm state) := by
    by_cases member : state ∈ whole
    · have boxMember : chart.symm state ∈ box := by
        change (state.1 edge).1 ∈ Metric.closedBall center positionRadius ∧
          (state.1 edge).2 ∈ Metric.closedBall (0 : Velocity d) velocityRadius
        change ‖(state.1 edge).1 - center‖ ≤ positionRadius ∧
          ‖(state.1 edge).2‖ ≤ velocityRadius at member
        simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using member
      rw [Set.indicator_of_mem member]
      change near state ≤ ENNReal.ofReal (W (chart.symm state) * Q (chart.symm state))
      rw [show Q (chart.symm state) = 1 from Set.indicator_of_mem boxMember _, mul_one]
      apply ENNReal.ofReal_le_ofReal
      change (if ‖(state.1 edge).1 - externalCenter‖ ≤ epsilon then 1 else epsilon ^ u) ≤
        (if ‖(state.1 edge).1 - externalCenter‖ ≤ epsilon ^ (1 - u)
          then 1 else epsilon ^ u)
      by_cases close : ‖(state.1 edge).1 - externalCenter‖ ≤ epsilon
      · simp only [ite_eq_left close, ite_eq_left (close.trans radiusEnlargement), le_refl]
      · rw [ite_eq_right close]
        split_ifs
        · exact farLeOne
        · exact le_rfl
    · rw [Set.indicator_of_notMem member]
      exact bot_le
  have sourceMap : mu.map chart = actualSource data wf d epsilon :=
    (canonicalSchedule wf).definition73FullRegularAssociatedMeasure_map_allEdge
      full wf.linePathWellFormed (canonicalFamily wf) epsilon
  have rawBound :
      (∫⁻ state, whole.indicator near state ∂actualSource data wf d epsilon) ≤
        ∫⁻ input, majorant input ∂mu := by
    calc
      _ ≤ ∫⁻ state, majorant (chart.symm state) ∂actualSource data wf d epsilon :=
        lintegral_mono pointwise
      _ = _ := by
        rw [← sourceMap]
        simpa only [Function.comp_apply, MeasurableEquiv.symm_apply_apply] using
          (lintegral_map (μ := mu) (majorantMeasurable.comp chart.symm.measurable)
            chart.measurable)
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
      (∫⁻ state, whole.indicator near state ∂actualSource data wf d epsilon) ≤ _
  exact (mul_le_mul_right rawBound _).trans lowerBound

end

end Boltzmann.Estimates.ActualEmptyNativeLogGain
