module

public import Boltzmann.Molecule.Definition93ActualIncomingScaledHighSpeedWeightedSource
public import Boltzmann.Molecule.Definition93ActualIncomingHalfAxisWeightedSource
public import Boltzmann.Molecule.Definition93ActualSmallAxisIncomingSourceGain
public import Boltzmann.HardSphere.SmallSpeedPowerCoefficient

/-!
# The original clock alternative covers every incoming contact branch

Locked arXiv:2408.07818v3,
Proposition 9.3(1), complete printed pages 78--79, (9.22)--(9.29).

The original N-domain witness, literal clock alternative and second
incoming contact are the only geometric support premises, besides the
original incoming velocity ball. No axis or relative-speed case is an
input. The supplied fixed first phase determines a global speed split.
For its low-speed branch, the actual fixed-bottom AE readback supplies a
measurable full-phase equality cutoff, followed by the measurable half-axis
partition. The two cutoffs sum to the SAME Q under the SAME retained source.

The high-speed and half-axis lower-norm estimates have explicit finite
coefficients; positivity of the original epsilon factor gives genuine raw
L1 and signed bounds. The small-axis estimate supplies the remaining branch.
The final conservative sum retains every native sphere, velocity-volume,
fixed-velocity and original-layer coefficient, with exact time width tau.
Both original C/O kinds and every fixed tuple are retained.

No ambient-AE restriction, measurable contact projection, chosen original
clock map, assumed branch estimate, L1 or source identity is used. The
explicit original second-clock witness and native mixed-fixed cut (9.26)
reconstruction remain separate; this is not complete Proposition 9.3.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualIncomingOriginalAlternativeSourceGain

open Classical MeasureTheory
open RetainedFixedBottomDisintegration
open scoped ENNReal

noncomputable section

private theorem integrable_and_abs_mul_integral_le
    {X : Type*} [MeasurableSpace X] (mu : Measure X)
    (Q : X → ℝ) (hQ : Measurable Q) (factor : ℝ) (positive : 0 < factor)
    (K : ℝ≥0∞) (finite : K ≠ ∞)
    (bound : ENNReal.ofReal factor * (∫⁻ state, ENNReal.ofReal |Q state| ∂mu) ≤ K) :
    Integrable Q mu ∧ |factor * ∫ state, Q state ∂mu| ≤ K.toReal := by
  have normalized_finite := lt_of_le_of_lt bound (lt_top_iff_ne_top.mpr finite)
  have raw_finite : (∫⁻ state, ENNReal.ofReal |Q state| ∂mu) < ∞ :=
    ENNReal.lt_top_of_mul_ne_top_right normalized_finite.ne
      (ENNReal.ofReal_ne_zero_iff.mpr positive)
  have integrable : Integrable Q mu := by
    refine ⟨hQ.aestronglyMeasurable, (hasFiniteIntegral_iff_norm Q).mpr ?_⟩
    simpa only [Real.norm_eq_abs] using raw_finite
  refine ⟨integrable, ?_⟩
  calc
    _ ≤ (ENNReal.ofReal factor * (∫⁻ state, ENNReal.ofReal |Q state| ∂mu)).toReal := by
      rw [abs_mul, abs_of_pos positive, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal positive.le]
      apply mul_le_mul_of_nonneg_left _ positive.le
      simpa only [Real.norm_eq_abs] using (norm_integral_le_lintegral_norm (μ := mu) Q)
    _ ≤ K.toReal := ENNReal.toReal_mono finite bound

/-- The original (9.22) witness gives raw integrability and an explicit
incoming-contact gain without any supplied axis or speed-case hypothesis. -/
theorem integrable_and_abs_normalizedIntegral_le_original_alternative_incoming
    {M N : RawIncidence} {d : ℕ} (hd2 : 2 ≤ d)
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0)
    (layers : LayerData N) (tau : PositiveLayerWidth) (first second : N.Atom)
    {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 3)
    (fixed : FixedBottomPhase d M) (z₇ : PhasePoint d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B R : ℝ) (hB : 0 ≤ B) (hR : 0 ≤ R) (bound : ∀ state, |Q state| ≤ B)
    (support :
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      let presentation := presentations atom
      ∀ state, Q state ≠ 0 →
        let z₁ := state.1 (presentation.bottomEdgeAtSlot 0)
        let z₂ := state.1 (presentation.bottomEdgeAtSlot 1)
        ‖z₂.2‖ ≤ R ∧
        ∃ times : Definition73RealAtomTimes N,
          times ∈ definition73RealAssociatedTimeDomain layers tau ∧
          times first = state.2 atom ∧
          (epsilon ^ (1 - upsilon) ≤ max ‖z₁.1 - z₇.1‖ ‖z₁.2 - z₇.2‖ ∨
            epsilon ^ upsilon ≤ |times first - times second|) ∧
          ‖z₂.1 - z₇.1 + times second • (z₂.2 - z₇.2)‖ ≤ epsilon) :
    let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
    let firstEdge : FixedBottomEdge M :=
      ⟨⟨(presentations atom).bottomEdgeAtSlot 0,
        (bottom_shape _).mpr (Or.inl rfl)⟩, (fixed_shape _).mpr rfl⟩
    let z₁ := fixed firstEdge
    let T : ℝ := max 1 (layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)
    let kappa : ℝ := 2 * max 1 T
    let sigma : ℝ≥0∞ := HardSphere.collisionSphereMeasure d Set.univ
    let V : ℝ≥0∞ := volume (Metric.closedBall (0 : Velocity d) R)
    let C : ℝ≥0∞ := 4 * ENNReal.ofReal (R + ‖z₇.2‖) *
      ENNReal.ofReal (2 * R) ^ (d - 1)
    let L : ℝ := 1 + |Real.log epsilon| / Real.log 2
    let c : ℝ≥0∞ := ENNReal.ofReal (‖z₁.2‖ + R) * ENNReal.ofReal B
    let Khigh : ℝ≥0∞ := c *
      (2 * ENNReal.ofReal kappa * V + 4 * ENNReal.ofReal L * ENNReal.ofReal kappa * C +
        C * ENNReal.ofReal (tau.1 : ℝ)) * sigma
    let Khalf : ℝ≥0∞ := c *
      ENNReal.ofReal ((2 * R) * (8 * (R + ‖z₇.2‖)) ^ (d - 1)) *
      ENNReal.ofReal (tau.1 : ℝ) * sigma
    let Ksmall : ℝ := B * (3 + T) * (tau.1 : ℝ) * sigma.toReal *
      (volume (Metric.closedBall (0 : Velocity d) (3 + T))).toReal
    Integrable Q (retainedFixedBottomKernel schedule presentations epsilon fixed) ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
          ∫ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed| ≤
        epsilon ^ upsilon * (Khigh.toReal + Khalf.toReal + Ksmall) := by
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let presentation := presentations atom
  let firstEdge : FixedBottomEdge M :=
    ⟨⟨presentation.bottomEdgeAtSlot 0,
      (bottom_shape _).mpr (Or.inl rfl)⟩, (fixed_shape _).mpr rfl⟩
  let z₁ := fixed firstEdge
  let T : ℝ := max 1 (layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)
  let kappa : ℝ := 2 * max 1 T
  let sigma : ℝ≥0∞ := HardSphere.collisionSphereMeasure d Set.univ
  let V : ℝ≥0∞ := volume (Metric.closedBall (0 : Velocity d) R)
  let C : ℝ≥0∞ := 4 * ENNReal.ofReal (R + ‖z₇.2‖) *
    ENNReal.ofReal (2 * R) ^ (d - 1)
  let L : ℝ := 1 + |Real.log epsilon| / Real.log 2
  let c : ℝ≥0∞ := ENNReal.ofReal (‖z₁.2‖ + R) * ENNReal.ofReal B
  let core : ℝ≥0∞ := 2 * ENNReal.ofReal kappa * V +
    4 * ENNReal.ofReal L * ENNReal.ofReal kappa * C + C * ENNReal.ofReal (tau.1 : ℝ)
  let Khigh : ℝ≥0∞ := c * core * sigma
  let half : ℝ := (2 * R) * (8 * (R + ‖z₇.2‖)) ^ (d - 1)
  let Khalf : ℝ≥0∞ := c * ENNReal.ofReal half * ENNReal.ofReal (tau.1 : ℝ) * sigma
  let Ksmall : ℝ := B * (3 + T) * (tau.1 : ℝ) * sigma.toReal *
    (volume (Metric.closedBall (0 : Velocity d) (3 + T))).toReal
  let lower := definition75AtomLayerLowerTime layers tau first
  let upper := definition75AtomLayerUpperTime layers tau first
  let mu := retainedFixedBottomKernel schedule presentations epsilon fixed
  let factor := definition73AssociatedEpsilonFactor d M epsilon
  let gain : ℝ≥0∞ := ENNReal.ofReal (epsilon ^ upsilon)
  have gain_nonnegative : 0 ≤ epsilon ^ upsilon := (Real.rpow_pos_of_pos he _).le
  have gain_real : gain.toReal = epsilon ^ upsilon := ENNReal.toReal_ofReal gain_nonnegative
  have factor_positive : 0 < factor := zpow_pos he _
  have hT : 0 ≤ T := mul_nonneg
    (le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _)) (NNReal.coe_nonneg tau.1)
  have hkappa : 0 < kappa := mul_pos (by norm_num)
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left _ _))
  have upsilon_one : 0 < upsilon ∧ upsilon < 1 :=
    ⟨hupsilon.1, hupsilon.2.trans (by norm_num)⟩
  have small_nonnegative : 0 ≤ Ksmall := by dsimp only [Ksmall]; positivity
  have sigma_finite : sigma ≠ ∞ := measure_ne_top _ _
  have V_finite : V ≠ ∞ := measure_closedBall_lt_top.ne
  have c_finite : c ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have C_finite : C ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have core_finite : core ≠ ∞ := by
    apply ENNReal.add_ne_top.mpr
    constructor
    · apply ENNReal.add_ne_top.mpr
      exact ⟨ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) V_finite,
        ENNReal.mul_ne_top
          (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
            ENNReal.ofReal_ne_top) C_finite⟩
    · exact ENNReal.mul_ne_top C_finite ENNReal.ofReal_ne_top
  have high_finite : Khigh ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top c_finite core_finite) sigma_finite
  have half_finite : Khalf ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top c_finite ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top) sigma_finite
  have interval_width : upper - lower = (tau.1 : ℝ) := by
    dsimp only [lower, upper, definition75AtomLayerLowerTime, definition75AtomLayerUpperTime]
    ring
  have interval_volume : volume (Set.Icc lower upper) = ENNReal.ofReal (tau.1 : ℝ) := by
    rw [Real.volume_Icc, interval_width]
  have common_support (state : Definition73AllEdgeRealAssociatedVariables d M)
      (nonzero : Q state ≠ 0) :
      state.2 atom ∈ Set.Icc lower upper ∧
        ‖(state.1 (presentation.bottomEdgeAtSlot 1)).2‖ ≤ R ∧
        ∃ t₂ : ℝ, ‖(state.1 (presentation.bottomEdgeAtSlot 1)).1 - z₇.1 +
          t₂ • ((state.1 (presentation.bottomEdgeAtSlot 1)).2 - z₇.2)‖ ≤ epsilon := by
    obtain ⟨speed, times, domain, clock, _, contact⟩ := support state nonzero
    have window := (mem_definition73RealAssociatedTimeDomain_iff.mp domain).1 first
    refine ⟨?_, speed, times second, contact⟩
    change times first = state.2 atom at clock
    rw [← clock]
    exact ⟨window.1.le, window.2.le⟩
  by_cases speed_high : epsilon ^ (1 - upsilon) ≤ kappa * ‖z₁.2 - z₇.2‖
  · have actual_bound :=
      ActualIncomingScaledHighSpeedWeightedSource.lintegral_retainedFixedBottomKernel_incoming_high_speed_le
        hd2 schedule hpath presentations one bottom_shape fixed_shape he heOne
        upsilon upsilon_one kappa hkappa fixed z₇ (fun state => ENNReal.ofReal |Q state|)
        hQ.abs.ennreal_ofReal B lower upper R hB hR speed_high
        (fun state => ENNReal.ofReal_le_ofReal (bound state))
        (fun state nonzero => by
          apply common_support state
          intro zero
          exact nonzero (by simp only [zero, abs_zero, ENNReal.ofReal_zero]))
    rw [interval_volume] at actual_bound
    have normalized_bound :
        ENNReal.ofReal factor * (∫⁻ state, ENNReal.ofReal |Q state| ∂mu) ≤ gain * Khigh := by
      calc
        _ ≤ c * (gain * core) * sigma := actual_bound
        _ = _ := by dsimp only [Khigh]; ac_rfl
    have converted := integrable_and_abs_mul_integral_le mu Q hQ factor factor_positive
      (gain * Khigh) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top high_finite) normalized_bound
    have signed := converted.2
    rw [ENNReal.toReal_mul, gain_real] at signed
    refine ⟨converted.1, signed.trans ?_⟩
    apply mul_le_mul_of_nonneg_left _ gain_nonnegative
    have half_nonnegative : 0 ≤ Khalf.toReal := ENNReal.toReal_nonneg
    linarith
  · let equalFirst : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
      {state | state.1 (presentation.bottomEdgeAtSlot 0) = z₁}
    have equalFirst_measurable : MeasurableSet equalFirst :=
      measurableSet_eq_fun
        ((measurable_pi_apply (presentation.bottomEdgeAtSlot 0)).comp measurable_fst)
        measurable_const
    have first_ae : ∀ᵐ state ∂mu, state ∈ equalFirst := by
      filter_upwards [retainedFixedBottomKernel_ae_readback
        schedule hpath presentations epsilon fixed] with state readback
      exact congrFun readback firstEdge
    let kept := equalFirst.indicator Q
    have kept_measurable : Measurable kept := hQ.indicator equalFirst_measurable
    have kept_ae : kept =ᵐ[mu] Q := by
      filter_upwards [first_ae] with state member
      exact Set.indicator_of_mem member Q
    have kept_bound (state : Definition73AllEdgeRealAssociatedVariables d M) : |kept state| ≤ B := by
      by_cases member : state ∈ equalFirst
      · simpa only [kept, Set.indicator_of_mem member] using bound state
      · simpa only [kept, Set.indicator_of_notMem member, abs_zero] using hB
    let axis (state : Definition73AllEdgeRealAssociatedVariables d M) : ℝ :=
      ‖z₁.1 - z₇.1 + state.2 atom • (z₁.2 - z₇.2)‖
    have axis_measurable : Measurable axis := by dsimp only [axis]; fun_prop
    let large : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
      {state | epsilon ^ (1 - upsilon) / 2 ≤ axis state}
    have large_measurable : MeasurableSet large := measurableSet_le measurable_const axis_measurable
    let Qlarge := large.indicator kept
    let Qsmall := largeᶜ.indicator kept
    have large_test_measurable : Measurable Qlarge := kept_measurable.indicator large_measurable
    have small_test_measurable : Measurable Qsmall := kept_measurable.indicator large_measurable.compl
    have cutoff_bound (s : Set (Definition73AllEdgeRealAssociatedVariables d M))
        (state : Definition73AllEdgeRealAssociatedVariables d M) : |s.indicator kept state| ≤ B := by
      by_cases member : state ∈ s
      · simpa only [Set.indicator_of_mem member] using kept_bound state
      · simpa only [Set.indicator_of_notMem member, abs_zero] using hB
    have cutoff_support (s : Set (Definition73AllEdgeRealAssociatedVariables d M))
        (state : Definition73AllEdgeRealAssociatedVariables d M)
        (nonzero : s.indicator kept state ≠ 0) :
        Q state ≠ 0 ∧ state ∈ equalFirst ∧ state ∈ s := by
      have member : state ∈ s := by
        by_contra outside
        exact nonzero (Set.indicator_of_notMem outside kept)
      have kept_nonzero : kept state ≠ 0 := by
        simpa only [Set.indicator_of_mem member] using nonzero
      have equal : state ∈ equalFirst := by
        by_contra outside
        exact kept_nonzero (Set.indicator_of_notMem outside Q)
      exact ⟨by simpa only [kept, Set.indicator_of_mem equal] using kept_nonzero, equal, member⟩
    have large_bound :=
      ActualIncomingHalfAxisWeightedSource.lintegral_retainedFixedBottomKernel_incoming_half_axis_le
        hd2 schedule hpath presentations one bottom_shape fixed_shape he heOne upsilon upsilon_one
        fixed z₇ (fun state => ENNReal.ofReal |Qlarge state|)
        large_test_measurable.abs.ennreal_ofReal (ENNReal.ofReal B) lower upper R hR
        (fun state => ENNReal.ofReal_le_ofReal (cutoff_bound large state))
        (fun state nonzero => by
          have real_nonzero : Qlarge state ≠ 0 := by
            intro zero
            exact nonzero (by simp only [zero, abs_zero, ENNReal.ofReal_zero])
          obtain ⟨original, equality, member⟩ := cutoff_support large state real_nonzero
          obtain ⟨time, speed, contact⟩ := common_support state original
          refine ⟨time, ?_, speed, contact⟩
          change state.1 (presentation.bottomEdgeAtSlot 0) = z₁ at equality
          rw [equality]
          exact member)
    rw [interval_volume] at large_bound
    have large_normalized : ENNReal.ofReal factor *
        (∫⁻ state, ENNReal.ofReal |Qlarge state| ∂mu) ≤ gain * Khalf := by
      calc
        _ ≤ c * ENNReal.ofReal (epsilon ^ upsilon * half) *
            ENNReal.ofReal (tau.1 : ℝ) * sigma := large_bound
        _ = _ := by
          rw [ENNReal.ofReal_mul gain_nonnegative]
          dsimp only [gain, Khalf]
          ac_rfl
    have large_converted := integrable_and_abs_mul_integral_le mu Qlarge large_test_measurable
      factor factor_positive (gain * Khalf)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top half_finite) large_normalized
    have large_signed := large_converted.2
    rw [ENNReal.toReal_mul, gain_real] at large_signed
    have small_converted :=
      ActualSmallAxisIncomingSourceGain.integrable_and_abs_normalizedIntegral_le_small_axis_incoming
        (lt_of_lt_of_le (by decide : 0 < 2) hd2) schedule hpath presentations one
        bottom_shape fixed_shape layers tau first second he heOne upsilon
        ⟨hupsilon.1.le, hupsilon.2.le⟩ fixed z₇ Qsmall small_test_measurable B hB
        (cutoff_bound largeᶜ) (fun state nonzero => by
          obtain ⟨original, equality, outside⟩ := cutoff_support largeᶜ state nonzero
          obtain ⟨_, times, domain, clock, alternative, contact⟩ := support state original
          refine ⟨times, domain, clock, ?_, ?_, alternative, contact⟩
          · change state.1 (presentation.bottomEdgeAtSlot 0) = z₁ at equality
            change times first = state.2 atom at clock
            rw [equality, clock]
            exact lt_of_not_ge outside
          · change state.1 (presentation.bottomEdgeAtSlot 0) = z₁ at equality
            rw [equality]
            exact lt_of_not_ge speed_high)
    have sum_eq : Qlarge + Qsmall = kept := Set.indicator_self_add_compl large kept
    have sum_ae : Qlarge + Qsmall =ᵐ[mu] Q := by
      rw [sum_eq]
      exact kept_ae
    have actual_integrable : Integrable Q mu :=
      (large_converted.1.add small_converted.1).congr sum_ae
    have integral_sum : (∫ state, Q state ∂mu) =
        (∫ state, Qlarge state ∂mu) + ∫ state, Qsmall state ∂mu := by
      rw [← integral_congr_ae sum_ae]
      exact integral_add large_converted.1 small_converted.1
    refine ⟨actual_integrable, ?_⟩
    change |factor * ∫ state, Q state ∂mu| ≤
      epsilon ^ upsilon * (Khigh.toReal + Khalf.toReal + Ksmall)
    calc
      _ = |factor * (∫ state, Qlarge state ∂mu) +
          factor * (∫ state, Qsmall state ∂mu)| := by rw [integral_sum, mul_add]
      _ ≤ |factor * (∫ state, Qlarge state ∂mu)| +
          |factor * (∫ state, Qsmall state ∂mu)| := abs_add_le _ _
      _ ≤ epsilon ^ upsilon * Khalf.toReal + epsilon ^ upsilon * Ksmall :=
        add_le_add large_signed small_converted.2
      _ = epsilon ^ upsilon * (Khalf.toReal + Ksmall) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by have high_nonnegative : 0 ≤ Khigh.toReal := ENNReal.toReal_nonneg; linarith)
        gain_nonnegative

end

end Boltzmann.Molecule.ActualIncomingOriginalAlternativeSourceGain
