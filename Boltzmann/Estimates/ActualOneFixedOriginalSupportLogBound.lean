module

public import Boltzmann.Molecule.Definition92ActualOneFixedTimeWindowBound
public import Boltzmann.Estimates.ActualSupportLogPowers
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

/-!
# The event-free original one-fixed support bound

Locked arXiv:2408.07818v3, the original
one-fixed source formula (9.5) and the far branch of Proposition 9.2(4),
printed pages 75--78, with the constant convention of printed page 14.

The SAME measurable original all-edge/time real test, original domain D,
all-edge position and velocity support, and EVERY supplied original
fixed-bottom tuple are retained. Both C and O atoms are allowed. The
actual strict layer interval lies in the closed window centered at
(layer-1/2)*tau with radius tau/2, whose full width is the real tau.
No epsilon-sized time window or other additional event is assumed.

The existing actual-source time-window estimate derives unscaled source
L1 and the bound with exact coefficient 2*tau*sphereMass*c_d and REAL
logarithmic exponent (d+1)*Cv. The position exponent Cx is also arbitrary
real and its original support is preserved, though unused in this bound.
There is no speed premise on the fixed tuple, source-law premise, L1
premise, inverse epsilon factor, or sphere normalization. The explicit
threshold in the second theorem is fixed by dimension and the real tau;
an epsilon-dependent tau requires its own uniform bound. Its d=1 call
only removes the auxiliary inverse factor in a purely numeric lemma,
without changing the physical dimension or the actual source.

This is the event-free first-fixed-bottom regular-source bound, not an
ambient essential-supremum transfer, another fixed orientation,
unrestricted Delta, the weighted near/far assembly, or complete P9.2.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOneFixedOriginalSupportLogBound

open MeasureTheory
open RetainedFixedBottomDisintegration
open scoped ENNReal

noncomputable section

private theorem original_support_factor_eq_log
    {d : ℕ} (hd : 0 < d) {L : ℝ} (hL : 0 < L)
    (B width Cv : ℝ) :
    B * (L ^ Cv + L ^ Cv) * (2 * (width / 2)) *
        (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (volume (Metric.closedBall (0 : Velocity d) (L ^ Cv))).toReal =
      (2 * width * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (Estimates.euclideanBallVolumeConstant d).toReal) *
        B * L ^ (((d : ℝ) + 1) * Cv) := by
  haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have ball_volume :
      (volume (Metric.closedBall (0 : Velocity d) (L ^ Cv))).toReal =
        (Estimates.euclideanBallVolumeConstant d).toReal * L ^ ((d : ℝ) * Cv) := by
    rw [EuclideanSpace.volume_closedBall (Fin d) (0 : Velocity d) (L ^ Cv),
      Fintype.card_fin]
    change ((ENNReal.ofReal (L ^ Cv)) ^ d *
      Estimates.euclideanBallVolumeConstant d).toReal = _
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hL.le Cv),
      ← Real.rpow_mul_natCast hL.le Cv d, mul_comm Cv (d : ℝ)]
    exact mul_comm _ _
  have exponent_eq : ((d : ℝ) + 1) * Cv = Cv + (d : ℝ) * Cv := by ring
  rw [ball_volume, exponent_eq, Real.rpow_add hL]
  ring

/-- Original D and all-edge support, without an additional event, give
actual unscaled retained-source L1 and the exact logarithmic coefficient
for every original fixed tuple and arbitrary real support exponents. -/
theorem integrable_and_abs_normalizedIntegral_le_original_support_log_coefficient
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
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
    (layers : LayerData M) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon) (hlog : 0 < |Real.log epsilon|)
    (fixed : FixedBottomPhase d M) (Cx Cv : ℝ) (centers : M.Edge → Position d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B : ℝ) (hB : 0 ≤ B) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      ∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) :
    Integrable Q (retainedFixedBottomKernel schedule presentations epsilon fixed) ∧
    |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed| ≤
      (2 * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (Estimates.euclideanBallVolumeConstant d).toReal) *
        B * |Real.log epsilon| ^ (((d : ℝ) + 1) * Cv) := by
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let first := (presentations atom).bottomEdgeAtSlot 0
  let second := (presentations atom).bottomEdgeAtSlot 1
  let timeCenter := (((layers.atomLayer atom).1 : ℝ) - 1 / 2) * (tau.1 : ℝ)
  have lower : timeCenter - (tau.1 : ℝ) / 2 =
      (((layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ) := by
    dsimp only [timeCenter]
    ring
  have upper : timeCenter + (tau.1 : ℝ) / 2 =
      ((layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ) := by
    dsimp only [timeCenter]
    ring
  have projected (state : Definition73AllEdgeRealAssociatedVariables d M)
      (nonzero : Q state ≠ 0) :
      state.2 atom ∈ Set.Icc
          (timeCenter - (tau.1 : ℝ) / 2) (timeCenter + (tau.1 : ℝ) / 2) ∧
      (state.1 first).2 ∈ Metric.closedBall 0 (|Real.log epsilon| ^ Cv) ∧
      (state.1 second).2 ∈ Metric.closedBall 0 (|Real.log epsilon| ^ Cv) := by
    obtain ⟨times, edges⟩ := support state nonzero
    have window := (mem_definition73RealAssociatedTimeDomain_iff.mp times).1 atom
    refine ⟨?_, ?_, ?_⟩
    · rw [lower, upper]
      exact ⟨window.1.le, window.2.le⟩
    · simpa only [Metric.mem_closedBall, dist_zero_right] using (edges first).2
    · simpa only [Metric.mem_closedBall, dist_zero_right] using (edges second).2
  have low := ActualOneFixedTimeWindowBound.retainedFixedBottom_bound_of_original_time_support
    hd schedule hpath presentations one bottom_shape fixed_shape he fixed Q hQ B timeCenter
    ((tau.1 : ℝ) / 2) (|Real.log epsilon| ^ Cv) (|Real.log epsilon| ^ Cv)
    hB (div_nonneg (NNReal.coe_nonneg tau.1) (by norm_num))
    (Real.rpow_nonneg (abs_nonneg _) Cv) (Real.rpow_nonneg (abs_nonneg _) Cv)
    bound projected
  exact ⟨low.2.1, low.2.2.trans_eq
    (original_support_factor_eq_log hd hlog B (tau.1 : ℝ) Cv)⟩

/-- At the explicit threshold fixed by d and tau, the event-free
original-support bound has coefficient one and one more REAL logarithmic
power, uniformly over the original fixed tuple, test and support centers. -/
theorem integrable_and_abs_normalizedIntegral_le_original_support_log
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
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
    (layers : LayerData M) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ Real.exp (-(max 1
      (2 * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (Estimates.euclideanBallVolumeConstant d).toReal))))
    (fixed : FixedBottomPhase d M) (Cx Cv : ℝ) (centers : M.Edge → Position d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B : ℝ) (hB : 0 ≤ B) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      ∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) :
    Integrable Q (retainedFixedBottomKernel schedule presentations epsilon fixed) ∧
    |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed| ≤
      B * |Real.log epsilon| ^ (((d : ℝ) + 1) * Cv + 1) := by
  let K := 2 * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
    (Estimates.euclideanBallVolumeConstant d).toReal
  have logarithm : Real.log epsilon ≤ -(max 1 K) :=
    (Real.log_le_iff_le_exp he).mpr hsmall
  have max_le_log : max 1 K ≤ |Real.log epsilon| :=
    (by linarith : max 1 K ≤ -Real.log epsilon).trans (neg_le_abs _)
  have hlog : 0 < |Real.log epsilon| :=
    lt_of_lt_of_le zero_lt_one ((le_max_left 1 K).trans max_le_log)
  have explicit := integrable_and_abs_normalizedIntegral_le_original_support_log_coefficient
    hd schedule hpath presentations one bottom_shape fixed_shape layers tau he hlog
    fixed Cx Cv centers Q hQ B hB bound support
  have absorbed := ActualSupportLogPowers.same_epsilon_factor_log_coefficient_absorption
    (d := 1) (B := B) (K := K) (p := ((d : ℝ) + 1) * Cv) he hB hsmall
  refine ⟨explicit.1, explicit.2.trans ?_⟩
  calc
    _ = B * K * |Real.log epsilon| ^ (((d : ℝ) + 1) * Cv) := by
      dsimp only [K]
      ring
    _ ≤ _ := by
      simpa only [Nat.sub_self, pow_zero, inv_one, one_mul] using absorbed

end

end Boltzmann.Molecule.ActualOneFixedOriginalSupportLogBound
