module

public import Boltzmann.Estimates.ActualIncomingPositionPairBound
public import Boltzmann.Estimates.ActualOutgoingPositionPairBound
public import Boltzmann.Estimates.BottomPositionLogCoefficient
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

/-!
# Original incoming and outgoing position-pair logarithmic gains

Locked arXiv:2408.07818v3, the original variables
(9.1), source formula (9.5), and position-pair cases of Proposition 9.2,
printed pages 75--78. The fixed-constant convention is on printed page 14.

The two supported pairs are literally bottom slots zero/one and top
slots zero/one of the SAME original atom. Both C and O are allowed.
The original full D, ALL-edge position and velocity supports, measurable
real Q, supplied fixed tuple and real support exponents Cx/Cv remain.
The source estimates supply genuine unscaled L1, not an L1 hypothesis.

The actual D interval is enlarged to its real closed interval with exact
width tau. In both cases rho=r=epsilon^(1-upsilon), h=epsilon+r and
R=abs(log epsilon)^Cv give the SAME existing full-tube coefficient
sphereMass*c_d*(4+2^d*(8*(1+1/log 2)+2*tau)). No factor is doubled and no
inverse epsilon or sphere normalization is introduced. Negative Cv is
retained through max 0 Cv, without integer rounding or a hidden sign.

At epsilon<=exp(-max 1 K), for K fixed by d and the real tau, absorption
adds only one logarithmic power. The numeric d=1 helper invocation is
arithmetic only and does not change the physical dimension. If tau
depends on epsilon, a uniform bound is needed before one threshold is
chosen. Other pairs, fixed orientations, unrestricted Delta, ambient
essential-supremum transfer and complete Proposition 9.2 are separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualPositionPairLogGain

open MeasureTheory
open RetainedFixedBottomDisintegration
open scoped ENNReal

noncomputable section

/-- Original D and all-edge support together with the literal incoming
position pair give genuine source L1 and the exact logarithmic coefficient
for either atom kind, with arbitrary real support exponents. -/
theorem integrable_and_abs_normalizedIntegral_le_incoming_position_pair_log_coefficient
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
    {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (hLogOne : 1 ≤ |Real.log epsilon|)
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (fixed : FixedBottomPhase d M) (Cx Cv : ℝ) (centers : M.Edge → Position d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B : ℝ) (hB : 0 ≤ B) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) ∧
      ‖(state.1 ((presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0)).1 -
        (state.1 ((presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)).1‖ ≤
        epsilon ^ (1 - upsilon)) :
    Integrable Q (retainedFixedBottomKernel schedule presentations epsilon fixed) ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed| ≤
        epsilon ^ upsilon * B *
          ((HardSphere.collisionSphereMeasure d Set.univ).toReal *
            (Estimates.euclideanBallVolumeConstant d).toReal *
            (4 + (2 : ℝ) ^ d *
              (8 * (1 + 1 / Real.log 2) + 2 * (tau.1 : ℝ)))) *
          |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 1) := by
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let first := (presentations atom).bottomEdgeAtSlot 0
  let second := (presentations atom).bottomEdgeAtSlot 1
  let pairFirst := (presentations atom).bottomEdgeAtSlot 0
  let pairSecond := (presentations atom).bottomEdgeAtSlot 1
  let timeLower := (((layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ)
  let timeUpper := ((layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ)
  let r := epsilon ^ (1 - upsilon)
  have hr : 0 < r := Real.rpow_pos_of_pos he _
  have exponent_nonnegative : 0 ≤ 1 - upsilon := by linarith [hupsilon.2]
  have hrOne : r ≤ 1 := Real.rpow_le_one he.le heOne exponent_nonnegative
  have epsilon_le_r : epsilon ≤ r := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge he heOne
        (by linarith [hupsilon.1] : 1 - upsilon ≤ (1 : ℝ)))
  have hscale : |epsilon| + r ≤ 2 * r := by
    rw [abs_of_pos he]
    linarith
  have projected (state : Definition73AllEdgeRealAssociatedVariables d M)
      (nonzero : Q state ≠ 0) :
      state.2 atom ∈ Set.Icc timeLower timeUpper ∧
      (state.1 first).2 ∈ Metric.closedBall 0 (|Real.log epsilon| ^ Cv) ∧
      (state.1 second).2 ∈ Metric.closedBall 0 (|Real.log epsilon| ^ Cv) ∧
      ‖(state.1 pairFirst).1 - (state.1 pairSecond).1‖ ≤ r := by
    obtain ⟨times, edges, proximity⟩ := support state nonzero
    have window := (mem_definition73RealAssociatedTimeDomain_iff.mp times).1 atom
    refine ⟨⟨window.1.le, window.2.le⟩, ?_, ?_, proximity⟩
    · simpa only [Metric.mem_closedBall, dist_zero_right] using (edges first).2
    · simpa only [Metric.mem_closedBall, dist_zero_right] using (edges second).2
  have low :=
    ActualIncomingPositionPairBound.retainedFixedBottom_bound_of_original_incoming_position_pair_support
      hd schedule hpath presentations one bottom_shape fixed_shape he fixed Q hQ
      B timeLower timeUpper (|Real.log epsilon| ^ Cv) r r
      hB (Real.rpow_nonneg (abs_nonneg _) Cv) hr.le hr hrOne hscale bound projected
  have intervalMass : volume (Set.Icc timeLower timeUpper) =
      ENNReal.ofReal (tau.1 : ℝ) := by
    have width : timeUpper - timeLower = (tau.1 : ℝ) := by
      dsimp only [timeUpper, timeLower]
      ring
    rw [Real.volume_Icc, width]
  have numeric :=
    Estimates.BottomPositionLogCoefficient.bottom_position_coefficient_toReal_le_log_gain
      hd he heOne hLogOne upsilon hupsilon B (tau.1 : ℝ) Cv hB
      (NNReal.coe_nonneg tau.1)
  refine ⟨low.2.1, low.2.2.trans ?_⟩
  simpa only [abs_of_pos he, intervalMass] using numeric

/-- At the explicit threshold fixed by d and the real tau, the same
original incoming position pair has coefficient one and one additional
logarithmic power; all original fixed tuples and support centers remain. -/
theorem integrable_and_abs_normalizedIntegral_le_incoming_position_pair_log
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
      ((HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (Estimates.euclideanBallVolumeConstant d).toReal *
        (4 + (2 : ℝ) ^ d *
          (8 * (1 + 1 / Real.log 2) + 2 * (tau.1 : ℝ)))))))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (fixed : FixedBottomPhase d M) (Cx Cv : ℝ) (centers : M.Edge → Position d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B : ℝ) (hB : 0 ≤ B) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) ∧
      ‖(state.1 ((presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0)).1 -
        (state.1 ((presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)).1‖ ≤
        epsilon ^ (1 - upsilon)) :
    Integrable Q (retainedFixedBottomKernel schedule presentations epsilon fixed) ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed| ≤
        epsilon ^ upsilon * B *
          |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 2) := by
  let K := (HardSphere.collisionSphereMeasure d Set.univ).toReal *
    (Estimates.euclideanBallVolumeConstant d).toReal *
    (4 + (2 : ℝ) ^ d * (8 * (1 + 1 / Real.log 2) + 2 * (tau.1 : ℝ)))
  have heOne : epsilon ≤ 1 := hsmall.trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (zero_le_one.trans (le_max_left 1 K))))
  have logarithm : Real.log epsilon ≤ -(max 1 K) :=
    (Real.log_le_iff_le_exp he).mpr hsmall
  have max_le_log : max 1 K ≤ |Real.log epsilon| :=
    (by linarith : max 1 K ≤ -Real.log epsilon).trans (neg_le_abs _)
  have hLogOne : 1 ≤ |Real.log epsilon| := (le_max_left 1 K).trans max_le_log
  have explicit := integrable_and_abs_normalizedIntegral_le_incoming_position_pair_log_coefficient
    hd schedule hpath presentations one bottom_shape fixed_shape layers tau he heOne hLogOne
    upsilon hupsilon fixed Cx Cv centers Q hQ B hB bound support
  have absorbed := ActualSupportLogPowers.same_epsilon_factor_log_coefficient_absorption
    (d := 1) (B := epsilon ^ upsilon * B) (K := K)
    (p := ((d : ℝ) + 1) * max 0 Cv + 1)
    he (mul_nonneg (Real.rpow_nonneg he.le upsilon) hB) hsmall
  refine ⟨explicit.1, explicit.2.trans ?_⟩
  simpa only [Nat.sub_self, pow_zero, inv_one, one_mul, add_assoc,
    show (1 : ℝ) + 1 = 2 by norm_num] using absorbed


/-- Original D and all-edge support together with the literal outgoing
position pair give genuine source L1 and the exact logarithmic coefficient
for either atom kind, with arbitrary real support exponents. -/
theorem integrable_and_abs_normalizedIntegral_le_outgoing_position_pair_log_coefficient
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
    {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (hLogOne : 1 ≤ |Real.log epsilon|)
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (fixed : FixedBottomPhase d M) (Cx Cv : ℝ) (centers : M.Edge → Position d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B : ℝ) (hB : 0 ≤ B) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) ∧
      ‖(state.1 ((presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0)).1 -
        (state.1 ((presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 1)).1‖ ≤
        epsilon ^ (1 - upsilon)) :
    Integrable Q (retainedFixedBottomKernel schedule presentations epsilon fixed) ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed| ≤
        epsilon ^ upsilon * B *
          ((HardSphere.collisionSphereMeasure d Set.univ).toReal *
            (Estimates.euclideanBallVolumeConstant d).toReal *
            (4 + (2 : ℝ) ^ d *
              (8 * (1 + 1 / Real.log 2) + 2 * (tau.1 : ℝ)))) *
          |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 1) := by
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let first := (presentations atom).bottomEdgeAtSlot 0
  let second := (presentations atom).bottomEdgeAtSlot 1
  let pairFirst := (presentations atom).topEdgeAtSlot 0
  let pairSecond := (presentations atom).topEdgeAtSlot 1
  let timeLower := (((layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ)
  let timeUpper := ((layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ)
  let r := epsilon ^ (1 - upsilon)
  have hr : 0 < r := Real.rpow_pos_of_pos he _
  have exponent_nonnegative : 0 ≤ 1 - upsilon := by linarith [hupsilon.2]
  have hrOne : r ≤ 1 := Real.rpow_le_one he.le heOne exponent_nonnegative
  have epsilon_le_r : epsilon ≤ r := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge he heOne
        (by linarith [hupsilon.1] : 1 - upsilon ≤ (1 : ℝ)))
  have hscale : |epsilon| + r ≤ 2 * r := by
    rw [abs_of_pos he]
    linarith
  have projected (state : Definition73AllEdgeRealAssociatedVariables d M)
      (nonzero : Q state ≠ 0) :
      state.2 atom ∈ Set.Icc timeLower timeUpper ∧
      (state.1 first).2 ∈ Metric.closedBall 0 (|Real.log epsilon| ^ Cv) ∧
      (state.1 second).2 ∈ Metric.closedBall 0 (|Real.log epsilon| ^ Cv) ∧
      ‖(state.1 pairFirst).1 - (state.1 pairSecond).1‖ ≤ r := by
    obtain ⟨times, edges, proximity⟩ := support state nonzero
    have window := (mem_definition73RealAssociatedTimeDomain_iff.mp times).1 atom
    refine ⟨⟨window.1.le, window.2.le⟩, ?_, ?_, proximity⟩
    · simpa only [Metric.mem_closedBall, dist_zero_right] using (edges first).2
    · simpa only [Metric.mem_closedBall, dist_zero_right] using (edges second).2
  have low :=
    ActualOutgoingPositionPairBound.retainedFixedBottom_bound_of_original_outgoing_position_pair_support
      hd schedule hpath presentations one bottom_shape fixed_shape he fixed Q hQ
      B timeLower timeUpper (|Real.log epsilon| ^ Cv) r r
      hB (Real.rpow_nonneg (abs_nonneg _) Cv) hr.le hr hrOne hscale bound projected
  have intervalMass : volume (Set.Icc timeLower timeUpper) =
      ENNReal.ofReal (tau.1 : ℝ) := by
    have width : timeUpper - timeLower = (tau.1 : ℝ) := by
      dsimp only [timeUpper, timeLower]
      ring
    rw [Real.volume_Icc, width]
  have numeric :=
    Estimates.BottomPositionLogCoefficient.bottom_position_coefficient_toReal_le_log_gain
      hd he heOne hLogOne upsilon hupsilon B (tau.1 : ℝ) Cv hB
      (NNReal.coe_nonneg tau.1)
  refine ⟨low.2.1, low.2.2.trans ?_⟩
  simpa only [abs_of_pos he, intervalMass] using numeric

/-- At the explicit threshold fixed by d and the real tau, the same
original outgoing position pair has coefficient one and one additional
logarithmic power; all original fixed tuples and support centers remain. -/
theorem integrable_and_abs_normalizedIntegral_le_outgoing_position_pair_log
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
      ((HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (Estimates.euclideanBallVolumeConstant d).toReal *
        (4 + (2 : ℝ) ^ d *
          (8 * (1 + 1 / Real.log 2) + 2 * (tau.1 : ℝ)))))))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (fixed : FixedBottomPhase d M) (Cx Cv : ℝ) (centers : M.Edge → Position d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B : ℝ) (hB : 0 ≤ B) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) ∧
      ‖(state.1 ((presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0)).1 -
        (state.1 ((presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 1)).1‖ ≤
        epsilon ^ (1 - upsilon)) :
    Integrable Q (retainedFixedBottomKernel schedule presentations epsilon fixed) ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed| ≤
        epsilon ^ upsilon * B *
          |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 2) := by
  let K := (HardSphere.collisionSphereMeasure d Set.univ).toReal *
    (Estimates.euclideanBallVolumeConstant d).toReal *
    (4 + (2 : ℝ) ^ d * (8 * (1 + 1 / Real.log 2) + 2 * (tau.1 : ℝ)))
  have heOne : epsilon ≤ 1 := hsmall.trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (zero_le_one.trans (le_max_left 1 K))))
  have logarithm : Real.log epsilon ≤ -(max 1 K) :=
    (Real.log_le_iff_le_exp he).mpr hsmall
  have max_le_log : max 1 K ≤ |Real.log epsilon| :=
    (by linarith : max 1 K ≤ -Real.log epsilon).trans (neg_le_abs _)
  have hLogOne : 1 ≤ |Real.log epsilon| := (le_max_left 1 K).trans max_le_log
  have explicit := integrable_and_abs_normalizedIntegral_le_outgoing_position_pair_log_coefficient
    hd schedule hpath presentations one bottom_shape fixed_shape layers tau he heOne hLogOne
    upsilon hupsilon fixed Cx Cv centers Q hQ B hB bound support
  have absorbed := ActualSupportLogPowers.same_epsilon_factor_log_coefficient_absorption
    (d := 1) (B := epsilon ^ upsilon * B) (K := K)
    (p := ((d : ℝ) + 1) * max 0 Cv + 1)
    he (mul_nonneg (Real.rpow_nonneg he.le upsilon) hB) hsmall
  refine ⟨explicit.1, explicit.2.trans ?_⟩
  simpa only [Nat.sub_self, pow_zero, inv_one, one_mul, add_assoc,
    show (1 : ℝ) + 1 = 2 by norm_num] using absorbed


end

end Boltzmann.Molecule.ActualPositionPairLogGain
