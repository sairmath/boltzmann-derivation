module

public import Boltzmann.Molecule.Definition91ActualFullOneAtomBound
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector
public import Boltzmann.Estimates.ActualSupportLogPowers

/-!
# Original full-source gain from the first incoming position

Locked source: arXiv:2408.07818v3, Proposition 9.2(2), the external-position
case in (9.16), and the original angular formula (9.6), printed pages
75--78. The SAME original full molecule and star/time Q are used. The
extra condition confines the literal first incoming position to the ball
of radius epsilon^(1-upsilon) around an arbitrary external center.

The existing actual full-source bound supplies genuine raw-source L1.
Original D implies the same real layer interval of width tau, and the
original ALL-edge velocity support controls the two incoming speeds.
The position ball gives the exact epsilon^(d*(1-upsilon)) gain, with
coefficient 2*tau*sphereMass*c_d^3 and real log exponent (2*d+1)*Cv.
For d>=1 and 0<upsilon<1/2 this implies epsilon^upsilon when epsilon<=1.
The fixed-d/tau threshold absorbs the coefficient into one further real
log power, retaining exactly one inverse epsilon factor.

The original Cx/Cv are arbitrary real numbers. No fixed flag is changed,
no source or L1 premise is introduced, and no ambient essential bound is
transferred to a singular measure. This covers only the first incoming
external-position event, not all indices, unrestricted Delta, or full P9.2.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFullFirstPositionLogGain

open MeasureTheory
open scoped ENNReal

noncomputable section

private theorem ball_rpow_volume {d : ℕ} (hd : 0 < d)
    {L : ℝ} (hL : 0 < L) (center : Position d) (p : ℝ) :
    (volume (Metric.closedBall center (L ^ p))).toReal =
      (Estimates.euclideanBallVolumeConstant d).toReal * L ^ (p * (d : ℝ)) := by
  haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  rw [EuclideanSpace.volume_closedBall (Fin d) center (L ^ p), Fintype.card_fin]
  change ((ENNReal.ofReal (L ^ p)) ^ d *
    Estimates.euclideanBallVolumeConstant d).toReal = _
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hL.le p),
    ← Real.rpow_mul_natCast hL.le p d]
  exact mul_comm _ _

private theorem first_position_factor_eq_power
    {d : ℕ} (hd : 0 < d) {epsilon L : ℝ} (he : 0 < epsilon) (hL : 0 < L)
    (B width upsilon Cv : ℝ) (center : Position d) :
    (epsilon ^ (d - 1))⁻¹ * B * (L ^ Cv + L ^ Cv) * width *
        (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (volume (Metric.closedBall center (epsilon ^ (1 - upsilon)))).toReal *
        (volume (Metric.closedBall (0 : Velocity d) (L ^ Cv))).toReal *
        (volume (Metric.closedBall (0 : Velocity d) (L ^ Cv))).toReal =
      (epsilon ^ (d - 1))⁻¹ * B *
        (2 * width * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
          (Estimates.euclideanBallVolumeConstant d).toReal ^ 3) *
        epsilon ^ ((d : ℝ) * (1 - upsilon)) *
        L ^ ((2 * (d : ℝ) + 1) * Cv) := by
  simp only [ball_rpow_volume hd he, ball_rpow_volume hd hL]
  have powerProduct : L ^ ((2 * (d : ℝ) + 1) * Cv) =
      L ^ Cv * L ^ (Cv * (d : ℝ)) * L ^ (Cv * (d : ℝ)) := by
    rw [show (2 * (d : ℝ) + 1) * Cv = (Cv + Cv * (d : ℝ)) + Cv * (d : ℝ) by ring]
    simp only [Real.rpow_add hL]
  rw [powerProduct,
    show (d : ℝ) * (1 - upsilon) = (1 - upsilon) * (d : ℝ) by ring]
  ring

/-- Literal first-incoming-position localization gives its exact d-dimensional
epsilon gain for the original full source, with genuine unscaled L1. -/
theorem integrable_and_abs_associatedIntegral_le_first_position_coefficient
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed) (hfull : M.IsFull)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon) (hlog : 0 < |Real.log epsilon|)
    (upsilon : ℝ) (_hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (Cx Cv : ℝ) (centers : M.Edge → Position d) (xStar : Position d)
    (Q : Definition73RealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B : ℝ) (hB : 0 ≤ B) (bound : ∀ input, |Q input| ≤ B)
    (support : ∀ input, Q input ≠ 0 →
      input.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ edge : M.Edge,
        ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm edge)).1 - centers edge‖ ≤
          |Real.log epsilon| ^ Cx ∧
        ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm edge)).2‖ ≤
          |Real.log epsilon| ^ Cv) ∧
      ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm
          ((presentations (schedule.atomAt
            (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0))).1 - xStar‖ ≤
        epsilon ^ (1 - upsilon)) :
    Integrable Q
      (schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon) ∧
      |schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon Q| ≤
        (epsilon ^ (d - 1))⁻¹ * B *
          (2 * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
            (Estimates.euclideanBallVolumeConstant d).toReal ^ 3) *
          epsilon ^ ((d : ℝ) * (1 - upsilon)) *
          |Real.log epsilon| ^ ((2 * (d : ℝ) + 1) * Cv) := by
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let first := (presentations atom).bottomEdgeAtSlot 0
  let second := (presentations atom).bottomEdgeAtSlot 1
  let timeLower := (((layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ)
  let timeUpper := ((layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ)
  have projected (input : Definition73RealAssociatedVariables d M)
      (nonzero : Q input ≠ 0) :
      input.2 atom ∈ Set.Icc timeLower timeUpper ∧
      (input.1 ((definition73FullStarEdgeEquiv hfull).symm first)).1 ∈
        Metric.closedBall xStar (epsilon ^ (1 - upsilon)) ∧
      (input.1 ((definition73FullStarEdgeEquiv hfull).symm first)).2 ∈
        Metric.closedBall 0 (|Real.log epsilon| ^ Cv) ∧
      (input.1 ((definition73FullStarEdgeEquiv hfull).symm second)).2 ∈
        Metric.closedBall 0 (|Real.log epsilon| ^ Cv) := by
    obtain ⟨times, edges, proximity⟩ := support input nonzero
    have window := (mem_definition73RealAssociatedTimeDomain_iff.mp times).1 atom
    refine ⟨⟨window.1.le, window.2.le⟩, ?_, ?_, ?_⟩
    · simpa only [Metric.mem_closedBall, dist_eq_norm] using proximity
    · simpa only [Metric.mem_closedBall, dist_zero_right] using (edges first).2
    · simpa only [Metric.mem_closedBall, dist_zero_right] using (edges second).2
  have low := ActualFullOneAtomBound.fullRegularAssociated_bound_of_original_support
    hd schedule hpath hfull presentations one bottom_shape he Q hQ B timeLower timeUpper
    (epsilon ^ (1 - upsilon)) (|Real.log epsilon| ^ Cv) (|Real.log epsilon| ^ Cv)
    xStar hB (Real.rpow_nonneg (abs_nonneg _) Cv)
    (Real.rpow_nonneg (abs_nonneg _) Cv) bound projected
  have intervalWidth : (volume (Set.Icc timeLower timeUpper)).toReal = (tau.1 : ℝ) := by
    have width : timeUpper - timeLower = (tau.1 : ℝ) := by
      dsimp only [timeUpper, timeLower]
      ring
    rw [Real.volume_Icc, width, ENNReal.toReal_ofReal (NNReal.coe_nonneg tau.1)]
  refine ⟨low.2.1, ?_⟩
  have signed := low.2.2
  rw [intervalWidth] at signed
  exact signed.trans_eq
    (first_position_factor_eq_power hd he hlog B (tau.1 : ℝ) upsilon Cv xStar)

/-- The threshold fixed by d and the real tau absorbs the exact coefficient
and weakens only the stronger epsilon gain to the printed epsilon^upsilon,
with one extra real logarithmic power and the SAME inverse epsilon factor. -/
theorem integrable_and_abs_associatedIntegral_le_first_position_log
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed) (hfull : M.IsFull)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ Real.exp (-(max 1
      (2 * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (Estimates.euclideanBallVolumeConstant d).toReal ^ 3))))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (Cx Cv : ℝ) (centers : M.Edge → Position d) (xStar : Position d)
    (Q : Definition73RealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B : ℝ) (hB : 0 ≤ B) (bound : ∀ input, |Q input| ≤ B)
    (support : ∀ input, Q input ≠ 0 →
      input.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ edge : M.Edge,
        ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm edge)).1 - centers edge‖ ≤
          |Real.log epsilon| ^ Cx ∧
        ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm edge)).2‖ ≤
          |Real.log epsilon| ^ Cv) ∧
      ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm
          ((presentations (schedule.atomAt
            (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0))).1 - xStar‖ ≤
        epsilon ^ (1 - upsilon)) :
    Integrable Q
      (schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon) ∧
      |schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon Q| ≤
        (epsilon ^ (d - 1))⁻¹ * (epsilon ^ upsilon * B) *
          |Real.log epsilon| ^ ((2 * (d : ℝ) + 1) * Cv + 1) := by
  let K := 2 * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
    (Estimates.euclideanBallVolumeConstant d).toReal ^ 3
  have hK : 0 ≤ K := mul_nonneg
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (NNReal.coe_nonneg tau.1))
      ENNReal.toReal_nonneg) (pow_nonneg ENNReal.toReal_nonneg 3)
  have logarithm : Real.log epsilon ≤ -(max 1 K) :=
    (Real.log_le_iff_le_exp he).mpr hsmall
  have max_le_log : max 1 K ≤ |Real.log epsilon| :=
    (by linarith : max 1 K ≤ -Real.log epsilon).trans (neg_le_abs _)
  have hlog : 0 < |Real.log epsilon| :=
    lt_of_lt_of_le zero_lt_one ((le_max_left 1 K).trans max_le_log)
  have heOne : epsilon ≤ 1 := hsmall.trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (zero_le_one.trans (le_max_left 1 K))))
  have hdReal : (1 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast (show 1 ≤ d from hd)
  have oneMinusNonnegative : 0 ≤ 1 - upsilon := by linarith [hupsilon.2]
  have exponent : upsilon ≤ (d : ℝ) * (1 - upsilon) := by
    calc
      upsilon ≤ 1 - upsilon := by linarith [hupsilon.2]
      _ ≤ (d : ℝ) * (1 - upsilon) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hdReal oneMinusNonnegative
  have power_le : epsilon ^ ((d : ℝ) * (1 - upsilon)) ≤ epsilon ^ upsilon :=
    Real.rpow_le_rpow_of_exponent_ge he heOne exponent
  have explicit := integrable_and_abs_associatedIntegral_le_first_position_coefficient
    hd schedule hpath hfull presentations one bottom_shape layers tau he hlog
    upsilon hupsilon Cx Cv centers xStar Q hQ B hB bound support
  refine ⟨explicit.1, explicit.2.trans ?_⟩
  have absorbed := ActualSupportLogPowers.same_epsilon_factor_log_coefficient_absorption
    (d := d) (B := epsilon ^ upsilon * B) (K := K)
    (p := (2 * (d : ℝ) + 1) * Cv)
    he (mul_nonneg (Real.rpow_nonneg he.le upsilon) hB) hsmall
  have multiplier_nonnegative :
      0 ≤ (epsilon ^ (d - 1))⁻¹ * B * K *
        |Real.log epsilon| ^ ((2 * (d : ℝ) + 1) * Cv) :=
    mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg he.le _)) hB) hK)
      (Real.rpow_nonneg (abs_nonneg _) _)
  calc
    _ = ((epsilon ^ (d - 1))⁻¹ * B * K *
        |Real.log epsilon| ^ ((2 * (d : ℝ) + 1) * Cv)) *
          epsilon ^ ((d : ℝ) * (1 - upsilon)) := by ring
    _ ≤ ((epsilon ^ (d - 1))⁻¹ * B * K *
        |Real.log epsilon| ^ ((2 * (d : ℝ) + 1) * Cv)) * epsilon ^ upsilon :=
      mul_le_mul_of_nonneg_left power_le multiplier_nonnegative
    _ = (epsilon ^ (d - 1))⁻¹ * (epsilon ^ upsilon * B) * K *
        |Real.log epsilon| ^ ((2 * (d : ℝ) + 1) * Cv) := by ring
    _ ≤ _ := absorbed

end

end Boltzmann.Molecule.ActualFullFirstPositionLogGain
