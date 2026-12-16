module

public import Boltzmann.Estimates.ActualOneFixedTopExternalPositionGain
public import Boltzmann.Estimates.BottomPositionLogCoefficient
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

/-!
# Original second-TOP position support and its logarithmic gain


Locked arXiv:2408.07818v3, Proposition 9.2,
the position case of (9.14)--(9.15), printed pages 77--78; the fixed
constant convention is on printed page 14.

The SAME original all-edge/time real Q, original domain D, all-edge
position/velocity supports, and arbitrary original fixed-top tuple
are retained. The extra position condition concerns only the literal
second top slot, within epsilon^(1-upsilon) of an arbitrary external
center. Both C and O atoms are allowed. The actual layer interval is
enlarged to its closed interval, whose width is exactly the real tau.
The source provider proves the C reflected angular interval and O identity
interval have that SAME original width; no identity D(-s)=D(s) is used.

The proved actual original fixed-top source tube estimate supplies genuine unscaled L1;
there is no source-law, L1, volume or fixed-speed premise. Its finite
coefficient is converted with r=epsilon^(1-upsilon), rho=r, h=epsilon+r,
and R=abs(log epsilon)^Cv. Both Cx and Cv remain arbitrary REAL numbers.
In particular negative Cv is handled by the explicit max 0 Cv exponent.

The coefficient is sphereMass*c_d*(4+2^d*(8*(1+1/log 2)+2*tau)), fixed by
d and tau before varying the test, fixed tuple, centers, or epsilon.
Absorption at epsilon<=exp(-max 1 K) adds one logarithmic power only.
The numeric d=1 absorption invocation does not change the physical
dimension. There is no inverse epsilon factor or normalized sphere mass.

This is the first-fixed, second-top-position regular-source case only;
other position slots/orientations, ambient essential-supremum transport,
unrestricted Delta and complete Proposition 9.2 remain separate. A tau
depending on epsilon needs a uniform bound before choosing one threshold.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOneFixedTopExternalPositionLogGain

open MeasureTheory
open RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

/-- Original D and all-edge support together with literal second-top
position proximity give actual unscaled source L1 and the explicit
logarithmic coefficient, with arbitrary real support exponents. -/
theorem integrable_and_abs_normalizedIntegral_le_top_position_log_coefficient
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (top_shape : ∀ edge : M.Edge, M.IsTopEnd edge ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (hLogOne : 1 ≤ |Real.log epsilon|)
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (fixed : FixedTopPhase d M) (Cx Cv : ℝ) (centers : M.Edge → Position d)
    (center : Position d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B : ℝ) (hB : 0 ≤ B) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) ∧
      ‖(state.1 ((presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 1)).1 - center‖ ≤
        epsilon ^ (1 - upsilon)) :
    Integrable Q (retainedFixedTopKernel schedule hpath presentations epsilon fixed) ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed| ≤
        epsilon ^ upsilon * B *
          ((HardSphere.collisionSphereMeasure d Set.univ).toReal *
            (Estimates.euclideanBallVolumeConstant d).toReal *
            (4 + (2 : ℝ) ^ d *
              (8 * (1 + 1 / Real.log 2) + 2 * (tau.1 : ℝ)))) *
          |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 1) := by
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let first := (presentations atom).topEdgeAtSlot 0
  let second := (presentations atom).topEdgeAtSlot 1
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
      ‖(state.1 second).1 - center‖ ≤ r := by
    obtain ⟨times, edges, proximity⟩ := support state nonzero
    have window := (mem_definition73RealAssociatedTimeDomain_iff.mp times).1 atom
    refine ⟨⟨window.1.le, window.2.le⟩, ?_, ?_, proximity⟩
    · simpa only [Metric.mem_closedBall, dist_zero_right] using (edges first).2
    · simpa only [Metric.mem_closedBall, dist_zero_right] using (edges second).2
  have low :=
    ActualOneFixedTopExternalPositionGain.retainedFixedTop_bound_of_original_top_position_support
      hd schedule hpath presentations one top_shape fixed_shape he fixed Q hQ
      B timeLower timeUpper (|Real.log epsilon| ^ Cv) r r center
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

/-- At a threshold fixed by d and the real tau, the same original
second-top position support has coefficient one and one additional
logarithmic power; all original fixed tuples and centers remain arbitrary. -/
theorem integrable_and_abs_normalizedIntegral_le_top_position_log
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (top_shape : ∀ edge : M.Edge, M.IsTopEnd edge ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ Real.exp (-(max 1
      ((HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (Estimates.euclideanBallVolumeConstant d).toReal *
        (4 + (2 : ℝ) ^ d *
          (8 * (1 + 1 / Real.log 2) + 2 * (tau.1 : ℝ)))))))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (fixed : FixedTopPhase d M) (Cx Cv : ℝ) (centers : M.Edge → Position d)
    (center : Position d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B : ℝ) (hB : 0 ≤ B) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) ∧
      ‖(state.1 ((presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 1)).1 - center‖ ≤
        epsilon ^ (1 - upsilon)) :
    Integrable Q (retainedFixedTopKernel schedule hpath presentations epsilon fixed) ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed| ≤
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
  have explicit := integrable_and_abs_normalizedIntegral_le_top_position_log_coefficient
    hd schedule hpath presentations one top_shape fixed_shape layers tau he heOne hLogOne
    upsilon hupsilon fixed Cx Cv centers center Q hQ B hB bound support
  have absorbed := ActualSupportLogPowers.same_epsilon_factor_log_coefficient_absorption
    (d := 1) (B := epsilon ^ upsilon * B) (K := K)
    (p := ((d : ℝ) + 1) * max 0 Cv + 1)
    he (mul_nonneg (Real.rpow_nonneg he.le upsilon) hB) hsmall
  refine ⟨explicit.1, explicit.2.trans ?_⟩
  simpa only [Nat.sub_self, pow_zero, inv_one, one_mul, add_assoc,
    show (1 : ℝ) + 1 = 2 by norm_num] using absorbed

end

end Boltzmann.Molecule.ActualOneFixedTopExternalPositionLogGain
