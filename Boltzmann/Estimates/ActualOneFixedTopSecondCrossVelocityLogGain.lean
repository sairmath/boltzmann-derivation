module

public import Boltzmann.Molecule.ActualOneFixedTopSecondCrossVelocityBound
public import Boltzmann.Estimates.ActualSupportLogPowers
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

/-!
# Actual fixed-top C second cross-velocity logarithmic gain


Locked Proposition9.2(1), original top1/bottom0 C pair, and the
perpendicular alternative of (9.21), complete printed75--78. The SAME
original Q, actual fixed-TOP source, signed clock, original D and all
phase boxes remain. The two original top speed bounds are projected
only on nonzero support. C1503 transfers the SAME Q through the genuine
every-fixed contact equality to the canonical perpendicular cylinder.
No bottom-source identification or
extra source-law, L1, finite-source or fixed-speed premise is assumed.

The coefficient is 2^(d+1)*tau*sphereMass and exponent 2Cv for d>=2.
The dimension-and-fixed-tau threshold absorbs that coefficient with one
additional real log power; free upsilon and negative Cv are retained.
Numeric d=1 in absorption is not a physical dimension substitution.
This covers only the literal C top1/bottom0 velocity pair, not O,
other pairs, unrestricted Delta, full P9.2 or Section6 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOneFixedTopSecondCrossVelocityLogGain

open MeasureTheory
open RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

private theorem cross_factor_le_log
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (heOne : epsilon ≤ 1) {L : ℝ} (hL : 0 < L)
    (B width upsilon Cv : ℝ) (hB : 0 ≤ B) (hwidth : 0 ≤ width)
    (hupsilon : 0 ≤ upsilon) :
    B * (2 * L ^ Cv) * width *
        (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (2 * L ^ Cv) * (2 * epsilon ^ upsilon) ^ (d - 1) ≤
      ((2 : ℝ) ^ (d + 1) * width *
        (HardSphere.collisionSphereMeasure d Set.univ).toReal) *
        epsilon ^ upsilon * B * L ^ (2 * Cv) := by
  have delta_nonnegative : 0 ≤ epsilon ^ upsilon := Real.rpow_nonneg he.le upsilon
  have delta_le_one : epsilon ^ upsilon ≤ 1 :=
    Real.rpow_le_one he.le heOne hupsilon
  have power_le : (epsilon ^ upsilon) ^ (d - 1) ≤ epsilon ^ upsilon := by
    simpa only [pow_one] using
      (pow_le_pow_of_le_one delta_nonnegative delta_le_one
        (show 1 ≤ d - 1 by omega))
  have exponent : d + 1 = (d - 1) + 2 := by omega
  have power_two : (2 : ℝ) ^ (d + 1) = (2 : ℝ) ^ (d - 1) * 4 := by
    rw [exponent, pow_add]
    norm_num
  have radius_square : (L ^ Cv) ^ (2 : ℕ) = L ^ (2 * Cv) := by
    rw [← Real.rpow_mul_natCast hL.le Cv 2]
    congr 1
    push_cast
    ring
  calc
    _ = (B * width * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (L ^ Cv) ^ (2 : ℕ) * (2 : ℝ) ^ (d + 1)) *
        (epsilon ^ upsilon) ^ (d - 1) := by
      rw [mul_pow, power_two]
      ring
    _ ≤ (B * width * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (L ^ Cv) ^ (2 : ℕ) * (2 : ℝ) ^ (d + 1)) * epsilon ^ upsilon :=
      mul_le_mul_of_nonneg_left power_le (by positivity)
    _ = _ := by rw [radius_square]; ring

/-- Original D and the literal C cross-pair proximity give true source L1
and a uniform epsilon gain from the actual perpendicular cylinder volume.
Both original top speed bounds are projected from the original all-edge support. -/
theorem integrable_and_abs_normalizedIntegral_le_top_second_cross_velocity_log_coefficient
    {M : RawIncidence} {d : ℕ} (hd : 2 ≤ d)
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
    (hC : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .C)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (hlog : 0 < |Real.log epsilon|)
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (fixed : FixedTopPhase d M) (Cx Cv : ℝ) (centers : M.Edge → Position d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B : ℝ) (hB : 0 ≤ B) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) ∧
      ‖(state.1 ((presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 1)).2 -
        (state.1 ((presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0)).2‖ ≤
        epsilon ^ upsilon) :
    Integrable Q (retainedFixedTopKernel schedule hpath presentations epsilon fixed) ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed| ≤
        ((2 : ℝ) ^ (d + 1) * (tau.1 : ℝ) *
          (HardSphere.collisionSphereMeasure d Set.univ).toReal) *
          epsilon ^ upsilon * B * |Real.log epsilon| ^ (2 * Cv) := by
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let first := (presentations atom).topEdgeAtSlot 0
  let second := (presentations atom).topEdgeAtSlot 1
  let third := (presentations atom).bottomEdgeAtSlot 0
  let timeLower := (((layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ)
  let timeUpper := ((layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ)
  have projected (state : Definition73AllEdgeRealAssociatedVariables d M)
      (nonzero : Q state ≠ 0) :
      state.2 atom ∈ Set.Icc timeLower timeUpper ∧
      (state.1 first).2 ∈ Metric.closedBall 0 (|Real.log epsilon| ^ Cv) ∧
      (state.1 second).2 ∈ Metric.closedBall 0 (|Real.log epsilon| ^ Cv) ∧
      ‖(state.1 second).2 - (state.1 third).2‖ ≤ epsilon ^ upsilon := by
    obtain ⟨times, edges, jump⟩ := support state nonzero
    have window := (mem_definition73RealAssociatedTimeDomain_iff.mp times).1 atom
    refine ⟨⟨window.1.le, window.2.le⟩, ?_, ?_, jump⟩
    · simpa only [Metric.mem_closedBall, dist_zero_right] using (edges first).2
    · simpa only [Metric.mem_closedBall, dist_zero_right] using (edges second).2
  have low := ActualOneFixedTopSecondCrossVelocityBound.retainedFixedTop_bound_of_original_second_cross_velocity_support
    (by omega : 0 < d) schedule hpath presentations one top_shape fixed_shape hC he fixed Q hQ
    B timeLower timeUpper (|Real.log epsilon| ^ Cv) (epsilon ^ upsilon)
    hB (Real.rpow_nonneg (abs_nonneg _) Cv) (Real.rpow_nonneg he.le upsilon) bound projected
  have intervalWidth : (volume (Set.Icc timeLower timeUpper)).toReal = (tau.1 : ℝ) := by
    have width : timeUpper - timeLower = (tau.1 : ℝ) := by
      dsimp only [timeUpper, timeLower]
      ring
    rw [Real.volume_Icc, width, ENNReal.toReal_ofReal (NNReal.coe_nonneg tau.1)]
  refine ⟨low.2.1, ?_⟩
  have signed := low.2.2
  rw [intervalWidth] at signed
  exact signed.trans
    (cross_factor_le_log hd he heOne hlog B (tau.1 : ℝ) upsilon Cv
      hB (NNReal.coe_nonneg tau.1) hupsilon.1.le)

/-- At a threshold fixed by d and tau, the same literal C cross-pair
support has coefficient one and one additional real logarithmic power.
The fixed tuple, Q and all external support centers remain arbitrary. -/
theorem integrable_and_abs_normalizedIntegral_le_top_second_cross_velocity_log
    {M : RawIncidence} {d : ℕ} (hd : 2 ≤ d)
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
    (hC : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .C)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ Real.exp (-(max 1
      ((2 : ℝ) ^ (d + 1) * (tau.1 : ℝ) *
        (HardSphere.collisionSphereMeasure d Set.univ).toReal))))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (fixed : FixedTopPhase d M) (Cx Cv : ℝ) (centers : M.Edge → Position d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B : ℝ) (hB : 0 ≤ B) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) ∧
      ‖(state.1 ((presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 1)).2 -
        (state.1 ((presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0)).2‖ ≤
        epsilon ^ upsilon) :
    Integrable Q (retainedFixedTopKernel schedule hpath presentations epsilon fixed) ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed| ≤
        epsilon ^ upsilon * B * |Real.log epsilon| ^ (2 * Cv + 1) := by
  let K := (2 : ℝ) ^ (d + 1) * (tau.1 : ℝ) *
    (HardSphere.collisionSphereMeasure d Set.univ).toReal
  have heOne : epsilon ≤ 1 := hsmall.trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (zero_le_one.trans (le_max_left 1 K))))
  have logarithm : Real.log epsilon ≤ -(max 1 K) :=
    (Real.log_le_iff_le_exp he).mpr hsmall
  have max_le_log : max 1 K ≤ |Real.log epsilon| :=
    (by linarith : max 1 K ≤ -Real.log epsilon).trans (neg_le_abs _)
  have hlog : 0 < |Real.log epsilon| :=
    lt_of_lt_of_le zero_lt_one ((le_max_left 1 K).trans max_le_log)
  have explicit := integrable_and_abs_normalizedIntegral_le_top_second_cross_velocity_log_coefficient
    hd schedule hpath presentations one top_shape fixed_shape hC layers tau he heOne hlog
    upsilon hupsilon fixed Cx Cv centers Q hQ B hB bound support
  refine ⟨explicit.1, explicit.2.trans ?_⟩
  have absorbed := ActualSupportLogPowers.same_epsilon_factor_log_coefficient_absorption
    (d := 1) (B := epsilon ^ upsilon * B) (K := K) (p := 2 * Cv)
    he (mul_nonneg (Real.rpow_nonneg he.le upsilon) hB) hsmall
  calc
    _ = (epsilon ^ upsilon * B) * K * |Real.log epsilon| ^ (2 * Cv) := by
      dsimp only [K]
      ring
    _ ≤ _ := by
      simpa only [Nat.sub_self, pow_zero, inv_one, one_mul] using absorbed

end

end Boltzmann.Molecule.ActualOneFixedTopSecondCrossVelocityLogGain
