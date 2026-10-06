module

public import Boltzmann.Molecule.Definition92ActualSecondCrossVelocityBound
public import Boltzmann.Estimates.ActualSupportLogPowers
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

/-!
# Original C cross-pair velocity logarithmic gain

Locked arXiv:2408.07818v3, complete Proposition 9.2
proof, printed pages 77--78, C pair {2,3} in (9.14) and the perpendicular
case of (9.21). The fixed-constant convention is on printed page 14.

The SAME original all-edge/time Q, arbitrary fixed-bottom tuple, complete
original real domain D, and all original position/velocity supports remain.
Actual source readbacks and the proved measurable cutoff transfer give the
perpendicular relative velocity bound for the SAME original Q. Off-source
states are not assumed to satisfy the collision velocity identities.
The original two incoming speed supports bound the flux by 2R ONLY where
Q is nonzero. The proved rotated cylinder volume is uniform in the fixed
velocity. No extra fixed-speed or volume/L1 assumption is added.

For d>=2 and epsilon<=1, delta^(d-1)<=delta. Substituting
R=|log epsilon|^Cv gives coefficient 2^(d+1)*tau*sphereMass and real
log exponent 2Cv. Coefficient absorption at the explicit fixed-d/tau
threshold adds one logarithmic power without changing epsilon^upsilon.
No inverse epsilon or normalized sphere is introduced. The numeric
absorption index1 does not change the physical dimension.

Only the pointwise-test regular-source C cross pair {2,3} is covered.
Other pairs, tube/position geometry, fixed orientations, ambient singular
AE, unrestricted Delta, Proposition9.7 and Section6 assembly remain.
Epsilon-varying tau needs a separate uniform bound for a fixed threshold.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSecondCrossVelocityLogGain

open MeasureTheory
open RetainedFixedBottomDisintegration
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
Both incoming speed bounds are projected from the original all-edge support. -/
theorem integrable_and_abs_normalizedIntegral_le_second_cross_velocity_log_coefficient
    {M : RawIncidence} {d : ℕ} (hd : 2 ≤ d)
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
    (hC : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .C)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (hlog : 0 < |Real.log epsilon|)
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
          (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)).2 -
        (state.1 ((presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0)).2‖ ≤
        epsilon ^ upsilon) :
    Integrable Q (retainedFixedBottomKernel schedule presentations epsilon fixed) ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed| ≤
        ((2 : ℝ) ^ (d + 1) * (tau.1 : ℝ) *
          (HardSphere.collisionSphereMeasure d Set.univ).toReal) *
          epsilon ^ upsilon * B * |Real.log epsilon| ^ (2 * Cv) := by
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let first := (presentations atom).bottomEdgeAtSlot 0
  let second := (presentations atom).bottomEdgeAtSlot 1
  let third := (presentations atom).topEdgeAtSlot 0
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
  have low := ActualSecondCrossVelocityBound.retainedFixedBottom_bound_of_original_second_cross_velocity_support
    (by omega : 0 < d) schedule hpath presentations one bottom_shape fixed_shape hC he fixed Q hQ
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
theorem integrable_and_abs_normalizedIntegral_le_second_cross_velocity_log
    {M : RawIncidence} {d : ℕ} (hd : 2 ≤ d)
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
    (hC : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .C)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ Real.exp (-(max 1
      ((2 : ℝ) ^ (d + 1) * (tau.1 : ℝ) *
        (HardSphere.collisionSphereMeasure d Set.univ).toReal))))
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
          (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)).2 -
        (state.1 ((presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0)).2‖ ≤
        epsilon ^ upsilon) :
    Integrable Q (retainedFixedBottomKernel schedule presentations epsilon fixed) ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed| ≤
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
  have explicit := integrable_and_abs_normalizedIntegral_le_second_cross_velocity_log_coefficient
    hd schedule hpath presentations one bottom_shape fixed_shape hC layers tau he heOne hlog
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

end Boltzmann.Molecule.ActualSecondCrossVelocityLogGain
