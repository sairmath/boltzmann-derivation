module

public import Boltzmann.Molecule.ActualOneFixedTopRemainingVelocityBound
public import Boltzmann.Estimates.ActualSupportLogPowers
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

/-!
# Original bottom and legal O-cross logarithmic velocity gains


Locked Proposition 9.2(1), the legal velocity pairs in (9.14)--(9.15)
and reflection alternative in (9.21), complete printed pages 75--78.
The literal bottom0/bottom1 pair is treated for BOTH C and O; the two
legal O cross pairs are retained as a disjunction, with no extra factor.
The excluded O serial pairs are not included.

C1504 already derives the required actual source-AE pair equalities and
the finite native relative-ball bound. This file only projects original
strict D to its signed layer interval, computes the exact coefficient
K=tau*sphereMass*c_d and absorbs it at epsilon<=exp(-max(1,K)).
The stronger intermediate power is epsilon^(upsilon*(d+1)); the stated
coefficient-one gain is epsilon^upsilon*B*abs(log epsilon).

The SAME signed measurable original Q, all original phase boxes, free
real 0<upsilon<1/2, real Cx/Cv and every supplied fixed tuple remain.
No absolute-speed, R, fixed-speed, source-L1/finite-source, norm or new
source-law premise is added. Negative Cv is retained. The threshold
depends only on dimension and fixed real tau before fixed tuples, tests,
centers and exponents vary. Numerical d=1 coefficient absorption never
replaces the physical positive dimension. There is no own-norm, arbitrary
pair-union, physical fixed-fiber/profile or full Proposition 9.2/Section 6
claim, nor a uniform threshold for unbounded epsilon-dependent tau.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOneFixedTopRemainingVelocityLogGain

open MeasureTheory RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

private theorem relative_ball_factor_le_log
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (B width upsilon : ℝ) (hB : 0 ≤ B) (hwidth : 0 ≤ width)
    (hupsilon : 0 < upsilon)
    (hsmall : epsilon ≤ Real.exp (-(max 1
      (width * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (Estimates.euclideanBallVolumeConstant d).toReal)))) :
    B * epsilon ^ upsilon * width *
        (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (volume (Metric.closedBall (0 : Velocity d) (epsilon ^ upsilon))).toReal ≤
      epsilon ^ upsilon * B * |Real.log epsilon| := by
  haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let K := width * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
    (Estimates.euclideanBallVolumeConstant d).toReal
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg hwidth ENNReal.toReal_nonneg)
    ENNReal.toReal_nonneg
  have ballVolume :
      (volume (Metric.closedBall (0 : Velocity d) (epsilon ^ upsilon))).toReal =
        (Estimates.euclideanBallVolumeConstant d).toReal *
          epsilon ^ (upsilon * (d : ℝ)) := by
    rw [EuclideanSpace.volume_closedBall (Fin d) (0 : Velocity d) (epsilon ^ upsilon),
      Fintype.card_fin]
    change ((ENNReal.ofReal (epsilon ^ upsilon)) ^ d *
      Estimates.euclideanBallVolumeConstant d).toReal = _
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (Real.rpow_nonneg he.le upsilon),
      ← Real.rpow_mul_natCast he.le upsilon d]
    exact mul_comm _ _
  have factorEq :
      B * epsilon ^ upsilon * width *
          (HardSphere.collisionSphereMeasure d Set.univ).toReal *
          (volume (Metric.closedBall (0 : Velocity d) (epsilon ^ upsilon))).toReal =
        K * epsilon ^ (upsilon * ((d : ℝ) + 1)) * B := by
    have exponent : upsilon * ((d : ℝ) + 1) = upsilon + upsilon * (d : ℝ) := by ring
    rw [ballVolume, exponent, Real.rpow_add he]
    dsimp only [K]
    ring
  have heOne : epsilon ≤ 1 := hsmall.trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (zero_le_one.trans (le_max_left 1 K))))
  have exponent : upsilon ≤ upsilon * ((d : ℝ) + 1) := by
    have hdNonnegative : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    nlinarith [mul_nonneg hupsilon.le hdNonnegative]
  have power_le : epsilon ^ (upsilon * ((d : ℝ) + 1)) ≤ epsilon ^ upsilon :=
    Real.rpow_le_rpow_of_exponent_ge he heOne exponent
  have absorbed := ActualSupportLogPowers.same_epsilon_factor_log_coefficient_absorption
    (d := 1) (B := epsilon ^ upsilon * B) (K := K) (p := 0)
    he (mul_nonneg (Real.rpow_nonneg he.le upsilon) hB) hsmall
  rw [factorEq]
  calc
    _ ≤ K * epsilon ^ upsilon * B :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left power_le hK) hB
    _ = (epsilon ^ upsilon * B) * K := by ring
    _ ≤ _ := by
      simpa only [Nat.sub_self, pow_zero, inv_one, one_mul, Real.rpow_zero,
        mul_one, zero_add, Real.rpow_one] using absorbed

/-- Original D and literal bottom0/bottom1 proximity give actual source L1
and coefficient-one logarithmic gain for either kind, at every fixed tuple. -/
theorem integrable_and_abs_normalizedIntegral_le_bottom_relative_velocity_log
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
      ((tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (Estimates.euclideanBallVolumeConstant d).toReal))))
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
          (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0)).2 -
        (state.1 ((presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)).2‖ ≤
        epsilon ^ upsilon) :
    Integrable Q (retainedFixedTopKernel schedule hpath presentations epsilon fixed) ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed| ≤
        epsilon ^ upsilon * B * |Real.log epsilon| := by
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let first := (presentations atom).bottomEdgeAtSlot 0
  let second := (presentations atom).bottomEdgeAtSlot 1
  let timeLower := (((layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ)
  let timeUpper := ((layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ)
  have projected (state : Definition73AllEdgeRealAssociatedVariables d M)
      (nonzero : Q state ≠ 0) :
      state.2 atom ∈ Set.Icc timeLower timeUpper ∧
      ‖(state.1 first).2 - (state.1 second).2‖ ≤ epsilon ^ upsilon := by
    obtain ⟨times, _edges, proximity⟩ := support state nonzero
    have window := (mem_definition73RealAssociatedTimeDomain_iff.mp times).1 atom
    exact ⟨⟨window.1.le, window.2.le⟩, proximity⟩
  have low := ActualOneFixedTopRemainingVelocityBound.retainedFixedTop_bound_of_original_bottom_velocity_support
    hd schedule hpath presentations one top_shape fixed_shape he fixed Q hQ
    B timeLower timeUpper (epsilon ^ upsilon)
    hB (Real.rpow_nonneg he.le upsilon) bound projected
  have intervalWidth : (volume (Set.Icc timeLower timeUpper)).toReal = (tau.1 : ℝ) := by
    have width : timeUpper - timeLower = (tau.1 : ℝ) := by
      dsimp only [timeUpper, timeLower]
      ring
    rw [Real.volume_Icc, width, ENNReal.toReal_ofReal (NNReal.coe_nonneg tau.1)]
  refine ⟨low.2.1, ?_⟩
  have signed := low.2.2
  rw [intervalWidth] at signed
  exact signed.trans (relative_ball_factor_le_log hd he B (tau.1 : ℝ) upsilon
    hB (NNReal.coe_nonneg tau.1) hupsilon.1 hsmall)

/-- Either legal O cross gap gives the same actual source L1 and
coefficient-one logarithmic gain; the disjunction costs no extra factor. -/
theorem integrable_and_abs_normalizedIntegral_le_O_cross_velocity_log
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
    (hO : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .O)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ Real.exp (-(max 1
      ((tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (Estimates.euclideanBallVolumeConstant d).toReal))))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (fixed : FixedTopPhase d M) (Cx Cv : ℝ) (centers : M.Edge → Position d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B : ℝ) (hB : 0 ≤ B) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) ∧
      (‖(state.1 ((presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0)).2 -
        (state.1 ((presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)).2‖ ≤ epsilon ^ upsilon ∨
       ‖(state.1 ((presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 1)).2 -
        (state.1 ((presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0)).2‖ ≤ epsilon ^ upsilon)) :
    Integrable Q (retainedFixedTopKernel schedule hpath presentations epsilon fixed) ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed| ≤
        epsilon ^ upsilon * B * |Real.log epsilon| := by
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let top0 := (presentations atom).topEdgeAtSlot 0
  let top1 := (presentations atom).topEdgeAtSlot 1
  let bottom0 := (presentations atom).bottomEdgeAtSlot 0
  let bottom1 := (presentations atom).bottomEdgeAtSlot 1
  let timeLower := (((layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ)
  let timeUpper := ((layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ)
  have projected (state : Definition73AllEdgeRealAssociatedVariables d M)
      (nonzero : Q state ≠ 0) :
      state.2 atom ∈ Set.Icc timeLower timeUpper ∧
      (‖(state.1 top0).2 - (state.1 bottom1).2‖ ≤ epsilon ^ upsilon ∨
       ‖(state.1 top1).2 - (state.1 bottom0).2‖ ≤ epsilon ^ upsilon) := by
    obtain ⟨times, _edges, proximity⟩ := support state nonzero
    have window := (mem_definition73RealAssociatedTimeDomain_iff.mp times).1 atom
    exact ⟨⟨window.1.le, window.2.le⟩, proximity⟩
  have low := ActualOneFixedTopRemainingVelocityBound.retainedFixedTop_bound_of_original_O_cross_velocity_support
    hd schedule hpath presentations one top_shape fixed_shape hO he fixed Q hQ
    B timeLower timeUpper (epsilon ^ upsilon)
    hB (Real.rpow_nonneg he.le upsilon) bound projected
  have intervalWidth : (volume (Set.Icc timeLower timeUpper)).toReal = (tau.1 : ℝ) := by
    have width : timeUpper - timeLower = (tau.1 : ℝ) := by
      dsimp only [timeUpper, timeLower]
      ring
    rw [Real.volume_Icc, width, ENNReal.toReal_ofReal (NNReal.coe_nonneg tau.1)]
  refine ⟨low.2.1, ?_⟩
  have signed := low.2.2
  rw [intervalWidth] at signed
  exact signed.trans (relative_ball_factor_le_log hd he B (tau.1 : ℝ) upsilon
    hB (NNReal.coe_nonneg tau.1) hupsilon.1 hsmall)

end

end Boltzmann.Molecule.ActualOneFixedTopRemainingVelocityLogGain
