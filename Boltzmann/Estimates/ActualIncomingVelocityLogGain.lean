module

public import Boltzmann.Molecule.Definition92ActualIncomingVelocityBound
public import Boltzmann.Estimates.ActualSupportLogPowers
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

/-!
# The original incoming-pair velocity logarithmic gain

Locked source: arXiv:2408.07818v3,
Proposition 9.2(1), the incoming pair {1,2} in (9.14), the first case
of (9.21), and (9.15), printed pages 77--78. The fixed-constant convention
is on printed page 14.

The SAME original all-edge/time real Q and arbitrary original fixed-bottom
tuple are used throughout. The complete original real domain D and all
original position/velocity support bounds remain hypotheses. D supplies
the actual atom's strict layer interval, whose closed enlargement has
width exactly the real tau. Incoming proximity is between the literal
bottom slots zero and one and is valid for BOTH C and O atoms.

The actual source bound supplies unscaled L1 without an absolute incoming
speed bound. Its flux gain and translated velocity-ball volume combine
exactly into epsilon^(upsilon*(d+1)), with coefficient tau*sphereMass*c_d.
For epsilon <= 1 this is at most the same coefficient times epsilon^upsilon.
At the displayed threshold depending on d AND FIXED tau, coefficient
absorption gives epsilon^upsilon*B*|log epsilon|. There is no inverse epsilon
factor, normalization of the sphere, or change to the physical dimension:
the d=1 invocation below is solely the existing numeric absorption lemma.

This is only the pointwise-test regular-source incoming-pair case. No other
velocity pair, perpendicular strip, position gain, ambient singular AE
transfer, unrestricted Delta or complete Proposition 9.2 is asserted.
An epsilon-dependent tau requires a separate uniform bound before the
threshold can be made epsilon-independent.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualIncomingVelocityLogGain

open MeasureTheory
open RetainedFixedBottomDisintegration
open scoped ENNReal

noncomputable section

private theorem incoming_factor_eq_power
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (B width upsilon : ℝ) :
    B * epsilon ^ upsilon * width *
        (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (volume (Metric.closedBall (0 : Velocity d) (epsilon ^ upsilon))).toReal =
      (width * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (Estimates.euclideanBallVolumeConstant d).toReal) *
        epsilon ^ (upsilon * ((d : ℝ) + 1)) * B := by
  haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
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
  have exponent : upsilon * ((d : ℝ) + 1) = upsilon + upsilon * (d : ℝ) := by ring
  rw [ballVolume, exponent, Real.rpow_add he]
  ring

/-- Original D and literal incoming-pair proximity give actual unscaled
source L1 and the stronger exact epsilon exponent. No kind or absolute
speed hypothesis is imposed on the atom or the supplied fixed tuple. -/
theorem integrable_and_abs_normalizedIntegral_le_incoming_velocity_coefficient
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
    (upsilon : ℝ) (_hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (fixed : FixedBottomPhase d M) (Cx Cv : ℝ) (centers : M.Edge → Position d)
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
    Integrable Q (retainedFixedBottomKernel schedule presentations epsilon fixed) ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed| ≤
        ((tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
          (Estimates.euclideanBallVolumeConstant d).toReal) *
          epsilon ^ (upsilon * ((d : ℝ) + 1)) * B := by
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
  have low := ActualIncomingVelocityBound.retainedFixedBottom_bound_of_original_incoming_velocity_support
    hd schedule hpath presentations one bottom_shape fixed_shape he fixed Q hQ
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
  exact signed.trans_eq (incoming_factor_eq_power hd he B (tau.1 : ℝ) upsilon)

/-- The incoming pair {1,2}, for either atom kind, satisfies the
coefficient-one epsilon gain at a threshold fixed by d and tau. Every
original fixed tuple, test and support center is still arbitrary. -/
theorem integrable_and_abs_normalizedIntegral_le_incoming_velocity_log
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
      ((tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (Estimates.euclideanBallVolumeConstant d).toReal))))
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
          (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0)).2 -
        (state.1 ((presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)).2‖ ≤
        epsilon ^ upsilon) :
    Integrable Q (retainedFixedBottomKernel schedule presentations epsilon fixed) ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed| ≤
        epsilon ^ upsilon * B * |Real.log epsilon| := by
  let K := (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
    (Estimates.euclideanBallVolumeConstant d).toReal
  have hK : 0 ≤ K := mul_nonneg
    (mul_nonneg (NNReal.coe_nonneg tau.1) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  have heOne : epsilon ≤ 1 := hsmall.trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (zero_le_one.trans (le_max_left 1 K))))
  have exponent : upsilon ≤ upsilon * ((d : ℝ) + 1) := by
    have hdNonnegative : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    nlinarith [mul_nonneg hupsilon.1.le hdNonnegative]
  have power_le : epsilon ^ (upsilon * ((d : ℝ) + 1)) ≤ epsilon ^ upsilon :=
    Real.rpow_le_rpow_of_exponent_ge he heOne exponent
  have explicit := integrable_and_abs_normalizedIntegral_le_incoming_velocity_coefficient
    hd schedule hpath presentations one bottom_shape fixed_shape layers tau he
    upsilon hupsilon fixed Cx Cv centers Q hQ B hB bound support
  refine ⟨explicit.1, explicit.2.trans ?_⟩
  have absorbed := ActualSupportLogPowers.same_epsilon_factor_log_coefficient_absorption
    (d := 1) (B := epsilon ^ upsilon * B) (K := K) (p := 0)
    he (mul_nonneg (Real.rpow_nonneg he.le upsilon) hB) hsmall
  calc
    _ ≤ K * epsilon ^ upsilon * B :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left power_le hK) hB
    _ = (epsilon ^ upsilon * B) * K := by ring
    _ ≤ _ := by
      simpa only [Nat.sub_self, pow_zero, inv_one, one_mul, Real.rpow_zero,
        mul_one, zero_add, Real.rpow_one] using absorbed

end

end Boltzmann.Molecule.ActualIncomingVelocityLogGain
