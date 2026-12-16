module

public import Boltzmann.Molecule.Definition92ActualSecondSerialVelocityBound
public import Boltzmann.Estimates.ActualSupportLogPowers
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

/-!
# The original C-atom second-serial velocity logarithmic gain

Locked source: arXiv:2408.07818v3,
Proposition 9.2(1), the velocity case of (9.14), the normal-component case
of (9.21), and (9.15), printed pages 77--78. The fixed-constant convention
is on printed page 14.

The exact pair is the original second bottom slot and its second top serial
partner, with the actual atom explicitly of kind C. The SAME original
all-edge/time Q and fixed-bottom tuple occur in every retained source.
The complete original real domain D and all original position/velocity
support bounds remain hypotheses. D supplies the actual atom's strict
layer interval; its closed enlargement has width exactly the real tau.

A measurable cutoff and proved actual-source AE equality preserve the
original Q; no universal off-source collision identity is assumed.
The source estimate derives genuine unscaled L1 and bounds the flux by
epsilon^upsilon. Only the second incoming velocity ball is integrated.
Consequently the coefficient is exactly tau*sphereMass*c_d, the real log
exponent is d*Cv, and there is no factor two, speed-sum loss or inverse
epsilon factor. Coefficient absorption adds one logarithmic power at an
explicit threshold depending on d AND FIXED tau, before Q, its bound,
the fixed tuple and support centers vary. The auxiliary numeric d=1
absorption lemma does not change the physical dimension or any carrier.

This is only the pointwise-test regular-source C-atom pair {2,4} case.
No O-atom case, other velocity pair, position case, ambient singular AE
transfer, unrestricted Delta, full Proposition 9.2 or Section 6 claim is
made. In particular an epsilon-dependent tau needs a separate uniform
bound before the threshold can be made epsilon-independent.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSecondSerialVelocityLogGain

open MeasureTheory
open RetainedFixedBottomDisintegration
open scoped ENNReal

noncomputable section

private theorem velocity_factor_eq_log
    {d : ℕ} (hd : 0 < d) {L : ℝ} (hL : 0 < L)
    (epsilon B width upsilon Cv : ℝ) :
    B * epsilon ^ upsilon * width *
        (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (volume (Metric.closedBall (0 : Velocity d) (L ^ Cv))).toReal =
      (width * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (Estimates.euclideanBallVolumeConstant d).toReal) *
        epsilon ^ upsilon * B * L ^ ((d : ℝ) * Cv) := by
  haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have ballVolume :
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
  rw [ballVolume]
  ring

/-- Original D, all-edge support and the literal second serial velocity
jump give actual retained-source L1 and the exact coefficient. The
supplied original fixed tuple has no extra speed or source-law premise. -/
theorem integrable_and_abs_normalizedIntegral_le_second_serial_velocity_log_coefficient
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
    (hC : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .C)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon) (hlog : 0 < |Real.log epsilon|)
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
          (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)).2 -
        (state.1 ((presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 1)).2‖ ≤
        epsilon ^ upsilon) :
    Integrable Q (retainedFixedBottomKernel schedule presentations epsilon fixed) ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed| ≤
        ((tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
          (Estimates.euclideanBallVolumeConstant d).toReal) *
          epsilon ^ upsilon * B * |Real.log epsilon| ^ ((d : ℝ) * Cv) := by
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let second := (presentations atom).bottomEdgeAtSlot 1
  let third := (presentations atom).topEdgeAtSlot 1
  let timeLower := (((layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ)
  let timeUpper := ((layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ)
  have projected (state : Definition73AllEdgeRealAssociatedVariables d M)
      (nonzero : Q state ≠ 0) :
      state.2 atom ∈ Set.Icc timeLower timeUpper ∧
      (state.1 second).2 ∈ Metric.closedBall 0 (|Real.log epsilon| ^ Cv) ∧
      ‖(state.1 second).2 - (state.1 third).2‖ ≤ epsilon ^ upsilon := by
    obtain ⟨times, edges, jump⟩ := support state nonzero
    have window := (mem_definition73RealAssociatedTimeDomain_iff.mp times).1 atom
    refine ⟨⟨window.1.le, window.2.le⟩, ?_, jump⟩
    simpa only [Metric.mem_closedBall, dist_zero_right] using (edges second).2
  have low := ActualSecondSerialVelocityBound.retainedFixedBottom_bound_of_original_second_serial_velocity_support
    hd schedule hpath presentations one bottom_shape fixed_shape (hC := hC) he fixed Q hQ
    B timeLower timeUpper (epsilon ^ upsilon) (|Real.log epsilon| ^ Cv)
    hB (Real.rpow_nonneg he.le upsilon) bound projected
  have intervalWidth : (volume (Set.Icc timeLower timeUpper)).toReal = (tau.1 : ℝ) := by
    have width : timeUpper - timeLower = (tau.1 : ℝ) := by
      dsimp only [timeUpper, timeLower]
      ring
    rw [Real.volume_Icc, width, ENNReal.toReal_ofReal (NNReal.coe_nonneg tau.1)]
  refine ⟨low.2.1, ?_⟩
  have signed := low.2.2
  rw [intervalWidth] at signed
  exact signed.trans_eq
    (velocity_factor_eq_log hd hlog epsilon B (tau.1 : ℝ) upsilon Cv)

/-- At a threshold fixed by d and tau, the same literal C-atom serial-pair
support has coefficient one and one additional real logarithmic power.
The fixed tuple, Q and all external support centers remain arbitrary. -/
theorem integrable_and_abs_normalizedIntegral_le_second_serial_velocity_log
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
    (hC : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .C)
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
          (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)).2 -
        (state.1 ((presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 1)).2‖ ≤
        epsilon ^ upsilon) :
    Integrable Q (retainedFixedBottomKernel schedule presentations epsilon fixed) ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed| ≤
        epsilon ^ upsilon * B * |Real.log epsilon| ^ ((d : ℝ) * Cv + 1) := by
  let K := (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
    (Estimates.euclideanBallVolumeConstant d).toReal
  have logarithm : Real.log epsilon ≤ -(max 1 K) :=
    (Real.log_le_iff_le_exp he).mpr hsmall
  have max_le_log : max 1 K ≤ |Real.log epsilon| :=
    (by linarith : max 1 K ≤ -Real.log epsilon).trans (neg_le_abs _)
  have hlog : 0 < |Real.log epsilon| :=
    lt_of_lt_of_le zero_lt_one ((le_max_left 1 K).trans max_le_log)
  have explicit := integrable_and_abs_normalizedIntegral_le_second_serial_velocity_log_coefficient
    hd schedule hpath presentations one bottom_shape fixed_shape hC layers tau he hlog
    upsilon hupsilon fixed Cx Cv centers Q hQ B hB bound support
  refine ⟨explicit.1, explicit.2.trans ?_⟩
  have absorbed := ActualSupportLogPowers.same_epsilon_factor_log_coefficient_absorption
    (d := 1) (B := epsilon ^ upsilon * B) (K := K) (p := (d : ℝ) * Cv)
    he (mul_nonneg (Real.rpow_nonneg he.le upsilon) hB) hsmall
  calc
    _ = (epsilon ^ upsilon * B) * K * |Real.log epsilon| ^ ((d : ℝ) * Cv) := by
      dsimp only [K]
      ring
    _ ≤ _ := by
      simpa only [Nat.sub_self, pow_zero, inv_one, one_mul] using absorbed

end

end Boltzmann.Molecule.ActualSecondSerialVelocityLogGain
