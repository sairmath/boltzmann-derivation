module

public import Boltzmann.Molecule.ActualOneFixedTopTimeWindowBound
public import Boltzmann.Estimates.ActualSupportLogPowers
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

/-!
# The event-free layer bound for the actual fixed-TOP source


Locked Proposition 9.1(2), (9.5), and the far branch prerequisite for
Proposition 9.2(4), (9.20), complete printed pages 75--78. The SAME
measurable original all-edge/signed-time real test and EVERY supplied
original fixed-top tuple are retained. Literal original D implies the
closed layer window centered at (layer-1/2)*tau, of half-width tau/2.
No epsilon-sized event or other support restriction is added.

The actual C reflected-clock and O unchanged-clock cases are already
proved by the top time-window provider. Its finite native majorant and
positive original normalization derive unscaled source L1. Native ball
volume gives coefficient 2*tau*sphereMass*c_d and exponent (d+1)*Cv;
both original support exponents remain arbitrary REAL numbers. All
original phase boxes remain in the premise, although Cx is not needed
in this bound. No separate fixed-speed assumption is introduced.

The optional coefficient-one form uses a threshold fixed by d and the
real tau and adds only one logarithmic power. Its numeric d=1 absorption
call removes an auxiliary inverse factor, not the physical dimension.
An epsilon-dependent tau needs its own uniform bound. This is not an
epsilon^upsilon gain, a weighted estimate, an own-ambient-norm theorem,
a source law assumption, a physical profile claim or full P9.2.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOneFixedTopLayerBound

open MeasureTheory RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

/-- Original D and all original phase boxes give event-free source L1
and the exact layer coefficient at every original fixed-top tuple. -/
theorem integrable_and_abs_normalizedIntegral_le_layer_log_coefficient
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
    {epsilon : ℝ} (he : 0 < epsilon) (hlog : 0 < |Real.log epsilon|)
    (fixed : FixedTopPhase d M) (Cx Cv : ℝ) (centers : M.Edge → Position d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B : ℝ) (hB : 0 ≤ B) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      ∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) :
    Integrable Q (retainedFixedTopKernel schedule hpath presentations epsilon fixed) ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed| ≤
        (2 * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
          (Estimates.euclideanBallVolumeConstant d).toReal) *
          B * |Real.log epsilon| ^ (((d : ℝ) + 1) * Cv) := by
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let first := (presentations atom).topEdgeAtSlot 0
  let second := (presentations atom).topEdgeAtSlot 1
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
  have low := ActualOneFixedTopTimeWindowBound.retainedFixedTop_bound_of_original_time_support
    hd schedule hpath presentations one top_shape fixed_shape he fixed Q hQ B timeCenter
    ((tau.1 : ℝ) / 2) (|Real.log epsilon| ^ Cv) (|Real.log epsilon| ^ Cv)
    hB (div_nonneg (NNReal.coe_nonneg tau.1) (by norm_num))
    (Real.rpow_nonneg (abs_nonneg _) Cv) (Real.rpow_nonneg (abs_nonneg _) Cv)
    bound projected
  haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have ballVolume :
      (volume (Metric.closedBall (0 : Velocity d) (|Real.log epsilon| ^ Cv))).toReal =
        (Estimates.euclideanBallVolumeConstant d).toReal *
          |Real.log epsilon| ^ ((d : ℝ) * Cv) := by
    rw [EuclideanSpace.volume_closedBall (Fin d) (0 : Velocity d)
      (|Real.log epsilon| ^ Cv), Fintype.card_fin]
    change ((ENNReal.ofReal (|Real.log epsilon| ^ Cv)) ^ d *
      Estimates.euclideanBallVolumeConstant d).toReal = _
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hlog.le Cv),
      ← Real.rpow_mul_natCast hlog.le Cv d, mul_comm Cv (d : ℝ)]
    exact mul_comm _ _
  refine ⟨low.2.1, low.2.2.trans_eq ?_⟩
  have exponent : ((d : ℝ) + 1) * Cv = Cv + (d : ℝ) * Cv := by ring
  rw [ballVolume, exponent, Real.rpow_add hlog]
  ring

/-- At the explicit d-and-tau threshold, the event-free layer bound has
coefficient one and one extra real logarithmic power, but no epsilon gain. -/
theorem integrable_and_abs_normalizedIntegral_le_layer_log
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
      (2 * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (Estimates.euclideanBallVolumeConstant d).toReal))))
    (fixed : FixedTopPhase d M) (Cx Cv : ℝ) (centers : M.Edge → Position d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B : ℝ) (hB : 0 ≤ B) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      ∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) :
    Integrable Q (retainedFixedTopKernel schedule hpath presentations epsilon fixed) ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed| ≤
        B * |Real.log epsilon| ^ (((d : ℝ) + 1) * Cv + 1) := by
  let K := 2 * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
    (Estimates.euclideanBallVolumeConstant d).toReal
  have logarithm : Real.log epsilon ≤ -(max 1 K) :=
    (Real.log_le_iff_le_exp he).mpr hsmall
  have max_le_log : max 1 K ≤ |Real.log epsilon| :=
    (by linarith : max 1 K ≤ -Real.log epsilon).trans (neg_le_abs _)
  have hlog : 0 < |Real.log epsilon| :=
    lt_of_lt_of_le zero_lt_one ((le_max_left 1 K).trans max_le_log)
  have explicit := integrable_and_abs_normalizedIntegral_le_layer_log_coefficient
    hd schedule hpath presentations one top_shape fixed_shape layers tau he hlog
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

end Boltzmann.Molecule.ActualOneFixedTopLayerBound
