module

public import Boltzmann.Molecule.ActualOneFixedTopTimeWindowBound
public import Boltzmann.Estimates.ActualSupportLogPowers
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

/-!
# The original one-fixed-TOP time-window epsilon gain


Locked source: arXiv:2408.07818v3,
Proposition 9.2(1), the first condition of (9.14) and its conclusion (9.15),
printed pages 75--78, with the constant convention of printed page 14.

The input is the SAME measurable original all-edge/time real test and an
arbitrary ORIGINAL fixed-top tuple. The support retains the complete
original real time domain D, all original position and velocity bounds,
and the literal actual-clock window |t-tstar| <= epsilon^upsilon. The
exponents Cx, Cv and upsilon are REAL; the paper regime 0<upsilon<1/2 is
retained. Only the original top velocities and the extra clock window are needed
in this upper bound, without replacing D or discarding its order clauses.

The exact coefficient is 4*sphereMass*c and the exact logarithmic exponent
is (d+1)*Cv. Source L1 is DERIVED by the actual-source time-window theorem;
no speed assumption on the supplied fixed tuple is added. At an explicit
dimension-only small-epsilon threshold the coefficient is absorbed into
one additional logarithmic power, with NO inverse epsilon factor or loss
of the epsilon^upsilon gain. The d=1 specialization of the imported purely
numeric absorption lemma only sets its auxiliary inverse factor to one;
the physical dimension and all actual source carriers remain unchanged.

The C angular proof uses the reflected original clock, while O retains
the original clock. The exact source-window theorem has already handled
that change; this proof never substitutes a reflected tuple into D.

This proves the pointwise-test regular-source fixed-TOP time-window branch only,
not the other support cases of (9.14), an ambient essential-supremum
transfer, unrestricted Delta, Proposition 9.7 or Section 6 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOneFixedTopTimeLogGain

open MeasureTheory
open RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

private theorem time_window_factor_eq_log
    {d : ℕ} (hd : 0 < d) {L : ℝ} (hL : 0 < L)
    (epsilon B upsilon Cv : ℝ) :
    B * (L ^ Cv + L ^ Cv) * (2 * epsilon ^ upsilon) *
        (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (volume (Metric.closedBall (0 : Velocity d) (L ^ Cv))).toReal =
      (4 * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (Estimates.euclideanBallVolumeConstant d).toReal) *
        epsilon ^ upsilon * B * L ^ (((d : ℝ) + 1) * Cv) := by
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

/-- Literal original support and the epsilon^upsilon time window give
actual unscaled-source L1 and the exact explicit logarithmic coefficient,
uniformly over EVERY supplied original fixed tuple and time center. -/
theorem integrable_and_abs_normalizedIntegral_le_time_log_coefficient
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (top_shape : ∀ edge : M.Edge, M.IsTopEnd edge ↔
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon) (hlog : 0 < |Real.log epsilon|)
    (upsilon : ℝ) (_hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (fixed : FixedTopPhase d M) (tstar Cx Cv : ℝ) (centers : M.Edge → Position d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B : ℝ) (hB : 0 ≤ B) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) ∧
      |state.2 (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount)) - tstar| ≤
        epsilon ^ upsilon) :
    Integrable Q (retainedFixedTopKernel schedule hpath presentations epsilon fixed) ∧
    |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed| ≤
      (4 * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (Estimates.euclideanBallVolumeConstant d).toReal) *
        epsilon ^ upsilon * B * |Real.log epsilon| ^ (((d : ℝ) + 1) * Cv) := by
  let atom := schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount)
  let first := (presentations atom).topEdgeAtSlot 0
  let second := (presentations atom).topEdgeAtSlot 1
  have projected (state : Definition73AllEdgeRealAssociatedVariables d M)
      (nonzero : Q state ≠ 0) :
      state.2 atom ∈ Set.Icc (tstar - epsilon ^ upsilon) (tstar + epsilon ^ upsilon) ∧
      (state.1 first).2 ∈ Metric.closedBall 0 (|Real.log epsilon| ^ Cv) ∧
      (state.1 second).2 ∈ Metric.closedBall 0 (|Real.log epsilon| ^ Cv) := by
    obtain ⟨_times, edges, window⟩ := support state nonzero
    have window' : |state.2 atom - tstar| ≤ epsilon ^ upsilon := window
    obtain ⟨left, right⟩ := abs_le.mp window'
    refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
    · simpa only [Metric.mem_closedBall, dist_zero_right] using (edges first).2
    · simpa only [Metric.mem_closedBall, dist_zero_right] using (edges second).2
  have low := ActualOneFixedTopTimeWindowBound.retainedFixedTop_bound_of_original_time_support
    hd schedule hpath presentations one top_shape fixed_shape he fixed Q hQ B tstar
    (epsilon ^ upsilon) (|Real.log epsilon| ^ Cv) (|Real.log epsilon| ^ Cv)
    hB (Real.rpow_nonneg he.le upsilon) (Real.rpow_nonneg (abs_nonneg _) Cv)
    (Real.rpow_nonneg (abs_nonneg _) Cv) bound projected
  exact ⟨low.2.1, low.2.2.trans_eq
    (time_window_factor_eq_log hd hlog epsilon B upsilon Cv)⟩

/-- The first case of (9.14) yields the coefficient-one form of (9.15)
for the actual regular retained source, with one extra REAL logarithmic
power. The threshold depends only on dimension, before the fixed tuple,
time center, test, support centers and test bound vary. -/
theorem integrable_and_abs_normalizedIntegral_le_time_log
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (top_shape : ∀ edge : M.Edge, M.IsTopEnd edge ↔
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ Real.exp (-(max 1
      (4 * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (Estimates.euclideanBallVolumeConstant d).toReal))))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (fixed : FixedTopPhase d M) (tstar Cx Cv : ℝ) (centers : M.Edge → Position d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B : ℝ) (hB : 0 ≤ B) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) ∧
      |state.2 (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount)) - tstar| ≤
        epsilon ^ upsilon) :
    Integrable Q (retainedFixedTopKernel schedule hpath presentations epsilon fixed) ∧
    |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed| ≤
      epsilon ^ upsilon * B * |Real.log epsilon| ^ (((d : ℝ) + 1) * Cv + 1) := by
  let K := 4 * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
    (Estimates.euclideanBallVolumeConstant d).toReal
  have logarithm : Real.log epsilon ≤ -(max 1 K) :=
    (Real.log_le_iff_le_exp he).mpr hsmall
  have max_le_log : max 1 K ≤ |Real.log epsilon| :=
    (by linarith : max 1 K ≤ -Real.log epsilon).trans (neg_le_abs _)
  have hlog : 0 < |Real.log epsilon| :=
    lt_of_lt_of_le zero_lt_one ((le_max_left 1 K).trans max_le_log)
  have explicit := integrable_and_abs_normalizedIntegral_le_time_log_coefficient
    hd schedule hpath presentations one top_shape fixed_shape layers tau he hlog
    upsilon hupsilon fixed tstar Cx Cv centers Q hQ B hB bound support
  refine ⟨explicit.1, explicit.2.trans ?_⟩
  have absorbed := ActualSupportLogPowers.same_epsilon_factor_log_coefficient_absorption
    (d := 1) (B := epsilon ^ upsilon * B) (K := K) (p := ((d : ℝ) + 1) * Cv)
    he (mul_nonneg (Real.rpow_nonneg he.le upsilon) hB) hsmall
  calc
    _ = (epsilon ^ upsilon * B) * K *
        |Real.log epsilon| ^ (((d : ℝ) + 1) * Cv) := by dsimp only [K]; ring
    _ ≤ _ := by
      simpa only [Nat.sub_self, pow_zero, inv_one, one_mul] using absorbed

end

end Boltzmann.Molecule.ActualOneFixedTopTimeLogGain
