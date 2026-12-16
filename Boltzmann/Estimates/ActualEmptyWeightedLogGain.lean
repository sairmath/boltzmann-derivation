module

public import Boltzmann.Molecule.Definition92ActualEmptyWeightedBound
public import Boltzmann.Estimates.ActualSupportLogPowers

/-!
# The original empty-end near/far logarithmic gain

Locked source: arXiv:2408.07818v3,
Proposition 9.2(3), equations (9.18)--(9.19), and its complete proof on
printed pages 77--78, with the fixed-constant convention of page 14.

The weight uses the explicit near-CLOSED convention: one on the closed
ball of radius epsilon^(1-upsilon), and epsilon^upsilon outside it. The
observable is the SAME original all-star/time real Q, with pointwise bound
and support. Its weighted actual-source integrability comes from the
proved weighted empty-source theorem, not an assumed L1 or source law.

The two volume terms are computed exactly. Positive dimension and
0<upsilon<1/2 give the near epsilon gain. The assumption Cx>=0 is used
explicitly to enlarge the logarithmic exponent; Cv is any real number.
The coefficient 2*c_d^2 is absorbed at a dimension-only threshold, uniform
in the original test, its bound, both position centers and the exponents.
The original natural-power inverse epsilon factor and the real-power gain
remain a PRODUCT: no unproved identification of those powers is made.

This is the pointwise-test regular-source weighted empty-end case. No
equivalence of the overlapping boundary clauses in the printed weight,
ambient-to-collision AE transfer, unrestricted Delta, or complete
Proposition 9.2 or Section 6 conclusion is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualEmptyWeightedLogGain

open Classical MeasureTheory
open scoped ENNReal

noncomputable section

/-- The actual near-closed weighted empty-source observable is integrable
and gains epsilon^upsilon, with coefficient one after a dimension-only
threshold. All original star coordinates and real support exponents are
retained; Cx is nonnegative and Cv need not be. -/
theorem integrable_and_abs_associatedIntegral_le_log_gain
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (edge : M.Edge) (only : ∀ other : M.Edge, other = edge)
    (empty : M.edgeForm edge = .emptyEnd) (zero : M.atomCount = 0)
    {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ Real.exp
      (-(max 1 (2 * (Estimates.euclideanBallVolumeConstant d).toReal ^ 2))))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (Cx Cv : ℝ) (hCx : 0 ≤ Cx) (centers : M.Edge → Position d)
    (externalCenter : Position d)
    (Q : Definition73RealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B : ℝ) (hB : 0 ≤ B) (bound : ∀ input, |Q input| ≤ B)
    (support : ∀ input, Q input ≠ 0 → ∀ star : Definition73StarEdge M,
      ‖(input.1 star).1 - centers star.1‖ ≤ |Real.log epsilon| ^ Cx ∧
      ‖(input.1 star).2‖ ≤ |Real.log epsilon| ^ Cv) :
    let star : Definition73StarEdge M :=
      ⟨edge, (M.mem_starEdges edge).mpr (Or.inr (Or.inr empty))⟩
    let W : Definition73RealAssociatedVariables d M → ℝ := fun input =>
      if ‖(input.1 star).1 - externalCenter‖ ≤ epsilon ^ (1 - upsilon)
        then 1 else epsilon ^ upsilon
    Integrable (fun input => W input * Q input)
        (schedule.definition73FullRegularAssociatedMeasure
          (ActualEmptyEndSource.isFull edge only empty) hpath presentations epsilon) ∧
      |schedule.definition73FullRegularAssociatedIntegral
        (ActualEmptyEndSource.isFull edge only empty) hpath presentations epsilon
        (fun input => W input * Q input)| ≤
        (epsilon ^ (d - 1))⁻¹ * epsilon ^ upsilon * B *
          |Real.log epsilon| ^ ((d : ℝ) * (Cx + Cv) + 1) := by
  let c : ℝ := (Estimates.euclideanBallVolumeConstant d).toReal
  let K : ℝ := 2 * c ^ 2
  let L : ℝ := |Real.log epsilon|
  let a : ℝ := epsilon ^ upsilon
  let p : ℝ := (d : ℝ) * (Cx + Cv)
  have logarithm : Real.log epsilon ≤ -(max 1 K) :=
    (Real.log_le_iff_le_exp he).mpr hsmall
  have max_le_log : max 1 K ≤ L :=
    (by linarith : max 1 K ≤ -Real.log epsilon).trans (neg_le_abs _)
  have hLone : 1 ≤ L := (le_max_left 1 K).trans max_le_log
  have hL : 0 < L := zero_lt_one.trans_le hLone
  have epsilonLeOne : epsilon ≤ 1 := by
    apply hsmall.trans
    apply Real.exp_le_one_iff.mpr
    exact neg_nonpos.mpr (zero_le_one.trans (le_max_left 1 _))
  have aNonnegative : 0 ≤ a := Real.rpow_nonneg he.le upsilon
  have aLeOne : a ≤ 1 := Real.rpow_le_one he.le epsilonLeOne hupsilon.1.le
  let star : Definition73StarEdge M :=
    ⟨edge, (M.mem_starEdges edge).mpr (Or.inr (Or.inr empty))⟩
  have projected (input : Definition73RealAssociatedVariables d M)
      (nonzero : Q input ≠ 0) :
      (input.1 star).1 ∈ Metric.closedBall (centers edge) (L ^ Cx) ∧
        (input.1 star).2 ∈ Metric.closedBall (0 : Velocity d) (L ^ Cv) := by
    simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using
      support input nonzero star
  have result := ActualEmptyWeightedBound.lintegral_integrable_and_abs_associatedIntegral_le
    schedule hpath presentations edge only empty zero epsilon B (centers edge)
    (L ^ Cx) (L ^ Cv) externalCenter (epsilon ^ (1 - upsilon)) a
    (Real.rpow_nonneg he.le (1 - upsilon)) aNonnegative aLeOne hB hQ bound projected
  have volumePower {base : ℝ} (positive : 0 < base)
      (center : Position d) (exponent : ℝ) :
      (volume (Metric.closedBall center (base ^ exponent))).toReal =
        c * base ^ ((d : ℝ) * exponent) := by
    haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    rw [EuclideanSpace.volume_closedBall (Fin d) center (base ^ exponent),
      Fintype.card_fin]
    change ((ENNReal.ofReal (base ^ exponent)) ^ d *
      Estimates.euclideanBallVolumeConstant d).toReal = _
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (Real.rpow_nonneg positive.le exponent),
      ← Real.rpow_mul_natCast positive.le exponent d, mul_comm exponent (d : ℝ)]
    exact mul_comm _ _
  have dimensionOne : (1 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt hd)
  have complementNonnegative : 0 ≤ 1 - upsilon := by linarith [hupsilon.2]
  have nearExponent : upsilon ≤ (d : ℝ) * (1 - upsilon) := by
    calc
      upsilon ≤ 1 - upsilon := by linarith [hupsilon.2]
      _ = 1 * (1 - upsilon) := (one_mul _).symm
      _ ≤ (d : ℝ) * (1 - upsilon) :=
        mul_le_mul_of_nonneg_right dimensionOne complementNonnegative
  have nearGain : epsilon ^ ((d : ℝ) * (1 - upsilon)) ≤ a :=
    Real.rpow_le_rpow_of_exponent_ge he epsilonLeOne nearExponent
  have logExponent : (d : ℝ) * Cv ≤ p :=
    mul_le_mul_of_nonneg_left (by linarith : Cv ≤ Cx + Cv) (Nat.cast_nonneg d)
  have logGain : L ^ ((d : ℝ) * Cv) ≤ L ^ p :=
    Real.rpow_le_rpow_of_exponent_le hLone logExponent
  have nearProduct :
      epsilon ^ ((d : ℝ) * (1 - upsilon)) * L ^ ((d : ℝ) * Cv) ≤ a * L ^ p := by
    calc
      _ ≤ a * L ^ ((d : ℝ) * Cv) :=
        mul_le_mul_of_nonneg_right nearGain (Real.rpow_nonneg hL.le _)
      _ ≤ a * L ^ p := mul_le_mul_of_nonneg_left logGain aNonnegative
  have sumBound :
      epsilon ^ ((d : ℝ) * (1 - upsilon)) * L ^ ((d : ℝ) * Cv) + a * L ^ p ≤
        2 * (a * L ^ p) := by
    calc
      _ ≤ a * L ^ p + a * L ^ p := add_le_add nearProduct (le_refl (a * L ^ p))
      _ = _ := by ring
  have powerProduct : L ^ ((d : ℝ) * Cv) * L ^ ((d : ℝ) * Cx) = L ^ p := by
    rw [← Real.rpow_add hL]
    congr 1
    dsimp only [p]
    ring
  have phaseBound :
      B * (volume (Metric.closedBall (0 : Velocity d) (L ^ Cv))).toReal *
          ((volume (Metric.closedBall externalCenter (epsilon ^ (1 - upsilon)))).toReal +
            a * (volume (Metric.closedBall (centers edge) (L ^ Cx))).toReal) ≤
        a * B * K * L ^ p := by
    rw [volumePower hL (0 : Velocity d) Cv,
      volumePower he externalCenter (1 - upsilon), volumePower hL (centers edge) Cx]
    calc
      _ = B * c ^ 2 *
          (epsilon ^ ((d : ℝ) * (1 - upsilon)) * L ^ ((d : ℝ) * Cv) + a * L ^ p) := by
        rw [← powerProduct]
        ring
      _ ≤ B * c ^ 2 * (2 * (a * L ^ p)) :=
        mul_le_mul_of_nonneg_left sumBound (mul_nonneg hB (sq_nonneg c))
      _ = a * B * K * L ^ p := by dsimp only [K]; ring
  have inverseNonnegative : 0 ≤ (epsilon ^ (d - 1))⁻¹ :=
    inv_nonneg.mpr (pow_nonneg he.le _)
  have absorbed := ActualSupportLogPowers.same_epsilon_factor_log_coefficient_absorption
    (d := d) (B := a * B) (K := K) (p := p)
    he (mul_nonneg aNonnegative hB) hsmall
  refine ⟨result.2.1, result.2.2.trans ?_⟩
  rw [abs_of_nonneg inverseNonnegative]
  calc
    _ ≤ (epsilon ^ (d - 1))⁻¹ * (a * B * K * L ^ p) :=
      mul_le_mul_of_nonneg_left phaseBound inverseNonnegative
    _ = (epsilon ^ (d - 1))⁻¹ * (a * B) * K * L ^ p := by ring
    _ ≤ (epsilon ^ (d - 1))⁻¹ * (a * B) * L ^ (p + 1) := absorbed
    _ = _ := by dsimp only [a, L, p]; ring

end

end Boltzmann.Molecule.ActualEmptyWeightedLogGain
