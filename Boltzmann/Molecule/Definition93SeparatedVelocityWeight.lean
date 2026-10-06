module

public import Boltzmann.Basic.PhaseSpace
public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Order.OrderClosed

/-!
# Literal inverse velocity weights on a separated compact test



The two velocity weights in Proposition 9.3(2), (9.32)--(9.34), printed
pages 79--80 of the locked arXiv:2408.07818v3, are regular on the SAME
test's positive velocity-separation support. Clipping denominators is
used only inside the proof: after multiplication by the original test,
the clipped expression agrees pointwise with the literal weight.

The exponent is an arbitrary natural number k. The later paper consumer
can take k=d-2 in its appropriate dimension regime; this module asserts
no physical interpretation of natural subtraction in lower dimensions.
There is no clock, source law, singular-fiber evaluation, or limit claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.SeparatedVelocityWeight

noncomputable section

/-- The literal product of the two inverse natural velocity powers. -/
def weight {d : ℕ} (k : ℕ) (v1 v7 : Velocity d) (p : PhasePoint d) : ℝ :=
  (‖v7 - p.2‖ ^ k)⁻¹ * (‖v1 - p.2‖ ^ k)⁻¹

/-- A positive separation on the original nonzero test support gives
continuity and compactness of the literal weighted SAME test. -/
theorem continuous_hasCompactSupport_weight_mul {d : ℕ}
    (k : ℕ) (v1 v7 : Velocity d) (eta : ℝ) (positiveEta : 0 < eta)
    (Q : PhasePoint d → ℝ) (continuousQ : Continuous Q)
    (compactQ : HasCompactSupport Q)
    (separated : ∀ p, Q p ≠ 0 →
      eta ≤ ‖v7 - p.2‖ ∧ eta ≤ ‖v1 - p.2‖) :
    Continuous (fun p => weight k v1 v7 p * Q p) ∧
      HasCompactSupport (fun p => weight k v1 v7 p * Q p) := by
  let clipped : PhasePoint d → ℝ := fun p =>
    ((max eta ‖v7 - p.2‖) ^ k)⁻¹ * ((max eta ‖v1 - p.2‖) ^ k)⁻¹
  have lastContinuous : Continuous (fun p : PhasePoint d => max eta ‖v7 - p.2‖) :=
    continuous_const.max (continuous_const.sub continuous_snd).norm
  have firstContinuous : Continuous (fun p : PhasePoint d => max eta ‖v1 - p.2‖) :=
    continuous_const.max (continuous_const.sub continuous_snd).norm
  have lastInverse : Continuous
      (fun p : PhasePoint d => ((max eta ‖v7 - p.2‖) ^ k)⁻¹) :=
    (lastContinuous.pow k).inv₀ (fun p =>
      pow_ne_zero k (ne_of_gt (positiveEta.trans_le (le_max_left eta ‖v7 - p.2‖))))
  have firstInverse : Continuous
      (fun p : PhasePoint d => ((max eta ‖v1 - p.2‖) ^ k)⁻¹) :=
    (firstContinuous.pow k).inv₀ (fun p =>
      pow_ne_zero k (ne_of_gt (positiveEta.trans_le (le_max_left eta ‖v1 - p.2‖))))
  have clippedContinuous : Continuous clipped := lastInverse.mul firstInverse
  have same : (fun p => clipped p * Q p) = (fun p => weight k v1 v7 p * Q p) := by
    funext p
    by_cases zero : Q p = 0
    · simp only [zero, mul_zero]
    · obtain ⟨lastGap, firstGap⟩ := separated p zero
      dsimp only [clipped, weight]
      rw [max_eq_right lastGap, max_eq_right firstGap]
  refine ⟨?_, compactQ.mul_left⟩
  rw [← same]
  exact clippedContinuous.mul continuousQ

/-- The original support gap controls the literal weighted test pointwise.
No continuity, compactness, measurability, or source premise is needed. -/
theorem abs_weight_mul_le {d : ℕ}
    (k : ℕ) (v1 v7 : Velocity d) (eta : ℝ) (positiveEta : 0 < eta)
    (Q : PhasePoint d → ℝ)
    (separated : ∀ p, Q p ≠ 0 →
      eta ≤ ‖v7 - p.2‖ ∧ eta ≤ ‖v1 - p.2‖)
    (p : PhasePoint d) :
    |weight k v1 v7 p * Q p| ≤ (eta ^ k)⁻¹ * (eta ^ k)⁻¹ * |Q p| := by
  by_cases zero : Q p = 0
  · simp only [zero, mul_zero, abs_zero, le_refl]
  · obtain ⟨lastGap, firstGap⟩ := separated p zero
    have lastBound : (‖v7 - p.2‖ ^ k)⁻¹ ≤ (eta ^ k)⁻¹ :=
      inv_anti₀ (pow_pos positiveEta k) (pow_le_pow_left₀ positiveEta.le lastGap k)
    have firstBound : (‖v1 - p.2‖ ^ k)⁻¹ ≤ (eta ^ k)⁻¹ :=
      inv_anti₀ (pow_pos positiveEta k) (pow_le_pow_left₀ positiveEta.le firstGap k)
    have lastNonnegative : 0 ≤ (‖v7 - p.2‖ ^ k)⁻¹ :=
      inv_nonneg.mpr (pow_nonneg (norm_nonneg _) k)
    have firstNonnegative : 0 ≤ (‖v1 - p.2‖ ^ k)⁻¹ :=
      inv_nonneg.mpr (pow_nonneg (norm_nonneg _) k)
    have capNonnegative : 0 ≤ (eta ^ k)⁻¹ :=
      inv_nonneg.mpr (pow_nonneg positiveEta.le k)
    have weightNonnegative : 0 ≤ weight k v1 v7 p :=
      mul_nonneg lastNonnegative firstNonnegative
    have weightBound : weight k v1 v7 p ≤ (eta ^ k)⁻¹ * (eta ^ k)⁻¹ :=
      mul_le_mul lastBound firstBound firstNonnegative capNonnegative
    rw [abs_mul, abs_of_nonneg weightNonnegative]
    exact mul_le_mul_of_nonneg_right weightBound (abs_nonneg (Q p))

end

end Boltzmann.Molecule.SeparatedVelocityWeight
