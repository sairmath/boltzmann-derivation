module

public import Boltzmann.Molecule.Definition93TwoContactTimeSeparation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The literal epsilon-power consequence of two original contacts

Locked arXiv:2408.07818v3, Proposition 9.3(1),
equation (9.29) and the paragraph following it, printed pages 78--79.

The two original contact errors, endpoint position/velocity proximity,
the bound on the SECOND signed time, and the positive time-gap lower bound
give the explicit coefficient (3 + T) and REAL power epsilon^(1 - 2 upsilon).
The only power comparison is epsilon <= epsilon^(1 - upsilon), for
epsilon in (0,1] and upsilon nonnegative. Division uses the strictly
positive literal power epsilon^upsilon; no integer-rounded exponent or
unquantified asymptotic error replaces the original hypotheses.

The angular consumer derives the first contact through the existing
original C/O angular readback and keeps the actual second contact.
These are pointwise bounds only: no source law, volume gain, forbidden-O
pair removal, two-atom cutting equality or full Proposition 9.3 is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TwoContactVelocityGain

open TwoContactTimeSeparation

noncomputable section

private theorem contact_error_ratio_le
    {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (upsilon T : ℝ) (hupsilon : 0 ≤ upsilon) :
    (2 * epsilon + epsilon ^ (1 - upsilon) + T * epsilon ^ (1 - upsilon)) /
        epsilon ^ upsilon ≤
      (3 + T) * epsilon ^ (1 - 2 * upsilon) := by
  have gap_pos : 0 < epsilon ^ upsilon := Real.rpow_pos_of_pos he _
  have epsilon_le_radius : epsilon ≤ epsilon ^ (1 - upsilon) := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge he heOne
        (by linarith : 1 - upsilon ≤ (1 : ℝ)))
  have quotient : epsilon ^ (1 - upsilon) / epsilon ^ upsilon =
      epsilon ^ (1 - 2 * upsilon) := by
    rw [← Real.rpow_sub he (1 - upsilon) upsilon]
    congr 1
    ring
  calc
    _ ≤ ((3 + T) * epsilon ^ (1 - upsilon)) / epsilon ^ upsilon := by
      apply div_le_div_of_nonneg_right _ gap_pos.le
      nlinarith [epsilon_le_radius]
    _ = (3 + T) * epsilon ^ (1 - 2 * upsilon) := by
      rw [mul_div_assoc, quotient]

/-- The explicit velocity estimate from the TWO original contact errors.
No positivity or ordering of either time is assumed, and T's nonnegativity
is derived from its actual absolute-time bound. -/
theorem relative_velocity_le_epsilon_power
    {d : ℕ} (x₁ xⱼ x₇ : Position d) (v₁ vⱼ v₇ : Velocity d)
    (t₁ t₂ : ℝ) {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (upsilon T : ℝ) (hupsilon : 0 ≤ upsilon)
    (contact₁ : ‖xⱼ - x₁ + t₁ • (vⱼ - v₁)‖ ≤ epsilon)
    (contact₂ : ‖xⱼ - x₇ + t₂ • (vⱼ - v₇)‖ ≤ epsilon)
    (positions : ‖x₁ - x₇‖ ≤ epsilon ^ (1 - upsilon))
    (velocities : ‖v₁ - v₇‖ ≤ epsilon ^ (1 - upsilon))
    (timeBound : |t₂| ≤ T) (separated : epsilon ^ upsilon ≤ |t₂ - t₁|) :
    ‖vⱼ - v₁‖ ≤ (3 + T) * epsilon ^ (1 - 2 * upsilon) := by
  have gap_pos : 0 < epsilon ^ upsilon := Real.rpow_pos_of_pos he _
  have hT : 0 ≤ T := (abs_nonneg t₂).trans timeBound
  have time_velocity : |t₂| * ‖v₁ - v₇‖ ≤ T * epsilon ^ (1 - upsilon) :=
    mul_le_mul timeBound velocities (norm_nonneg _) hT
  calc
    _ ≤ (2 * epsilon + ‖x₁ - x₇‖ + |t₂| * ‖v₁ - v₇‖) / epsilon ^ upsilon :=
      relative_velocity_le_of_positive_time_gap x₁ xⱼ x₇ v₁ vⱼ v₇
        t₁ t₂ epsilon (epsilon ^ upsilon) contact₁ contact₂ gap_pos separated
    _ ≤ (2 * epsilon + epsilon ^ (1 - upsilon) +
        T * epsilon ^ (1 - upsilon)) / epsilon ^ upsilon := by
      apply div_le_div_of_nonneg_right _ gap_pos.le
      linarith
    _ ≤ _ := contact_error_ratio_le he heOne upsilon T hupsilon

/-- Literal angular phases supply the first contact through the existing
C/O theorem; the second contact and both endpoint-proximity bounds remain
the actual original geometric hypotheses, with no source-AE substitution. -/
theorem angular_relative_velocity_le_epsilon_power
    {d : ℕ} (kind : AtomKind) {epsilon : ℝ}
    (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (z₁ z₇ : PhasePoint d) (t₁ t₂ : ℝ)
    (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d)
    (phase : PhasePoint d) (upsilon T : ℝ) (hupsilon : 0 ≤ upsilon)
    (member :
      let z₂ : PhasePoint d :=
        (z₁.1 + t₁ • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)
      let q := definition73SerialOutput kind epsilon (t₁, (z₁, z₂))
      phase = z₂ ∨ phase = q.1 ∨ phase = q.2)
    (contact₂ : ‖phase.1 - z₇.1 + t₂ • (phase.2 - z₇.2)‖ ≤ epsilon)
    (positions : ‖z₁.1 - z₇.1‖ ≤ epsilon ^ (1 - upsilon))
    (velocities : ‖z₁.2 - z₇.2‖ ≤ epsilon ^ (1 - upsilon))
    (timeBound : |t₂| ≤ T) (separated : epsilon ^ upsilon ≤ |t₂ - t₁|) :
    ‖phase.2 - z₁.2‖ ≤ (3 + T) * epsilon ^ (1 - 2 * upsilon) := by
  have gap_pos : 0 < epsilon ^ upsilon := Real.rpow_pos_of_pos he _
  have hT : 0 ≤ T := (abs_nonneg t₂).trans timeBound
  have time_velocity : |t₂| * ‖z₁.2 - z₇.2‖ ≤ T * epsilon ^ (1 - upsilon) :=
    mul_le_mul timeBound velocities (norm_nonneg _) hT
  have exactContact := angular_time_gap_mul_relative_velocity_le
    kind epsilon he.le z₁ z₇ t₁ t₂ omega v₂ phase member contact₂
  have divided : ‖phase.2 - z₁.2‖ ≤
      (2 * epsilon + ‖z₁.1 - z₇.1‖ + |t₂| * ‖z₁.2 - z₇.2‖) /
        epsilon ^ upsilon := by
    apply (le_div_iff₀ gap_pos).mpr
    calc
      _ = epsilon ^ upsilon * ‖phase.2 - z₁.2‖ := mul_comm _ _
      _ ≤ |t₂ - t₁| * ‖phase.2 - z₁.2‖ :=
        mul_le_mul_of_nonneg_right separated (norm_nonneg _)
      _ ≤ _ := exactContact
  calc
    _ ≤ _ := divided
    _ ≤ (2 * epsilon + epsilon ^ (1 - upsilon) +
        T * epsilon ^ (1 - upsilon)) / epsilon ^ upsilon := by
      apply div_le_div_of_nonneg_right _ gap_pos.le
      linarith
    _ ≤ _ := contact_error_ratio_le he heOne upsilon T hupsilon

end

end Boltzmann.Molecule.TwoContactVelocityGain
