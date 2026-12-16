module

public import Boltzmann.Molecule.Definition92ActualAngularPositionReadbacks

/-!
# Two original contact times and relative velocity

Source: the locked arXiv:2408.07818v3,
Proposition 9.3(1), equation (9.29), complete printed pages 78--79.

Subtracting the two literal contact errors gives the exact time-gap
estimate, with no rounding of epsilon or of the real times. Division
requires an explicitly positive lower bound for the absolute time gap.
For a literal non-anchor C/O angular phase, the first contact estimate is
derived from the existing simultaneous transported-position readback;
the second contact remains an explicit geometric premise.

These are pointwise geometry statements only. They do not supply the
two-atom source decomposition, the collision indicator, wedge volumes,
the paper's quantitative gain, or Proposition 9.3. In particular, the O
serial exclusion required for a gain is not removed by these inequalities.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TwoContactTimeSeparation

noncomputable section

/-- The exact triangle inequality behind (9.29), for the original two
contact errors and the same intermediate phase. The contact hypotheses
themselves retain the radius; no sign or ordering of the times is used. -/
theorem time_gap_mul_relative_velocity_le
    {d : ℕ} (x₁ xⱼ x₇ : Position d) (v₁ vⱼ v₇ : Velocity d)
    (t₁ t₂ epsilon : ℝ)
    (contact₁ : ‖xⱼ - x₁ + t₁ • (vⱼ - v₁)‖ ≤ epsilon)
    (contact₂ : ‖xⱼ - x₇ + t₂ • (vⱼ - v₇)‖ ≤ epsilon) :
    |t₂ - t₁| * ‖vⱼ - v₁‖ ≤
      2 * epsilon + ‖x₁ - x₇‖ + |t₂| * ‖v₁ - v₇‖ := by
  let error₁ : Position d := xⱼ - x₁ + t₁ • (vⱼ - v₁)
  let error₂ : Position d := xⱼ - x₇ + t₂ • (vⱼ - v₇)
  have decomposition : (t₂ - t₁) • (vⱼ - v₁) =
      error₂ - error₁ - (x₁ - x₇) - t₂ • (v₁ - v₇) := by
    dsimp only [error₁, error₂]
    module
  calc
    |t₂ - t₁| * ‖vⱼ - v₁‖ = ‖(t₂ - t₁) • (vⱼ - v₁)‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    _ = ‖error₂ - error₁ - (x₁ - x₇) - t₂ • (v₁ - v₇)‖ :=
      congrArg norm decomposition
    _ ≤ ‖error₂ - error₁ - (x₁ - x₇)‖ + ‖t₂ • (v₁ - v₇)‖ :=
      norm_sub_le _ _
    _ ≤ (‖error₂ - error₁‖ + ‖x₁ - x₇‖) + ‖t₂ • (v₁ - v₇)‖ := by
      have h := norm_sub_le (error₂ - error₁) (x₁ - x₇)
      linarith
    _ ≤ ((‖error₂‖ + ‖error₁‖) + ‖x₁ - x₇‖) + ‖t₂ • (v₁ - v₇)‖ := by
      have h := norm_sub_le error₂ error₁
      linarith
    _ ≤ ((epsilon + epsilon) + ‖x₁ - x₇‖) + ‖t₂ • (v₁ - v₇)‖ := by
      have h₂ : ‖error₂‖ ≤ epsilon := contact₂
      have h₁ : ‖error₁‖ ≤ epsilon := contact₁
      linarith
    _ = 2 * epsilon + ‖x₁ - x₇‖ + |t₂| * ‖v₁ - v₇‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      ring

/-- A strictly positive time-gap lower bound can be divided out. This
does not replace the endpoint or contact terms by asymptotic constants. -/
theorem relative_velocity_le_of_positive_time_gap
    {d : ℕ} (x₁ xⱼ x₇ : Position d) (v₁ vⱼ v₇ : Velocity d)
    (t₁ t₂ epsilon gap : ℝ)
    (contact₁ : ‖xⱼ - x₁ + t₁ • (vⱼ - v₁)‖ ≤ epsilon)
    (contact₂ : ‖xⱼ - x₇ + t₂ • (vⱼ - v₇)‖ ≤ epsilon)
    (gap_pos : 0 < gap) (separated : gap ≤ |t₂ - t₁|) :
    ‖vⱼ - v₁‖ ≤
      (2 * epsilon + ‖x₁ - x₇‖ + |t₂| * ‖v₁ - v₇‖) / gap := by
  apply (le_div_iff₀ gap_pos).mpr
  calc
    ‖vⱼ - v₁‖ * gap = gap * ‖vⱼ - v₁‖ := mul_comm _ _
    _ ≤ |t₂ - t₁| * ‖vⱼ - v₁‖ :=
      mul_le_mul_of_nonneg_right separated (norm_nonneg _)
    _ ≤ 2 * epsilon + ‖x₁ - x₇‖ + |t₂| * ‖v₁ - v₇‖ :=
      time_gap_mul_relative_velocity_le x₁ xⱼ x₇ v₁ vⱼ v₇
        t₁ t₂ epsilon contact₁ contact₂

/-- On the actual C/O angular input, derive the first contact from the
literal selected second input or serial output, and retain the supplied
second contact with the original seventh phase. No source-AE restriction
or independently chosen serial output is used. -/
theorem angular_time_gap_mul_relative_velocity_le
    {d : ℕ} (kind : AtomKind) (epsilon : ℝ) (epsilon_nonneg : 0 ≤ epsilon)
    (z₁ z₇ : PhasePoint d) (t₁ t₂ : ℝ)
    (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d)
    (phase : PhasePoint d)
    (member :
      let z₂ : PhasePoint d :=
        (z₁.1 + t₁ • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)
      let q := definition73SerialOutput kind epsilon (t₁, (z₁, z₂))
      phase = z₂ ∨ phase = q.1 ∨ phase = q.2)
    (contact₂ : ‖phase.1 - z₇.1 + t₂ • (phase.2 - z₇.2)‖ ≤ epsilon) :
    |t₂ - t₁| * ‖phase.2 - z₁.2‖ ≤
      2 * epsilon + ‖z₁.1 - z₇.1‖ + |t₂| * ‖z₁.2 - z₇.2‖ := by
  let z₂ : PhasePoint d :=
    (z₁.1 + t₁ • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)
  let q := definition73SerialOutput kind epsilon (t₁, (z₁, z₂))
  let common : Position d := z₁.1 + t₁ • z₁.2
  have positions := ActualAngularPositionReadbacks.serialOutput_angular_transported_positions
    kind epsilon z₁ t₁ omega v₂
  have endpoint : phase.1 + t₁ • phase.2 = common ∨
      phase.1 + t₁ • phase.2 = common - epsilon • (omega : Velocity d) := by
    change phase = z₂ ∨ phase = q.1 ∨ phase = q.2 at member
    rcases member with rfl | rfl | rfl
    · exact Or.inr positions.1
    · exact Or.inl positions.2.1
    · exact Or.inr positions.2.2
  have contact₁ : ‖phase.1 - z₁.1 + t₁ • (phase.2 - z₁.2)‖ ≤ epsilon := by
    have difference : phase.1 - z₁.1 + t₁ • (phase.2 - z₁.2) =
        (phase.1 + t₁ • phase.2) - common := by
      dsimp only [common]
      module
    rw [difference]
    rcases endpoint with coincident | displaced
    · rw [coincident, sub_self, norm_zero]
      exact epsilon_nonneg
    · rw [displaced, show (common - epsilon • (omega : Velocity d)) - common =
          -(epsilon • (omega : Velocity d)) by abel,
        norm_neg, norm_smul, Real.norm_eq_abs, HardSphere.CollisionNormal.norm_coe,
        mul_one, abs_of_nonneg epsilon_nonneg]
  exact time_gap_mul_relative_velocity_le z₁.1 phase.1 z₇.1
    z₁.2 phase.2 z₇.2 t₁ t₂ epsilon contact₁ contact₂

end

end Boltzmann.Molecule.TwoContactTimeSeparation
