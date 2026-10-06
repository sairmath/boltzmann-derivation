module

public import Boltzmann.Molecule.Definition93OriginalLayerContactVelocityGain

/-!
# Original-layer constants in the small-axis, small-speed contact branch

Locked arXiv:2408.07818v3,
Proposition 9.3(1), complete printed pages 78--79, the small-axis branch
following (9.28) and the deduction from (9.22)--(9.29).

The ORIGINAL time domain supplies T = max(1, ellHi) * tau, including
signed times and layer zero. An axis shorter than delta/2 and relative
speed satisfying (2*max(1,T))*norm(v1-v7) < delta imply BOTH endpoint
distances are strictly below delta. The coefficient cannot be replaced
by one: the position estimate explicitly uses the original first time.

At delta = epsilon^(1-upsilon), the literal alternative (9.22) therefore
forces the original time gap. The existing actual angular contact
theorem derives the first contact and gives the exact second-contact
velocity bound with coefficient 3+T and real exponent 1-2*upsilon.
Original labels, signed clocks, epsilon and the second contact remain.

Allowed phase membership is explicit: the incoming second phase, the
first output for C only, or the second output. No O first-output volume
gain, source integral, time-bound assumption, endpoint-proximity premise,
first-contact premise, mixed-fixed cutting law or full P9.3 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalLayerSmallAxisVelocityGain

noncomputable section

/-- The literal original time bound controls the drift from the small
axis to both endpoints, with the necessary comparison constant retained. -/
theorem endpoint_proximity_of_small_axis_scaled_speed
    {M : RawIncidence} {d : ℕ}
    (layers : LayerData M) (tau : PositiveLayerWidth) (first : M.Atom)
    (times : Definition73RealAtomTimes M)
    (domain : times ∈ definition73RealAssociatedTimeDomain layers tau)
    (z₁ z₇ : PhasePoint d) (delta : ℝ)
    (small_axis : ‖z₁.1 - z₇.1 + times first • (z₁.2 - z₇.2)‖ < delta / 2)
    (small_speed :
      (2 * max 1 (max 1 (layers.bounds.ellHi : ℝ) * (tau.1 : ℝ))) *
        ‖z₁.2 - z₇.2‖ < delta) :
    ‖z₁.1 - z₇.1‖ < delta ∧ ‖z₁.2 - z₇.2‖ < delta := by
  let T : ℝ := max 1 (layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)
  let K : ℝ := max 1 T
  have time_bound : |times first| ≤ T :=
    OriginalLayerContactVelocityGain.abs_time_le_original_layer_bound
      layers tau domain first
  have one_le : 1 ≤ K := le_max_left _ _
  have time_le : |times first| ≤ K := time_bound.trans (le_max_right _ _)
  have delta_positive : 0 < delta := by
    have axis_nonnegative := norm_nonneg (z₁.1 - z₇.1 + times first • (z₁.2 - z₇.2))
    linarith
  have scaled_speed : K * ‖z₁.2 - z₇.2‖ < delta / 2 := by
    change (2 * K) * ‖z₁.2 - z₇.2‖ < delta at small_speed
    nlinarith [small_speed]
  have speed_le : ‖z₁.2 - z₇.2‖ ≤ K * ‖z₁.2 - z₇.2‖ := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right one_le (norm_nonneg (z₁.2 - z₇.2))
  have speed_small : ‖z₁.2 - z₇.2‖ < delta := by
    have half_small : delta / 2 < delta := by linarith
    exact (speed_le.trans_lt scaled_speed).trans half_small
  have drift_small : |times first| * ‖z₁.2 - z₇.2‖ < delta / 2 :=
    (mul_le_mul_of_nonneg_right time_le (norm_nonneg (z₁.2 - z₇.2))).trans_lt scaled_speed
  have position_le : ‖z₁.1 - z₇.1‖ ≤
      ‖z₁.1 - z₇.1 + times first • (z₁.2 - z₇.2)‖ +
        |times first| * ‖z₁.2 - z₇.2‖ := by
    calc
      _ = ‖(z₁.1 - z₇.1 + times first • (z₁.2 - z₇.2)) -
          times first • (z₁.2 - z₇.2)‖ := by congr 1; module
      _ ≤ ‖z₁.1 - z₇.1 + times first • (z₁.2 - z₇.2)‖ +
          ‖times first • (z₁.2 - z₇.2)‖ := norm_sub_le _ _
      _ = _ := by rw [norm_smul, Real.norm_eq_abs]
  exact ⟨by linarith, speed_small⟩

/-- Small axis and sufficiently small relative speed force the time-gap
alternative in (9.22); the actual angular first contact then supplies the
literal (9.29) velocity estimate without an assumed endpoint bound. -/
theorem angular_relative_velocity_le_of_small_axis_scaled_speed_alternative
    {M : RawIncidence} {d : ℕ}
    (layers : LayerData M) (tau : PositiveLayerWidth) (first second : M.Atom)
    (times : Definition73RealAtomTimes M)
    (domain : times ∈ definition73RealAssociatedTimeDomain layers tau)
    (kind : AtomKind) {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (z₁ z₇ : PhasePoint d) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d)
    (phase : PhasePoint d) (upsilon : ℝ) (hupsilon : 0 ≤ upsilon)
    (member :
      let z₂ : PhasePoint d :=
        (z₁.1 + times first • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)
      let q := definition73SerialOutput kind epsilon (times first, (z₁, z₂))
      phase = z₂ ∨ (kind = .C ∧ phase = q.1) ∨ phase = q.2)
    (contact₂ : ‖phase.1 - z₇.1 + times second • (phase.2 - z₇.2)‖ ≤ epsilon)
    (small_axis : ‖z₁.1 - z₇.1 + times first • (z₁.2 - z₇.2)‖ <
      epsilon ^ (1 - upsilon) / 2)
    (small_speed :
      (2 * max 1 (max 1 (layers.bounds.ellHi : ℝ) * (tau.1 : ℝ))) *
        ‖z₁.2 - z₇.2‖ < epsilon ^ (1 - upsilon))
    (alternative : epsilon ^ (1 - upsilon) ≤
        max ‖z₁.1 - z₇.1‖ ‖z₁.2 - z₇.2‖ ∨
      epsilon ^ upsilon ≤ |times first - times second|) :
    epsilon ^ upsilon ≤ |times first - times second| ∧
      ‖phase.2 - z₁.2‖ ≤
        (3 + max 1 (layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)) *
          epsilon ^ (1 - 2 * upsilon) := by
  obtain ⟨positions, velocities⟩ := endpoint_proximity_of_small_axis_scaled_speed
    layers tau first times domain z₁ z₇ (epsilon ^ (1 - upsilon)) small_axis small_speed
  have separated : epsilon ^ upsilon ≤ |times first - times second| := by
    rcases alternative with far | gap
    · exact False.elim ((not_le_of_gt (max_lt positions velocities)) far)
    · exact gap
  have actual_member :
      let z₂ : PhasePoint d :=
        (z₁.1 + times first • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)
      let q := definition73SerialOutput kind epsilon (times first, (z₁, z₂))
      phase = z₂ ∨ phase = q.1 ∨ phase = q.2 := by
    rcases member with incoming | first_output | second_output
    · exact Or.inl incoming
    · exact Or.inr (Or.inl first_output.2)
    · exact Or.inr (Or.inr second_output)
  refine ⟨separated, ?_⟩
  exact OriginalLayerContactVelocityGain.angular_relative_velocity_le_epsilon_power_of_mem_domain
    layers tau first second times domain kind he heOne z₁ z₇ omega v₂ phase upsilon
    hupsilon actual_member contact₂ positions.le velocities.le (by
      simpa only [abs_sub_comm] using separated)

end

end Boltzmann.Molecule.OriginalLayerSmallAxisVelocityGain
