module

public import Boltzmann.Molecule.Definition93OriginalLayerSmallAxisVelocityGain

/-!
# Original-domain small-axis gain at the reflected local C clock

Locked arXiv:2408.07818v3, Proposition9.3(1),
printed78--79, equations(9.22)--(9.29). The literal two-fixed-TOP route
uses local C time -times F and both velocity-reversed fixed endpoints.
The ORIGINAL complete time tuple stays in D; its negation is never
asserted to belong to that domain or to obey the original causal order.

The shared original F.bottom1 is the second output of this local C
update, with its velocity reversed back. Its contact with the original
G fixed endpoint is imposed at the ORIGINAL second clock. The derived
original bound max(1,ellHi)*tau controls the reflected second clock as
well. Small reflected axis and small original endpoint speed force the
ORIGINAL gap alternative, then the existing two-contact inequality gives
the unchanged coefficient 3+T and real exponent 1-2*upsilon.

This is a pointwise support implication, not a source/AE identity, an
integral estimate, an O reversal, or full Proposition9.3/Section6 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalTwoTopReflectedSmallAxis

noncomputable section

/-- The original D witness suffices for the reflected local C small-axis
branch. No reflected-domain, separate time bound or endpoint-proximity
premise is required, and the original second-contact clock is retained. -/
theorem original_relative_velocity_le_of_reflected_C_small_axis
    {M : RawIncidence} {d : ℕ}
    (layers : LayerData M) (tau : PositiveLayerWidth) (first second : M.Atom)
    (times : Definition73RealAtomTimes M)
    (domain : times ∈ definition73RealAssociatedTimeDomain layers tau)
    {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (z₁ z₇ : PhasePoint d) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d)
    (phase : PhasePoint d) (upsilon : ℝ) (hupsilon : 0 ≤ upsilon)
    (member :
      let reflected : PhasePoint d := (z₁.1, -z₁.2)
      let partner : PhasePoint d :=
        (reflected.1 + (-times first) • (reflected.2 - v₂) -
          epsilon • (omega : Velocity d), v₂)
      phase = (definition73SerialOutput .C epsilon
        (-times first, (reflected, partner))).2)
    (contact₂ : ‖phase.1 - z₇.1 + times second • (-phase.2 - z₇.2)‖ ≤ epsilon)
    (small_axis : ‖z₁.1 - z₇.1 + (-times first) • (-z₁.2 - -z₇.2)‖ <
      epsilon ^ (1 - upsilon) / 2)
    (small_speed :
      (2 * max 1 (max 1 (layers.bounds.ellHi : ℝ) * (tau.1 : ℝ))) *
        ‖z₁.2 - z₇.2‖ < epsilon ^ (1 - upsilon))
    (alternative : epsilon ^ (1 - upsilon) ≤
        max ‖z₁.1 - z₇.1‖ ‖z₁.2 - z₇.2‖ ∨
      epsilon ^ upsilon ≤ |times first - times second|) :
    epsilon ^ upsilon ≤ |times first - times second| ∧
      ‖-phase.2 - z₁.2‖ ≤
        (3 + max 1 (layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)) *
          epsilon ^ (1 - 2 * upsilon) := by
  let reflected₁ : PhasePoint d := (z₁.1, -z₁.2)
  let reflected₇ : PhasePoint d := (z₇.1, -z₇.2)
  have original_axis :
      z₁.1 - z₇.1 + (-times first) • (-z₁.2 - -z₇.2) =
        z₁.1 - z₇.1 + times first • (z₁.2 - z₇.2) := by module
  have proximity :=
    OriginalLayerSmallAxisVelocityGain.endpoint_proximity_of_small_axis_scaled_speed
      layers tau first times domain z₁ z₇ (epsilon ^ (1 - upsilon))
      (by simpa only [original_axis] using small_axis) small_speed
  have separated : epsilon ^ upsilon ≤ |times first - times second| := by
    rcases alternative with far | gap
    · exact False.elim ((not_le_of_gt (max_lt proximity.1 proximity.2)) far)
    · exact gap
  have speed_norm : ‖reflected₁.2 - reflected₇.2‖ = ‖z₁.2 - z₇.2‖ := by
    change ‖-z₁.2 - -z₇.2‖ = _
    rw [show -z₁.2 - -z₇.2 = -(z₁.2 - z₇.2) by module, norm_neg]
  have reflected_contact :
      ‖phase.1 - reflected₇.1 + (-times second) • (phase.2 - reflected₇.2)‖ ≤
        epsilon := by
    have vector : phase.1 - reflected₇.1 + (-times second) • (phase.2 - reflected₇.2) =
        phase.1 - z₇.1 + times second • (-phase.2 - z₇.2) := by
      dsimp only [reflected₇]
      module
    simpa only [vector] using contact₂
  have actual_member :
      let partner : PhasePoint d :=
        (reflected₁.1 + (-times first) • (reflected₁.2 - v₂) -
          epsilon • (omega : Velocity d), v₂)
      let output := definition73SerialOutput .C epsilon (-times first, (reflected₁, partner))
      phase = partner ∨ phase = output.1 ∨ phase = output.2 :=
    Or.inr (Or.inr member)
  have gained := TwoContactVelocityGain.angular_relative_velocity_le_epsilon_power
    .C he heOne reflected₁ reflected₇ (-times first) (-times second) omega v₂ phase upsilon
    (max 1 (layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)) hupsilon
    actual_member reflected_contact proximity.1.le
    (by rw [speed_norm]; exact proximity.2.le)
    (by simpa only [abs_neg] using
      OriginalLayerContactVelocityGain.abs_time_le_original_layer_bound layers tau domain second)
    (by simpa only [neg_sub_neg] using separated)
  refine ⟨separated, ?_⟩
  have velocity : -phase.2 - z₁.2 = -(phase.2 - reflected₁.2) := by
    dsimp only [reflected₁]
    module
  simpa only [velocity, norm_neg] using gained

end

end Boltzmann.Molecule.OriginalTwoTopReflectedSmallAxis
