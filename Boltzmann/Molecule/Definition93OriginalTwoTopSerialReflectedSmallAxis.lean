module

public import Boltzmann.Molecule.Definition93OriginalLayerSmallAxisVelocityGain

/-!
# Original-domain small-axis estimate for the reflected FIRST C output



Locked arXiv:2408.07818v3, Proposition 9.3(1), complete printed pages
78--79, equations (9.22)--(9.29). For the original serial bond
F.bottom0=G.top0 and fixed F.top0/G.top1, the shared original phase is
the FIRST reflected local C output with its velocity reversed back.

The local first clock is -times first, but the complete ORIGINAL time
tuple remains in its original domain D. The supplied second contact
uses times second and the original velocity -phase.2. The original
domain derives the absolute reflected second-time bound, including
signed times and layer zero. Small axis and scaled small endpoint speed
derive both endpoint proximities and force the ORIGINAL gap alternative.

The actual angular first contact is derived from the literal first C
output by the existing two-contact theorem. The conclusion retains the
coefficient 3+T and real exponent 1-2*upsilon. It is a pointwise first-
serial relative-velocity bound, NOT a transverse-cylinder restriction
or a source/AE identity, volume estimate, O reversal or full P9.3 gain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalTwoTopSerialReflectedSmallAxis

noncomputable section

/-- The original D witness yields the reflected FIRST-output small-axis
bound. No reflected-domain, time bound, endpoint-proximity or first-contact
premise is added; the second contact keeps its original signed clock. -/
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
        (-times first, (reflected, partner))).1)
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
    Or.inr (Or.inl member)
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

end Boltzmann.Molecule.OriginalTwoTopSerialReflectedSmallAxis
