module

public import Boltzmann.Molecule.Definition93TwoContactVelocityGain
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

/-!
# The original layered domain supplies the contact-time bound

Locked arXiv:2408.07818v3, Proposition 9.3(1),
equation (9.29) and its following paragraph, printed pages 78--79.

The original strict real-time domain D implies an absolute bound on EVERY
original atom time. Physical layer zero is allowed: its lower endpoint is
minus tau, so the uniform bound is max(1, ellHi) * tau. No nonnegative-time
or lowest-positive-layer hypothesis is added, and no layer is relabeled.

This derived bound removes the supplied T/timeBound premise from the
two-contact epsilon-power estimate while retaining the original first and
second atom times, both contact errors and both endpoint-proximity bounds.
The angular version uses the existing actual C/O first-contact readback.
No two-atom source law, cutting equality, prescription, volume gain or
full Proposition 9.3 conclusion is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalLayerContactVelocityGain

noncomputable section

/-- Literal original D bounds signed times even when the lowest original
layer is zero. The coefficient depends only on the original upper layer
and positive layer width, never on a chosen contact or auxiliary schedule. -/
theorem abs_time_le_original_layer_bound
    {M : RawIncidence} (layers : LayerData M) (tau : PositiveLayerWidth)
    {times : Definition73RealAtomTimes M}
    (domain : times ∈ definition73RealAssociatedTimeDomain layers tau)
    (atom : M.Atom) :
    |times atom| ≤ max 1 (layers.bounds.ellHi : ℝ) * (tau.1 : ℝ) := by
  have window := (mem_definition73RealAssociatedTimeDomain_iff.mp domain).1 atom
  have layer_nonneg : 0 ≤ ((layers.atomLayer atom).1 : ℝ) := Nat.cast_nonneg _
  have layer_upper : ((layers.atomLayer atom).1 : ℝ) ≤ (layers.bounds.ellHi : ℝ) := by
    exact_mod_cast AtomLayer.le_upper (layers.atomLayer atom)
  have lower : -(tau.1 : ℝ) ≤
      (((layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ) := by
    have scaled := mul_le_mul_of_nonneg_right
      (by linarith : (-1 : ℝ) ≤ ((layers.atomLayer atom).1 : ℝ) - 1)
      (NNReal.coe_nonneg tau.1)
    simpa only [neg_one_mul] using scaled
  have tau_le : (tau.1 : ℝ) ≤ max 1 (layers.bounds.ellHi : ℝ) * (tau.1 : ℝ) := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) (layers.bounds.ellHi : ℝ))
        (NNReal.coe_nonneg tau.1)
  have upper : ((layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ) ≤
      max 1 (layers.bounds.ellHi : ℝ) * (tau.1 : ℝ) :=
    mul_le_mul_of_nonneg_right
      (layer_upper.trans (le_max_right (1 : ℝ) (layers.bounds.ellHi : ℝ)))
      (NNReal.coe_nonneg tau.1)
  apply abs_le.mpr
  exact ⟨by linarith [window.1], window.2.le.trans upper⟩

/-- The original time-domain premise discharges the explicit time-bound
dependency in the quantitative two-contact estimate. Both original contact
errors and the original atom labels remain visible. -/
theorem relative_velocity_le_epsilon_power_of_mem_domain
    {M : RawIncidence} {d : ℕ}
    (layers : LayerData M) (tau : PositiveLayerWidth) (first second : M.Atom)
    (times : Definition73RealAtomTimes M)
    (domain : times ∈ definition73RealAssociatedTimeDomain layers tau)
    (x₁ xⱼ x₇ : Position d) (v₁ vⱼ v₇ : Velocity d)
    {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (upsilon : ℝ) (hupsilon : 0 ≤ upsilon)
    (contact₁ : ‖xⱼ - x₁ + times first • (vⱼ - v₁)‖ ≤ epsilon)
    (contact₂ : ‖xⱼ - x₇ + times second • (vⱼ - v₇)‖ ≤ epsilon)
    (positions : ‖x₁ - x₇‖ ≤ epsilon ^ (1 - upsilon))
    (velocities : ‖v₁ - v₇‖ ≤ epsilon ^ (1 - upsilon))
    (separated : epsilon ^ upsilon ≤ |times second - times first|) :
    ‖vⱼ - v₁‖ ≤
      (3 + max 1 (layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)) *
        epsilon ^ (1 - 2 * upsilon) :=
  TwoContactVelocityGain.relative_velocity_le_epsilon_power
    x₁ xⱼ x₇ v₁ vⱼ v₇ (times first) (times second) he heOne upsilon
    (max 1 (layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)) hupsilon
    contact₁ contact₂ positions velocities
    (abs_time_le_original_layer_bound layers tau domain second) separated

/-- The SAME original-domain time bound applies to literal angular phases.
Only the second contact is supplied; the actual first contact is recovered
by the existing C/O angular theorem, without a new source hypothesis. -/
theorem angular_relative_velocity_le_epsilon_power_of_mem_domain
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
      phase = z₂ ∨ phase = q.1 ∨ phase = q.2)
    (contact₂ : ‖phase.1 - z₇.1 + times second • (phase.2 - z₇.2)‖ ≤ epsilon)
    (positions : ‖z₁.1 - z₇.1‖ ≤ epsilon ^ (1 - upsilon))
    (velocities : ‖z₁.2 - z₇.2‖ ≤ epsilon ^ (1 - upsilon))
    (separated : epsilon ^ upsilon ≤ |times second - times first|) :
    ‖phase.2 - z₁.2‖ ≤
      (3 + max 1 (layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)) *
        epsilon ^ (1 - 2 * upsilon) :=
  TwoContactVelocityGain.angular_relative_velocity_le_epsilon_power
    kind he heOne z₁ z₇ (times first) (times second) omega v₂ phase upsilon
    (max 1 (layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)) hupsilon
    member contact₂ positions velocities
    (abs_time_le_original_layer_bound layers tau domain second) separated

end

end Boltzmann.Molecule.OriginalLayerContactVelocityGain
