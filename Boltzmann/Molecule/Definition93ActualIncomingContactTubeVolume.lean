module

public import Boltzmann.Molecule.Definition93TwoContactAffineTube
public import Boltzmann.HardSphere.NonunitAffineVelocityTubeVolume

/-!
# Actual incoming angular contacts and their native velocity volume

Locked arXiv:2408.07818v3,
Proposition 9.3(1), (9.26)--(9.29), complete printed pages 78--79.

The second incoming position is the literal angular position in (9.1).
Its first contact is derived, not assumed. A second contact with the
original seventh phase implies the affine tube, uniformly over its real
time. The original speed ball bounds its radius without any additional
bound on the fixed seventh velocity. The existing native Lebesgue cylinder
bound therefore controls the set of incoming velocities admitting ANY
second contact time, for each original first time and angular normal.

The axis and seventh phase are fixed independently of the integrated
velocity. No change of the velocity variable, source measure identity,
measurability of the existential set, or time ordering is assumed. A zero
axis is a separate paper branch, not discarded as a null set. The result
is only the incoming j=2 branch, legal for both C and O; the C normal and
perpendicular joint angular cases and the two-atom cut law remain separate.
Dimension one and zero radii are retained, with no transverse gain in d=1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualIncomingContactTubeVolume

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

/-- Derive the original incoming branch's tube from its actual angular
position and the supplied second contact. The fixed seventh speed stays
literal in the radius. -/
theorem angular_incoming_perpendicular_le
    {d : ℕ} (epsilon : ℝ) (epsilon_nonneg : 0 ≤ epsilon)
    (z₁ z₇ : PhasePoint d) (t₁ t₂ : ℝ)
    (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d)
    (R : ℝ) (speed : ‖v₂‖ ≤ R)
    (contact₂ :
      let z₂ : PhasePoint d :=
        (z₁.1 + t₁ • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)
      ‖z₂.1 - z₇.1 + t₂ • (z₂.2 - z₇.2)‖ ≤ epsilon)
    (direction_nonzero : z₁.1 - z₇.1 + t₁ • (z₁.2 - z₇.2) ≠ 0) :
    let A : Velocity d := z₁.1 - z₇.1 + t₁ • (z₁.2 - z₇.2)
    ‖(z₇.2 - v₂) - (⟪A, z₇.2 - v₂⟫_ℝ / ‖A‖ ^ 2) • A‖ ≤
      2 * epsilon * (R + ‖z₇.2‖) / ‖A‖ := by
  let z₂ : PhasePoint d :=
    (z₁.1 + t₁ • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)
  let A : Velocity d := z₁.1 - z₇.1 + t₁ • (z₁.2 - z₇.2)
  have contact₁ : ‖z₂.1 - z₁.1 + t₁ • (z₂.2 - z₁.2)‖ ≤ epsilon := by
    have identity : z₂.1 - z₁.1 + t₁ • (z₂.2 - z₁.2) =
        -(epsilon • (omega : Velocity d)) := by
      dsimp only [z₂]
      module
    rw [identity, norm_neg, norm_smul, Real.norm_eq_abs,
      HardSphere.CollisionNormal.norm_coe, mul_one, abs_of_nonneg epsilon_nonneg]
  have tube := TwoContactAffineTube.relative_velocity_perpendicular_le_of_two_contacts
    z₁.1 z₂.1 z₇.1 z₁.2 v₂ z₇.2 t₁ t₂ epsilon contact₁ contact₂ direction_nonzero
  have opposite :
      (z₇.2 - v₂) - (⟪A, z₇.2 - v₂⟫_ℝ / ‖A‖ ^ 2) • A =
        -((v₂ - z₇.2) - (⟪A, v₂ - z₇.2⟫_ℝ / ‖A‖ ^ 2) • A) := by
    rw [show z₇.2 - v₂ = -(v₂ - z₇.2) by abel,
      inner_neg_right, neg_div, neg_smul]
    module
  have relative_speed : ‖v₂ - z₇.2‖ ≤ R + ‖z₇.2‖ :=
    (norm_sub_le _ _).trans (by linarith)
  change ‖(z₇.2 - v₂) - (⟪A, z₇.2 - v₂⟫_ℝ / ‖A‖ ^ 2) • A‖ ≤ _
  rw [opposite, norm_neg]
  exact tube.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left relative_speed (by positivity)) (norm_nonneg A))

/-- At fixed actual first time and normal, all original incoming velocities
admitting a second contact lie in the derived native cylinder. The second
time is existential and unrestricted; no measurable projection is assumed. -/
theorem volume_angular_incoming_contact_exists_le
    {d : ℕ} (hd : 0 < d) (epsilon : ℝ) (epsilon_nonneg : 0 ≤ epsilon)
    (z₁ z₇ : PhasePoint d) (t₁ : ℝ)
    (omega : HardSphere.CollisionNormal d) (R : ℝ) (radius_nonneg : 0 ≤ R)
    (direction_nonzero : z₁.1 - z₇.1 + t₁ • (z₁.2 - z₇.2) ≠ 0) :
    let A : Velocity d := z₁.1 - z₇.1 + t₁ • (z₁.2 - z₇.2)
    volume {v₂ : Velocity d | ‖v₂‖ ≤ R ∧ ∃ t₂ : ℝ,
      let z₂ : PhasePoint d :=
        (z₁.1 + t₁ • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)
      ‖z₂.1 - z₇.1 + t₂ • (z₂.2 - z₇.2)‖ ≤ epsilon} ≤
      ENNReal.ofReal (2 * R) *
        ENNReal.ofReal (2 * (2 * epsilon * (R + ‖z₇.2‖) / ‖A‖)) ^ (d - 1) := by
  let A : Velocity d := z₁.1 - z₇.1 + t₁ • (z₁.2 - z₇.2)
  let delta : ℝ := 2 * epsilon * (R + ‖z₇.2‖) / ‖A‖
  have contained :
      {v₂ : Velocity d | ‖v₂‖ ≤ R ∧ ∃ t₂ : ℝ,
        let z₂ : PhasePoint d :=
          (z₁.1 + t₁ • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)
        ‖z₂.1 - z₇.1 + t₂ • (z₂.2 - z₇.2)‖ ≤ epsilon} ⊆
      {v₂ : Velocity d | ‖v₂‖ ≤ R ∧
        ‖(z₇.2 - v₂) - (⟪A, z₇.2 - v₂⟫_ℝ / ‖A‖ ^ 2) • A‖ ≤ delta} := by
    intro v₂ hv₂
    obtain ⟨speed, t₂, contact₂⟩ := hv₂
    exact ⟨speed, angular_incoming_perpendicular_le epsilon epsilon_nonneg
      z₁ z₇ t₁ t₂ omega v₂ R speed contact₂ direction_nonzero⟩
  exact (measure_mono contained).trans
    (HardSphere.NonunitAffineVelocityTubeVolume.volume_nonunit_affine_velocity_tube_le
      hd A z₇.2 direction_nonzero R delta radius_nonneg (by dsimp only [delta]; positivity))

end

end Boltzmann.Molecule.ActualIncomingContactTubeVolume
