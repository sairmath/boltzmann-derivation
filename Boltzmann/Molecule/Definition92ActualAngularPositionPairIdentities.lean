module

public import Boltzmann.Molecule.Definition92ActualAngularPositionTubeReadbacks

/-!
# Exact remaining angular position-pair norms

Locked arXiv:2408.07818v3, (9.1)/(9.5) and the
position argument after (9.21), complete printed pages 75--78.

The second C serial pair has exactly the first serial position norm,
and the second C cross pair has exactly the first cross position norm.
These are identities on the original angular input, not on arbitrary
all-edge states. In particular the normal radius rho is not enlarged by
epsilon. The allowed O cross and outgoing pairs all have exactly the
incoming position norm. No excluded O serial gain is asserted.

These pointwise identities alone give no source measure identity or
integrability statement. Actual-source AE transport is a separate proved
step required before using them in integrals. Time remains signed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualAngularPositionPairIdentities

noncomputable section

/-- On the original C angular input the two serial position gaps agree,
as do the two cross gaps. This preserves the exact normal radius. -/
theorem serialOutput_C_angular_remaining_position_pairs
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (z₁ : PhasePoint d) (time : ℝ) (omega : HardSphere.CollisionNormal d)
    (v₂ : Velocity d) :
    let z₂ : PhasePoint d :=
      (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)
    let q := definition73SerialOutput .C epsilon (time, (z₁, z₂))
    ‖z₂.1 - q.2.1‖ = ‖z₁.1 - q.1.1‖ ∧
    ‖z₂.1 - q.1.1‖ = ‖z₁.1 - q.2.1‖ := by
  let z₂ : PhasePoint d :=
    (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)
  let q := definition73SerialOutput .C epsilon (time, (z₁, z₂))
  have positions := ActualAngularPositionTubeReadbacks.serialOutput_C_angular_positions
    he z₁ time omega v₂
  have serial : z₂.1 - q.2.1 = -(z₁.1 - q.1.1) := by
    rw [show q.1.1 = _ from positions.1, show q.2.1 = _ from positions.2]
    dsimp only [z₂]
    module
  have cross : z₂.1 - q.1.1 = -(z₁.1 - q.2.1) := by
    rw [show q.1.1 = _ from positions.1, show q.2.1 = _ from positions.2]
    dsimp only [z₂]
    module
  exact ⟨by rw [serial, norm_neg], by rw [cross, norm_neg]⟩

/-- Every allowed O cross or outgoing position gap is the incoming gap.
The two excluded serial pairs are deliberately not included. -/
theorem serialOutput_O_angular_nonserial_position_pairs
    {d : ℕ} (epsilon : ℝ)
    (z₁ : PhasePoint d) (time : ℝ) (omega : HardSphere.CollisionNormal d)
    (v₂ : Velocity d) :
    let z₂ : PhasePoint d :=
      (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)
    let q := definition73SerialOutput .O epsilon (time, (z₁, z₂))
    ‖z₁.1 - q.2.1‖ = ‖z₁.1 - z₂.1‖ ∧
    ‖z₂.1 - q.1.1‖ = ‖z₁.1 - z₂.1‖ ∧
    ‖q.1.1 - q.2.1‖ = ‖z₁.1 - z₂.1‖ := by
  refine ⟨rfl, ?_, rfl⟩
  exact norm_sub_rev _ _

end

end Boltzmann.Molecule.ActualAngularPositionPairIdentities
