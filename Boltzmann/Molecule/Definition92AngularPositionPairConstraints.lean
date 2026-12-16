module

public import Boltzmann.Molecule.Definition92ActualAngularPositionReadbacks
public import Boltzmann.Molecule.Definition92ActualVelocityPairReadbacks

/-!
# Literal angular position-pair constraints for both atom kinds

Locked arXiv:2408.07818v3, original coordinates
(9.1), angular input (9.5), and the last position-pair case of (9.14),
with the complete Proposition 9.2 proof on printed pages 75--78.

These are the six canonical unordered C pairs and the four allowed O
pairs of the SAME literal ordered angular phases. The already proved
pair-position drift bounds abs time times their relative velocity norms
by abs epsilon+rho. Existing actual angular velocity identities reduce
these norms to the full relative norm, absolute normal component or
perpendicular norm. No new collision identity or alternative output is
assumed. In particular the C outgoing pair uses the proved reflection
norm identity, not a componentwise estimate.

There is no division by time: signed time and time zero are retained.
The O serial pairs {1,3} and {2,4} are deliberately absent, as required
by the paper. The O result needs no positivity restriction on epsilon;
the C result uses positive epsilon only for the existing normal readback.
These pointwise implications assert no volume gain, source identity,
source L1, ambient-AE transfer or complete Proposition 9.2 conclusion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AngularPositionPairConstraints

open scoped InnerProductSpace

noncomputable section

/-- The six canonical C position pairs imply their exact full, normal,
or perpendicular velocity constraint on the actual angular input.
All implications retain abs time, including time zero. -/
theorem serialOutput_C_angular_position_pair_constraints
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (z₁ : PhasePoint d) (time : ℝ) (omega : HardSphere.CollisionNormal d)
    (v₂ : Velocity d) (rho : ℝ) :
    let z₂ : PhasePoint d :=
      (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)
    let q := definition73SerialOutput .C epsilon (time, (z₁, z₂))
    let u := z₁.2 - v₂
    (‖z₁.1 - z₂.1‖ ≤ rho → |time| * ‖u‖ ≤ |epsilon| + rho) ∧
    (‖z₁.1 - q.1.1‖ ≤ rho →
      |time| * |⟪u, (omega : Velocity d)⟫_ℝ| ≤ |epsilon| + rho) ∧
    (‖z₁.1 - q.2.1‖ ≤ rho →
      |time| * ‖u - ⟪u, (omega : Velocity d)⟫_ℝ • (omega : Velocity d)‖ ≤
        |epsilon| + rho) ∧
    (‖z₂.1 - q.1.1‖ ≤ rho →
      |time| * ‖u - ⟪u, (omega : Velocity d)⟫_ℝ • (omega : Velocity d)‖ ≤
        |epsilon| + rho) ∧
    (‖z₂.1 - q.2.1‖ ≤ rho →
      |time| * |⟪u, (omega : Velocity d)⟫_ℝ| ≤ |epsilon| + rho) ∧
    (‖q.1.1 - q.2.1‖ ≤ rho → |time| * ‖u‖ ≤ |epsilon| + rho) := by
  let z₂ : PhasePoint d :=
    (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)
  let q := definition73SerialOutput .C epsilon (time, (z₁, z₂))
  have pairs := ActualVelocityPairReadbacks.serialOutput_C_angular_remaining_velocity_pairs
    he z₁ time omega v₂
  have first_normal : ‖z₁.2 - q.1.2‖ = |⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ| :=
    pairs.2.2.1.symm.trans pairs.2.2.2.1
  have first_perpendicular : ‖z₁.2 - q.2.2‖ =
      ‖(z₁.2 - v₂) -
        ⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ • (omega : Velocity d)‖ :=
    pairs.1.symm.trans pairs.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro close
    exact ActualAngularPositionReadbacks.angular_pair_position_drift_le
      .C epsilon z₁ time omega v₂ z₁ z₂ rho
      (Or.inl rfl) (Or.inr (Or.inl rfl)) close
  · intro close
    have drift := ActualAngularPositionReadbacks.angular_pair_position_drift_le
      .C epsilon z₁ time omega v₂ z₁ q.1 rho
      (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) close
    rw [first_normal] at drift
    exact drift
  · intro close
    have drift := ActualAngularPositionReadbacks.angular_pair_position_drift_le
      .C epsilon z₁ time omega v₂ z₁ q.2 rho
      (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) close
    rw [first_perpendicular] at drift
    exact drift
  · intro close
    have drift := ActualAngularPositionReadbacks.angular_pair_position_drift_le
      .C epsilon z₁ time omega v₂ z₂ q.1 rho
      (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) close
    change |time| * ‖v₂ - q.1.2‖ ≤ |epsilon| + rho at drift
    rw [pairs.2.1] at drift
    exact drift
  · intro close
    have drift := ActualAngularPositionReadbacks.angular_pair_position_drift_le
      .C epsilon z₁ time omega v₂ z₂ q.2 rho
      (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) close
    change |time| * ‖v₂ - q.2.2‖ ≤ |epsilon| + rho at drift
    rw [pairs.2.2.2.1] at drift
    exact drift
  · intro close
    have drift := ActualAngularPositionReadbacks.angular_pair_position_drift_le
      .C epsilon z₁ time omega v₂ q.1 q.2 rho
      (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))) close
    rw [pairs.2.2.2.2] at drift
    exact drift

/-- Only the four permitted O position pairs are included. Each gives
the full incoming relative-velocity constraint, for arbitrary real epsilon
and signed time; neither forbidden serial pair is asserted as a gain. -/
theorem serialOutput_O_angular_position_pair_constraints
    {d : ℕ} (epsilon : ℝ)
    (z₁ : PhasePoint d) (time : ℝ) (omega : HardSphere.CollisionNormal d)
    (v₂ : Velocity d) (rho : ℝ) :
    let z₂ : PhasePoint d :=
      (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)
    let q := definition73SerialOutput .O epsilon (time, (z₁, z₂))
    (‖z₁.1 - z₂.1‖ ≤ rho → |time| * ‖z₁.2 - v₂‖ ≤ |epsilon| + rho) ∧
    (‖z₁.1 - q.2.1‖ ≤ rho → |time| * ‖z₁.2 - v₂‖ ≤ |epsilon| + rho) ∧
    (‖z₂.1 - q.1.1‖ ≤ rho → |time| * ‖z₁.2 - v₂‖ ≤ |epsilon| + rho) ∧
    (‖q.1.1 - q.2.1‖ ≤ rho → |time| * ‖z₁.2 - v₂‖ ≤ |epsilon| + rho) := by
  let z₂ : PhasePoint d :=
    (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)
  let q := definition73SerialOutput .O epsilon (time, (z₁, z₂))
  have pairs := ActualVelocityPairReadbacks.serialOutput_O_angular_nonserial_velocity_pairs
    epsilon z₁ time omega v₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro close
    exact ActualAngularPositionReadbacks.angular_pair_position_drift_le
      .O epsilon z₁ time omega v₂ z₁ z₂ rho
      (Or.inl rfl) (Or.inr (Or.inl rfl)) close
  · intro close
    have drift := ActualAngularPositionReadbacks.angular_pair_position_drift_le
      .O epsilon z₁ time omega v₂ z₁ q.2 rho
      (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) close
    rw [pairs.2.2.1] at drift
    exact drift
  · intro close
    have drift := ActualAngularPositionReadbacks.angular_pair_position_drift_le
      .O epsilon z₁ time omega v₂ z₂ q.1 rho
      (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) close
    change |time| * ‖v₂ - q.1.2‖ ≤ |epsilon| + rho at drift
    rw [pairs.2.2.2.1] at drift
    exact drift
  · intro close
    have drift := ActualAngularPositionReadbacks.angular_pair_position_drift_le
      .O epsilon z₁ time omega v₂ q.1 q.2 rho
      (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))) close
    rw [pairs.2.2.2.2] at drift
    exact drift

end

end Boltzmann.Molecule.AngularPositionPairConstraints
