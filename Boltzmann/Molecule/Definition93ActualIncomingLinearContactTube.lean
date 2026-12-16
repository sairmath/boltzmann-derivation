module

public import Boltzmann.Molecule.Definition93ActualIncomingContactTubeVolume
public import Boltzmann.HardSphere.AffineTubeLogCoefficient

/-!
# A linear-width bound for the original incoming contact tube

Locked Proposition 9.3(1),
printed pages 78--79, equations (9.26)--(9.29). Intersecting the exact
incoming cylinder with its original velocity ball makes its native
volume linear in the tube width in every dimension at least two.
For width <= R use one transverse width and bound the remaining ones
by R; for width > R use the actual velocity-ball box bound. No width
cutoff is assumed. The literal second-contact set and fixed data remain.
This supplies the incoming C/O branch's inverse-axis slice for the
native affine-time estimate, not a two-atom cut or source identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualIncomingLinearContactTube

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The original incoming event has a linear tube-width bound, with no
small-width assumption and no measurable existential projection premise. -/
theorem volume_angular_incoming_contact_exists_le_linear
    {d : ℕ} (hd : 2 ≤ d) (epsilon : ℝ) (he : 0 ≤ epsilon)
    (z₁ z₇ : PhasePoint d) (t₁ : ℝ)
    (omega : HardSphere.CollisionNormal d) (R : ℝ) (hR : 0 ≤ R)
    (axis_nonzero : z₁.1 - z₇.1 + t₁ • (z₁.2 - z₇.2) ≠ 0) :
    let A : Velocity d := z₁.1 - z₇.1 + t₁ • (z₁.2 - z₇.2)
    let delta : ℝ := 2 * epsilon * (R + ‖z₇.2‖) / ‖A‖
    volume {v₂ : Velocity d | ‖v₂‖ ≤ R ∧ ∃ t₂ : ℝ,
      let z₂ : PhasePoint d :=
        (z₁.1 + t₁ • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)
      ‖z₂.1 - z₇.1 + t₂ • (z₂.2 - z₇.2)‖ ≤ epsilon} ≤
      ENNReal.ofReal (2 * delta) * ENNReal.ofReal (2 * R) ^ (d - 1) := by
  let A : Velocity d := z₁.1 - z₇.1 + t₁ • (z₁.2 - z₇.2)
  let delta : ℝ := 2 * epsilon * (R + ‖z₇.2‖) / ‖A‖
  have hdelt : 0 ≤ delta := by dsimp only [delta]; positivity
  have h2R : 0 ≤ 2 * R := by positivity
  have h2delta : 0 ≤ 2 * delta := by positivity
  by_cases small : delta ≤ R
  · have coefficient : (2 * R) * (2 * delta) ^ (d - 1) ≤
        (2 * delta) * (2 * R) ^ (d - 1) := by
      have exponents : d - 1 = (d - 2) + 1 := by omega
      rw [exponents, pow_succ, pow_succ]
      have powers := pow_le_pow_left₀ h2delta
        (mul_le_mul_of_nonneg_left small (by norm_num : (0 : ℝ) ≤ 2)) (d - 2)
      calc
        _ = ((2 * R) * (2 * delta)) * (2 * delta) ^ (d - 2) := by ring
        _ ≤ ((2 * R) * (2 * delta)) * (2 * R) ^ (d - 2) :=
          mul_le_mul_of_nonneg_left powers (by positivity)
        _ = _ := by ring
    have comparison : ENNReal.ofReal (2 * R) * ENNReal.ofReal (2 * delta) ^ (d - 1) ≤
        ENNReal.ofReal (2 * delta) * ENNReal.ofReal (2 * R) ^ (d - 1) := by
      rw [← ENNReal.ofReal_pow h2delta, ← ENNReal.ofReal_pow h2R,
        ← ENNReal.ofReal_mul h2R, ← ENNReal.ofReal_mul h2delta]
      exact ENNReal.ofReal_le_ofReal coefficient
    exact (ActualIncomingContactTubeVolume.volume_angular_incoming_contact_exists_le
      (by omega) epsilon he z₁ z₇ t₁ omega R hR axis_nonzero).trans comparison
  · have ball : volume {v₂ : Velocity d | ‖v₂‖ ≤ R ∧ ∃ t₂ : ℝ,
        let z₂ : PhasePoint d :=
          (z₁.1 + t₁ • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)
        ‖z₂.1 - z₇.1 + t₂ • (z₂.2 - z₇.2)‖ ≤ epsilon} ≤
        volume (Metric.closedBall (0 : Velocity d) R) := by
      apply measure_mono
      intro v₂ member
      simpa only [Metric.mem_closedBall, dist_zero_right] using member.1
    have coefficient : (2 * R) ^ d ≤ (2 * delta) * (2 * R) ^ (d - 1) := by
      calc
        _ = (2 * R) * (2 * R) ^ (d - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_of_not_ge small) (by norm_num)) (by positivity)
    apply (ball.trans (HardSphere.AffineTubeLogCoefficient.volume_velocity_closedBall_le_box
      d R hR)).trans
    rw [← ENNReal.ofReal_pow h2R, ← ENNReal.ofReal_pow h2R,
      ← ENNReal.ofReal_mul h2delta]
    exact ENNReal.ofReal_le_ofReal coefficient

end

end Boltzmann.Molecule.ActualIncomingLinearContactTube
