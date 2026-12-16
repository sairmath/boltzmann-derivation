module

public import Boltzmann.HardSphere.BFKFiniteTrajectory

/-!
# Radius and speed normalization of actual finite hard-sphere paths

The physical certificate retains arbitrary positive particle diameter and
actual flight durations. Conservation of the Euclidean velocity norm is
derived from the pair update. Scaling positions by `ε⁻¹` and velocities by
the reciprocal speed produces the normalized certificate without changing
any collision, particle label, or unordered collision-word entry.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere.BFK

open scoped InnerProductSpace

/-- The actual pair collision map commutes with uniform scaling of velocity. -/
theorem configurationCollision_smul {N d : ℕ}
    (v : Configuration N d) (i j : Fin N) (hij : i ≠ j)
    (ω : Boltzmann.Velocity d) (a : ℝ) :
    configurationCollision i j ω (a • v) = a • configurationCollision i j ω v := by
  rw [configurationCollision_eq_reflection _ _ _ hij _,
    configurationCollision_eq_reflection _ _ _ hij _, real_inner_smul_left]
  module

/-- A finite physical path at arbitrary diameter and speed. Every reflected
event is an actual velocity change; constant speed is a consequence, not
a field. -/
structure PhysicalFiniteTrajectory (N d : ℕ) (ε : ℝ) where
  collisionCount : ℕ
  position : ℕ → Configuration N d
  velocity : ℕ → Configuration N d
  flightDuration : ℕ → ℝ
  first : ℕ → Fin N
  second : ℕ → Fin N
  normal : ℕ → Boltzmann.Velocity d
  flightDuration_pos : ∀ k ≤ collisionCount, 0 < flightDuration k
  flight : ∀ k ≤ collisionCount,
    position (k + 1) = position k + flightDuration k • velocity k
  distinct : ∀ k < collisionCount, first k ≠ second k
  normal_unit : ∀ k < collisionCount, ‖normal k‖ = 1
  contact : ∀ k < collisionCount,
    position (k + 1) (first k) - position (k + 1) (second k) = ε • normal k
  incoming : ∀ k < collisionCount,
    collisionCoefficient (velocity k (first k)) (velocity k (second k)) (normal k) ≤ 0
  collision : ∀ k < collisionCount,
    velocity (k + 1) = configurationCollision (first k) (second k) (normal k) (velocity k)
  collision_changes : ∀ k < collisionCount, velocity (k + 1) ≠ velocity k

namespace PhysicalFiniteTrajectory

/-- The exact unordered physical collision word before normalization. -/
def collisionWord {N d : ℕ} {ε : ℝ} (p : PhysicalFiniteTrajectory N d ε) :
    List (Sym2 (Fin N)) :=
  List.ofFn (fun k : Fin p.collisionCount => Sym2.mk (p.first k) (p.second k))

/-- The actual pair updates conserve total Euclidean speed along every
free-flight piece. -/
theorem velocity_norm_eq_initial {N d : ℕ} {ε : ℝ} (p : PhysicalFiniteTrajectory N d ε)
    (k : ℕ) (hk : k ≤ p.collisionCount) : ‖p.velocity k‖ = ‖p.velocity 0‖ := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [p.collision k (by omega),
        norm_configurationCollision _ _ _ (p.distinct k (by omega)) _ (p.normal_unit k (by omega))]
      exact ih (by omega)

/-- A path containing any actual collision has nonzero total speed. -/
theorem initial_speed_pos_of_collision {N d : ℕ} {ε : ℝ}
    (p : PhysicalFiniteTrajectory N d ε) (hn : 0 < p.collisionCount) :
    0 < ‖p.velocity 0‖ := by
  apply norm_pos_iff.mpr
  intro hz
  apply p.collision_changes 0 hn
  rw [p.collision 0 hn, configurationCollision_eq_reflection _ _ _ (p.distinct 0 hn) _, hz]
  simp

/-- Normalize diameter and nonzero speed by explicit positive dilations.
The new flight length is `duration * speed / ε`. -/
def normalize {N d : ℕ} {ε : ℝ} (p : PhysicalFiniteTrajectory N d ε)
    (hε : 0 < ε) (hspeed : 0 < ‖p.velocity 0‖) : FiniteTrajectory N d where
  collisionCount := p.collisionCount
  position k := ε⁻¹ • p.position k
  velocity k := ‖p.velocity 0‖⁻¹ • p.velocity k
  flightLength k := p.flightDuration k * ‖p.velocity 0‖ / ε
  first := p.first
  second := p.second
  normal := p.normal
  flightLength_pos k hk := div_pos (mul_pos (p.flightDuration_pos k hk) hspeed) hε
  velocity_unit k hk := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hspeed),
      p.velocity_norm_eq_initial k hk, inv_mul_cancel₀ (ne_of_gt hspeed)]
  flight k hk := by
    rw [p.flight k hk, smul_add, smul_smul, smul_smul]
    congr 1
    congr 1
    field_simp
  distinct := p.distinct
  normal_unit := p.normal_unit
  contact k hk := by
    simp only [PiLp.smul_apply, ← smul_sub]
    rw [p.contact k hk, smul_smul, inv_mul_cancel₀ (ne_of_gt hε), one_smul]
  incoming k hk := by
    simp only [PiLp.smul_apply, collisionCoefficient, ← smul_sub, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (p.incoming k hk)
  collision k hk := by
    rw [p.collision k hk, configurationCollision_smul _ _ _ (p.distinct k hk) _]
  collision_changes k hk := by
    intro he
    exact p.collision_changes k hk ((smul_right_inj (inv_ne_zero (ne_of_gt hspeed))).mp he)

/-- Normalization preserves the exact collision count. -/
theorem normalize_collisionCount {N d : ℕ} {ε : ℝ} (p : PhysicalFiniteTrajectory N d ε)
    (hε : 0 < ε) (hspeed : 0 < ‖p.velocity 0‖) :
    (p.normalize hε hspeed).collisionCount = p.collisionCount := rfl

/-- Normalization preserves every unordered collision-word entry. -/
theorem normalize_collisionWord {N d : ℕ} {ε : ℝ} (p : PhysicalFiniteTrajectory N d ε)
    (hε : 0 < ε) (hspeed : 0 < ‖p.velocity 0‖) :
    (p.normalize hε hspeed).collisionWord = p.collisionWord := rfl

/-- Every nonempty physical collision sequence admits the normalized
trajectory used by the finite BFK argument, with no collision-count premise. -/
theorem exists_normalized_of_collision {N d : ℕ} {ε : ℝ}
    (p : PhysicalFiniteTrajectory N d ε) (hε : 0 < ε) (hn : 0 < p.collisionCount) :
    ∃ q : FiniteTrajectory N d,
      q.collisionCount = p.collisionCount ∧ q.collisionWord = p.collisionWord := by
  exact ⟨p.normalize hε (p.initial_speed_pos_of_collision hn), rfl, rfl⟩

end PhysicalFiniteTrajectory

end Boltzmann.HardSphere.BFK
