module

public import Boltzmann.HardSphere.AlexanderFiniteTrajectory

/-!
# Finite collision-chain construction with an exact signed clock

The artificial leading flight lasts one unit. Its absolute origin is
time of the first real event minus one, a SIGNED real number. In particular,
an original event at zero has synthetic time one and clock offset minus one.
All event vertices, incoming velocities, pairs and oriented normals are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere.BFK

/-- Construct a physical finite path from genuine ordered event data.
The additional affine flights preserve every event, and the signed clock
identity is part of the conclusion, not an assumed restricted certificate. -/
theorem exists_physicalCollisionChain_with_clock {N d : ℕ} {ε : ℝ}
    (n : ℕ) (hn : 0 < n) (X V : ℕ → Configuration N d)
    (first second : ℕ → Fin N) (normal : ℕ → Boltzmann.Velocity d) (time : ℕ → ℝ)
    (gap : ℕ → ℝ) (gap_eq : ∀ k, k + 1 < n → gap k = time (k + 1) - time k)
    (hgap : ∀ k, k + 1 < n → 0 < gap k)
    (hflight : ∀ k, k + 1 < n → X (k + 1) = X k + gap k • V (k + 1))
    (hvelocity : ∀ k, k + 1 < n → V (k + 1) =
      configurationCollision (first k) (second k) (normal k) (V k))
    (hdistinct : ∀ k < n, first k ≠ second k)
    (hnormal : ∀ k < n, ‖normal k‖ = 1)
    (hcontact : ∀ k < n, X k (first k) - X k (second k) = ε • normal k)
    (hincoming : ∀ k < n,
      collisionCoefficient (V k (first k)) (V k (second k)) (normal k) ≤ 0)
    (hchange : ∀ k < n,
      configurationCollision (first k) (second k) (normal k) (V k) ≠ V k) :
    ∃ p : PhysicalFiniteTrajectory N d ε, p.collisionCount = n ∧
      ∀ k < n, p.position (k + 1) = X k ∧ p.velocity k = V k ∧
        p.first k = first k ∧ p.second k = second k ∧ p.normal k = normal k ∧
        (time 0 - 1) + p.knotTime (k + 1) = time k := by
  let out : ℕ → Configuration N d := fun k =>
    configurationCollision (first k) (second k) (normal k) (V k)
  let position : ℕ → Configuration N d
    | 0 => X 0 - V 0
    | k + 1 => if k < n then X k else X (n - 1) + out (n - 1)
  let velocity : ℕ → Configuration N d := fun k => if k < n then V k else out (n - 1)
  let duration : ℕ → ℝ := fun k => if k = 0 then 1 else if k < n then gap (k - 1) else 1
  have hpos (k : ℕ) (hk : k < n) : position (k + 1) = X k := by simp [position, hk]
  have hvel (k : ℕ) (hk : k < n) : velocity k = V k := by simp [velocity, hk]
  have hlast : velocity n = out (n - 1) := by simp [velocity]
  have hnext (k : ℕ) (hk : k < n) : velocity (k + 1) = out k := by
    by_cases hk1 : k + 1 < n
    · rw [hvel _ hk1]
      exact hvelocity k hk1
    · have hkn : k + 1 = n := by omega
      have hkpred : k = n - 1 := by omega
      rw [hkn, hlast, hkpred]
  have hdur (k : ℕ) (hk : k ≤ n) : 0 < duration k := by
    by_cases hk0 : k = 0
    · simp [duration, hk0]
    · by_cases hkn : k < n
      · simp only [duration, ite_eq_right hk0, ite_eq_left hkn]
        exact hgap (k - 1) (by omega)
      · simp [duration, hk0, hkn]
  have hstep (k : ℕ) (hk : k ≤ n) :
      position (k + 1) = position k + duration k • velocity k := by
    by_cases hk0 : k = 0
    · subst k
      rw [hpos 0 hn, hvel 0 hn]
      simp [position, duration]
    · by_cases hkn : k < n
      · have hkpred : k - 1 < n := by omega
        have hksucc : k - 1 + 1 = k := by omega
        have hpk : position k = X (k - 1) := by
          rw [← hksucc]
          exact hpos (k - 1) hkpred
        rw [hpos k hkn, hpk, hvel k hkn]
        simp only [duration, ite_eq_right hk0, ite_eq_left hkn]
        simpa only [hksucc] using hflight (k - 1) (by omega)
      · have he : k = n := by omega
        subst k
        have hnprev : n - 1 < n := by omega
        have hnsucc : n - 1 + 1 = n := by omega
        have hpn : position n = X (n - 1) := by
          rw [← hnsucc]
          exact hpos (n - 1) hnprev
        rw [hpn, hlast]
        simp [position, duration, Nat.ne_of_gt hn]
  let p : PhysicalFiniteTrajectory N d ε := {
    collisionCount := n
    position := position
    velocity := velocity
    flightDuration := duration
    first := first
    second := second
    normal := normal
    flightDuration_pos := hdur
    flight := hstep
    distinct := hdistinct
    normal_unit := hnormal
    contact := fun k hk => by rw [hpos k hk]; exact hcontact k hk
    incoming := fun k hk => by rw [hvel k hk]; exact hincoming k hk
    collision := fun k hk => by rw [hvel k hk, hnext k hk]
    collision_changes := fun k hk => by rw [hvel k hk, hnext k hk]; exact hchange k hk }
  have clock (k : ℕ) (hk : k < n) :
      (time 0 - 1) + p.knotTime (k + 1) = time k := by
    induction k with
    | zero => simp [PhysicalFiniteTrajectory.knotTime, p, duration]
    | succ k ih =>
      have old := ih (by omega)
      have recurrence : p.knotTime (k + 1 + 1) =
          p.knotTime (k + 1) + (time (k + 1) - time k) := by
        rw [PhysicalFiniteTrajectory.knotTime, Finset.sum_range_succ]
        change p.knotTime (k + 1) + duration (k + 1) = _
        simp only [duration, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
          ite_false, ite_eq_left hk, Nat.add_sub_cancel_right]
        rw [gap_eq k hk]
      rw [recurrence]
      linarith
  exact ⟨p, rfl, fun k hk => ⟨hpos k hk, hvel k hk, rfl, rfl, rfl, clock k hk⟩⟩


end Boltzmann.HardSphere.BFK
