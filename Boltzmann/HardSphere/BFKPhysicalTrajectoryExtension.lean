module

public import Boltzmann.HardSphere.BFKTrajectoryNormalization

/-!
# Appending a genuine hard-sphere collision

An existing finite physical path can be continued from the start of its final
free flight to a specified genuine incoming contact. The construction changes
no earlier collision, uses the actual hard-sphere pair update, and appends an
arbitrary positive outgoing tail. Neither a collision bound nor a trajectory
existence statement is a premise. In a first-event construction, the separate
first-contact certificate supplies absence of earlier contacts on the new
flight; this algebraic physical-path certificate does not assert that property.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere.BFK

/-- A strictly incoming unit-normal contact changes the actual velocity vector. -/
theorem configurationCollision_ne_of_strict_incoming {N d : ℕ}
    (v : Configuration N d) (i j : Fin N) (ω : Boltzmann.Velocity d)
    (hω : ‖ω‖ = 1) (hin : collisionCoefficient (v i) (v j) ω < 0) :
    configurationCollision i j ω v ≠ v := by
  intro he
  have hf := congrArg (fun w : Configuration N d => w i) he
  have hp : postVelocity (v i) (v j) ω = v i := by
    simpa [configurationCollision] using hf
  have hz : collisionCoefficient (v i) (v j) ω • ω = 0 := sub_eq_self.mp hp
  rcases smul_eq_zero.mp hz with hc | hw
  · linarith
  · rw [hw, norm_zero] at hω
    norm_num at hω

namespace PhysicalFiniteTrajectory

/-- A zero-collision seed with arbitrary initial phase point. The default
label is unused by every active law, since there are no collision events. -/
def freeFlight {N d : ℕ} {ε : ℝ} (default : Fin N)
    (x v : Configuration N d) (duration : ℝ) (hduration : 0 < duration) :
    PhysicalFiniteTrajectory N d ε where
  collisionCount := 0
  position k := if k = 0 then x else x + duration • v
  velocity _ := v
  flightDuration _ := duration
  first _ := default
  second _ := default
  normal _ := 0
  flightDuration_pos _ _ := hduration
  flight k hk := by
    have he : k = 0 := by omega
    subst k
    simp
  distinct k hk := by omega
  normal_unit k hk := by omega
  contact k hk := by omega
  incoming k hk := by omega
  collision k hk := by omega
  collision_changes k hk := by omega

/-- The free-flight seed contains no collision. -/
theorem freeFlight_collisionCount {N d : ℕ} {ε : ℝ} (default : Fin N)
    (x v : Configuration N d) (duration : ℝ) (hduration : 0 < duration) :
    (freeFlight (ε := ε) default x v duration hduration).collisionCount = 0 := rfl

/-- The free-flight seed retains its exact requested initial data. -/
theorem freeFlight_initial {N d : ℕ} {ε : ℝ} (default : Fin N)
    (x v : Configuration N d) (duration : ℝ) (hduration : 0 < duration) :
    (freeFlight (ε := ε) default x v duration hduration).position 0 = x ∧
    (freeFlight (ε := ε) default x v duration hduration).velocity 0 = v := by
  simp [freeFlight]

/-- The free-flight seed has the empty unordered collision word. -/
theorem freeFlight_collisionWord {N d : ℕ} {ε : ℝ} (default : Fin N)
    (x v : Configuration N d) (duration : ℝ) (hduration : 0 < duration) :
    (freeFlight (ε := ε) default x v duration hduration).collisionWord = [] := by
  simp [collisionWord, freeFlight]

/-- Append a new collision after a positive free flight from the old final
piece. The old final sampling duration is replaced; all old collision events
and their incoming and outgoing velocities are retained exactly. -/
def appendCollision {N d : ℕ} {ε : ℝ} (p : PhysicalFiniteTrajectory N d ε)
    (L : ℝ) (hL : 0 < L) (i j : Fin N) (hij : i ≠ j)
    (ω : Boltzmann.Velocity d) (hω : ‖ω‖ = 1)
    (hc : (p.position p.collisionCount + L • p.velocity p.collisionCount) i -
      (p.position p.collisionCount + L • p.velocity p.collisionCount) j = ε • ω)
    (hin : collisionCoefficient (p.velocity p.collisionCount i)
      (p.velocity p.collisionCount j) ω < 0)
    (tail : ℝ) (htail : 0 < tail) : PhysicalFiniteTrajectory N d ε where
  collisionCount := p.collisionCount + 1
  position k := if k ≤ p.collisionCount then p.position k
    else if k = p.collisionCount + 1 then
      p.position p.collisionCount + L • p.velocity p.collisionCount
    else p.position p.collisionCount + L • p.velocity p.collisionCount +
      tail • configurationCollision i j ω (p.velocity p.collisionCount)
  velocity k := if k ≤ p.collisionCount then p.velocity k
    else configurationCollision i j ω (p.velocity p.collisionCount)
  flightDuration k := if k < p.collisionCount then p.flightDuration k
    else if k = p.collisionCount then L else tail
  first k := if k < p.collisionCount then p.first k else i
  second k := if k < p.collisionCount then p.second k else j
  normal k := if k < p.collisionCount then p.normal k else ω
  flightDuration_pos k hk := by
    split_ifs with hlt heq
    · exact p.flightDuration_pos k hlt.le
    · exact hL
    · exact htail
  flight k hk := by
    by_cases hlt : k < p.collisionCount
    · simpa [hlt, show k ≤ p.collisionCount by omega,
        show k + 1 ≤ p.collisionCount by omega] using p.flight k hlt.le
    · by_cases heq : k = p.collisionCount
      · subst k
        simp
      · have heq' : k = p.collisionCount + 1 := by omega
        subst k
        simp
  distinct k hk := by
    by_cases hlt : k < p.collisionCount
    · simpa [hlt] using p.distinct k hlt
    · simpa [hlt] using hij
  normal_unit k hk := by
    by_cases hlt : k < p.collisionCount
    · simpa [hlt] using p.normal_unit k hlt
    · simpa [hlt] using hω
  contact k hk := by
    by_cases hlt : k < p.collisionCount
    · simpa [hlt, show k + 1 ≤ p.collisionCount by omega] using p.contact k hlt
    · have heq : k = p.collisionCount := by omega
      subst k
      simpa using hc
  incoming k hk := by
    by_cases hlt : k < p.collisionCount
    · simpa [hlt, show k ≤ p.collisionCount by omega] using p.incoming k hlt
    · have heq : k = p.collisionCount := by omega
      subst k
      simpa using hin.le
  collision k hk := by
    by_cases hlt : k < p.collisionCount
    · simpa [hlt, show k ≤ p.collisionCount by omega,
        show k + 1 ≤ p.collisionCount by omega] using p.collision k hlt
    · have heq : k = p.collisionCount := by omega
      subst k
      simp
  collision_changes k hk := by
    by_cases hlt : k < p.collisionCount
    · simpa [show k ≤ p.collisionCount by omega,
        show k + 1 ≤ p.collisionCount by omega] using p.collision_changes k hlt
    · have heq : k = p.collisionCount := by omega
      subst k
      simpa using configurationCollision_ne_of_strict_incoming
        (p.velocity p.collisionCount) i j ω hω hin

variable {N d : ℕ} {ε : ℝ} (p : PhysicalFiniteTrajectory N d ε)
  (L : ℝ) (hL : 0 < L) (i j : Fin N) (hij : i ≠ j)
  (ω : Boltzmann.Velocity d) (hω : ‖ω‖ = 1)
  (hc : (p.position p.collisionCount + L • p.velocity p.collisionCount) i -
    (p.position p.collisionCount + L • p.velocity p.collisionCount) j = ε • ω)
  (hin : collisionCoefficient (p.velocity p.collisionCount i)
    (p.velocity p.collisionCount j) ω < 0)
  (tail : ℝ) (htail : 0 < tail)

/-- The extension adds exactly one collision. -/
theorem appendCollision_collisionCount :
    (p.appendCollision L hL i j hij ω hω hc hin tail htail).collisionCount =
      p.collisionCount + 1 := rfl

/-- All old collision positions, including the old final-flight starting point,
are unchanged. -/
theorem appendCollision_position (k : ℕ) (hk : k ≤ p.collisionCount) :
    (p.appendCollision L hL i j hij ω hω hc hin tail htail).position k = p.position k := by
  simp [appendCollision, hk]

/-- Every old velocity, including the outgoing velocity of the old last
collision, is unchanged. -/
theorem appendCollision_velocity (k : ℕ) (hk : k ≤ p.collisionCount) :
    (p.appendCollision L hL i j hij ω hω hc hin tail htail).velocity k = p.velocity k := by
  simp [appendCollision, hk]

/-- All old completed free flights retain their exact durations. -/
theorem appendCollision_flightDuration (k : ℕ) (hk : k < p.collisionCount) :
    (p.appendCollision L hL i j hij ω hω hc hin tail htail).flightDuration k =
      p.flightDuration k := by
  simp [appendCollision, hk]

/-- The complete old ordered labels and oriented normals are unchanged. -/
theorem appendCollision_eventData (k : ℕ) (hk : k < p.collisionCount) :
    (p.appendCollision L hL i j hij ω hω hc hin tail htail).first k = p.first k ∧
    (p.appendCollision L hL i j hij ω hω hc hin tail htail).second k = p.second k ∧
    (p.appendCollision L hL i j hij ω hω hc hin tail htail).normal k = p.normal k := by
  simp [appendCollision, hk]

/-- The exact unordered collision word is extended by the chosen particle pair. -/
theorem appendCollision_collisionWord :
    (p.appendCollision L hL i j hij ω hω hc hin tail htail).collisionWord =
      p.collisionWord ++ [Sym2.mk i j] := by
  simp only [collisionWord, appendCollision]
  rw [List.ofFn_succ']
  simp

end PhysicalFiniteTrajectory

end Boltzmann.HardSphere.BFK
