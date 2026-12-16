module

public import Boltzmann.HardSphere.AlexanderOneCollisionRealization
public import Boltzmann.HardSphere.AlexanderFiniteTrajectory
public import Boltzmann.HardSphere.BFKPhysicalTrajectoryExtension

/-!
# The actual appended physical event equals the smooth branch

The initial and terminal states below are the actual last free-flight
states of finite physical histories. The elapsed time is the remaining
incoming flight followed by the outgoing tail. No branch-realization
assumption or abstract equivalence is supplied as a premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere.BFK.PhysicalFiniteTrajectory

open Boltzmann.Kinetic
open scoped NNReal

/-- Actual phase state at an offset from the final collision vertex,
using the outgoing velocity. At positive offsets this is the raw path. -/
def finalFlightState {N d : ℕ} {ε : ℝ} (p : PhysicalFiniteTrajectory N d ε)
    (a : ℝ) : Boltzmann.Configuration d N :=
  fun k => (p.position p.collisionCount k + a • p.velocity p.collisionCount k,
    p.velocity p.collisionCount k)

/-- On the strictly outgoing final piece the phase formula is exactly the
already reconstructed raw trajectory, with the absolute time retained. -/
theorem rawTrajectory_eq_finalFlightState {N d : ℕ} {ε : ℝ}
    (p : PhysicalFiniteTrajectory N d ε) (t : ℝ≥0)
    (ht : p.knotTime p.collisionCount < (t : ℝ)) :
    p.rawTrajectory t = p.finalFlightState ((t : ℝ) - p.knotTime p.collisionCount) := by
  funext k
  exact p.rawTrajectory_straightTail t ht k

/-- A genuine appended reflection realizes the actual smooth one-collision
map on its exact open domain, at every earlier outgoing checkpoint offset.
Both oriented particle labels and both positive flight lengths are retained. -/
theorem appendCollision_realizes_oneCollisionBranch
    {N d : ℕ} {ε : ℝ} (hepsilon : 0 < ε) (p : PhysicalFiniteTrajectory N d ε)
    (L : ℝ) (hL : 0 < L) (i j : Fin N) (hij : i ≠ j)
    (ω : Boltzmann.Velocity d) (hω : ‖ω‖ = 1)
    (hc : (p.position p.collisionCount + L • p.velocity p.collisionCount) i -
      (p.position p.collisionCount + L • p.velocity p.collisionCount) j = ε • ω)
    (hin : collisionCoefficient (p.velocity p.collisionCount i)
      (p.velocity p.collisionCount j) ω < 0)
    (tail : ℝ) (htail : 0 < tail) (a : ℝ) (haL : a < L) :
    p.finalFlightState a ∈ oneCollisionDomain ε (L - a + tail) i j ∧
      oneCollisionBranch ε (L - a + tail) i j (p.finalFlightState a) =
        (p.appendCollision L hL i j hij ω hω hc hin tail htail).finalFlightState tail := by
  have hc' : ContactAtNormal ε (freeTransport (L - a) (p.finalFlightState a i)).1
      (freeTransport (L - a) (p.finalFlightState a j)).1 ω := by
    refine ⟨?_, hω⟩
    change (p.position p.collisionCount i + a • p.velocity p.collisionCount i +
        (L - a) • p.velocity p.collisionCount i) -
      (p.position p.collisionCount j + a • p.velocity p.collisionCount j +
        (L - a) • p.velocity p.collisionCount j) = ε • ω
    calc
      _ = (p.position p.collisionCount + L • p.velocity p.collisionCount) i -
        (p.position p.collisionCount + L • p.velocity p.collisionCount) j := by
          simp only [PiLp.add_apply, PiLp.smul_apply]
          module
      _ = ε • ω := hc
  have hi : collisionCoefficient (p.finalFlightState a i).2 (p.finalFlightState a j).2 ω < 0 := hin
  obtain ⟨htime, hnormal, hdomain⟩ := oneCollision_data_of_strictContact (t := L - a + tail) hepsilon
    (p.finalFlightState a) i j ω hc' hi (sub_pos.mpr haL) (by linarith)
  refine ⟨hdomain, ?_⟩
  funext k
  by_cases hki : k = i
  · subst k
    rw [oneCollisionBranch_first, htime, hnormal]
    simp only [finalFlightState, appendCollision, reduceIte, Nat.not_succ_le_self,
      freeTransport, phaseCollisionMap, Boltzmann.position, Boltzmann.velocity,
      configurationCollision, PiLp.add_apply, PiLp.smul_apply]
    apply Prod.ext
    · dsimp
      module
    · rfl
  · by_cases hkj : k = j
    · subst k
      rw [oneCollisionBranch_second _ _ _ _ hij, htime, hnormal]
      simp only [finalFlightState, appendCollision, reduceIte, Nat.not_succ_le_self,
        freeTransport, phaseCollisionMap, Boltzmann.position, Boltzmann.velocity,
        configurationCollision, PiLp.add_apply, PiLp.smul_apply, hki]
      apply Prod.ext
      · dsimp
        module
      · rfl
    · rw [oneCollisionBranch_other _ _ _ _ _ hki hkj]
      simp only [finalFlightState, appendCollision, reduceIte, Nat.not_succ_le_self,
        freeTransport, configurationCollision, PiLp.add_apply, PiLp.smul_apply, hki, hkj]
      apply Prod.ext
      · dsimp
        module
      · rfl

end Boltzmann.HardSphere.BFK.PhysicalFiniteTrajectory
