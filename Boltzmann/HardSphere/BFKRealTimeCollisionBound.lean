module

public import Boltzmann.HardSphere.BFKRealTimeOriginalTrajectory
public import Boltzmann.HardSphere.BFKOriginalLocalFiniteness
public import Boltzmann.HardSphere.BFKRealCollisionSet

/-!
# One uniform BFK bound on the actual real-time collision carrier

The collision carrier below belongs to the given real-time physical phase
path, not to a synthetic finite trajectory. Genuine time translation maps
each suffix's actual collisions bijectively onto the original collisions
at or after its starting time, including that endpoint. The existing
physical original-trajectory BFK theorem therefore bounds every suffix by
the same constant. Bounding arbitrary finite subsets inside one suffix
proves a single global bound on the whole real axis, not a sum of two
half-line bounds. No all-real-time existence or measure-preserving flow is
asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open scoped NNReal

/-- An actual collision time of a real-time original physical path. -/
def RealTimeOriginalCollisionAt {d N : ℕ} (ε : ℝ)
    (Γ : ℝ → Boltzmann.Configuration d N) (t : ℝ) : Prop :=
  ∃ (i j : Fin N) (ω : Boltzmann.Velocity d),
    RealTimeOriginalCollisionAtPair ε Γ t i j ω

/-- The actual real-time collision carrier, with geometric contact,
velocity discontinuities and elastic outgoing limits retained. -/
def realTimeOriginalCollisionTimes {d N : ℕ} (ε : ℝ)
    (Γ : ℝ → Boltzmann.Configuration d N) : Set ℝ :=
  {t | RealTimeOriginalCollisionAt ε Γ t}

/-- The genuine absence of two different unordered colliding pairs at
one real time. Orientations and all physical event data remain explicit. -/
def RealTimeNoSimultaneousCollisions {d N : ℕ} (ε : ℝ)
    (Γ : ℝ → Boltzmann.Configuration d N) : Prop :=
  ∀ ⦃t : ℝ⦄ ⦃i j k l : Fin N⦄ ⦃ω ω' : Boltzmann.Velocity d⦄,
    RealTimeOriginalCollisionAtPair ε Γ t i j ω →
    RealTimeOriginalCollisionAtPair ε Γ t k l ω' →
      (i = k ∧ j = l) ∨ (i = l ∧ j = k)

/-- The actual collision predicate agrees in both time domains, with the
same ordered labels, normal and incoming contact value. -/
theorem RealTimeOriginalHardSphereTrajectory.collisionAtPair_restrictFrom_iff
    {d N : ℕ} {ε : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : RealTimeOriginalHardSphereTrajectory ε Γ) (a : ℝ) (t : ℝ≥0)
    {i j : Fin N} {ω : Boltzmann.Velocity d} :
    OriginalCollisionAtPair ε (realTimeTrajectoryRestrictFrom Γ a) t i j ω ↔
      RealTimeOriginalCollisionAtPair ε Γ (a + (t : ℝ)) i j ω := by
  constructor
  · intro collision
    exact original.contact_is_collision collision.distinct collision.contact
  · intro collision
    exact collision.restrictFrom a t
      (fun k => original.velocityLeftContinuous k (a + (t : ℝ)))

/-- Real-time unordered event uniqueness restricts without changing the
event or imposing any new restriction at time zero. -/
theorem RealTimeOriginalHardSphereTrajectory.noSimultaneousCollisions_restrictFrom
    {d N : ℕ} {ε : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : RealTimeOriginalHardSphereTrajectory ε Γ)
    (noSimultaneous : RealTimeNoSimultaneousCollisions ε Γ) (a : ℝ) :
    NoSimultaneousCollisions ε (realTimeTrajectoryRestrictFrom Γ a) := by
  intro t i j k l ω ω' first second
  exact noSimultaneous
    ((original.collisionAtPair_restrictFrom_iff a t).mp first)
    ((original.collisionAtPair_restrictFrom_iff a t).mp second)

/-- Translation gives the exact image of a suffix's actual collision
carrier. The closed lower endpoint explicitly retains a collision at `a`. -/
theorem RealTimeOriginalHardSphereTrajectory.image_collisionTimes_restrictFrom
    {d N : ℕ} {ε : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : RealTimeOriginalHardSphereTrajectory ε Γ) (a : ℝ) :
    (fun t : ℝ≥0 => a + (t : ℝ)) ''
        originalCollisionTimes ε (realTimeTrajectoryRestrictFrom Γ a) =
      realTimeOriginalCollisionTimes ε Γ ∩ Ici a := by
  ext t
  constructor
  · rintro ⟨s, ⟨i, j, ω, collision⟩, rfl⟩
    refine ⟨⟨i, j, ω, (original.collisionAtPair_restrictFrom_iff a s).mp collision⟩, ?_⟩
    change a ≤ a + (s : ℝ)
    linarith only [s.property]
  · rintro ⟨⟨i, j, ω, collision⟩, after⟩
    let s : ℝ≥0 := ⟨t - a, sub_nonneg.mpr after⟩
    have translated : a + (s : ℝ) = t := by
      change a + (t - a) = t
      ring
    refine ⟨s, ⟨i, j, ω, ?_⟩, translated⟩
    apply (original.collisionAtPair_restrictFrom_iff a s).mpr
    simpa only [translated] using collision

/-- Every actual all-real-time original trajectory of equal spheres,
without simultaneous collisions, satisfies one global BFK bound.
Positive diameter and the literal physical laws are the only other
hypotheses. Local finiteness and all collision-count estimates are proved
through the real path's genuine translated suffixes. -/
theorem RealTimeOriginalHardSphereTrajectory.globalCollisionBound_bFK
    {d N : ℕ} {ε : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : RealTimeOriginalHardSphereTrajectory ε Γ) (hε : 0 < ε)
    (noSimultaneous : RealTimeNoSimultaneousCollisions ε Γ) :
    (realTimeOriginalCollisionTimes ε Γ).Finite ∧
      ((realTimeOriginalCollisionTimes ε Γ).ncard : ℝ) ≤ bFKCollisionBound N := by
  apply finite_and_ncard_le_of_uniform_final_sections
  intro a
  have bound := (original.restrictFrom a).originalGlobalCollisionBound_bFK_of_noSimultaneous
    hε (original.noSimultaneousCollisions_restrictFrom noSimultaneous a)
  have injective : Function.Injective (fun t : ℝ≥0 => a + (t : ℝ)) := by
    intro t u equal
    exact NNReal.coe_injective (add_left_cancel equal)
  rw [← original.image_collisionTimes_restrictFrom a]
  refine ⟨bound.collisionTimesFinite.image _, ?_⟩
  rw [Set.ncard_image_of_injective _ injective]
  exact bound.collisionCount_le

end Boltzmann.HardSphere
