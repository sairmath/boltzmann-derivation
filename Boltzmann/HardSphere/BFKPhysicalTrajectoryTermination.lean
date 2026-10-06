module

public import Boltzmann.HardSphere.BFKPhysicalTrajectoryExtension
public import Boltzmann.HardSphere.BFKCollisionBound
public import Mathlib.Order.WellFounded
public import Mathlib.Logic.Relation

/-!
# Termination of actual finite hard-sphere collision extension

The BFK bound, already proved from Euclidean reflection geometry, makes the
actual collision-append relation well founded in its forward direction.
Consequently every physical history admits a terminal finite extension.
The same general termination argument applies to any explicitly restricted
append relation or invariant subset. It does not provide, or assume to have
proved, an almost-everywhere first-event invariant for Alexander's theorem.

Unrestricted terminality means exactly that the final affine piece has no
future strictly incoming contact. Grazing contact is not silently excluded:
every remaining pre-collisional contact has zero coefficient and its actual
hard-sphere pair update is the identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere.BFK.PhysicalFiniteTrajectory

variable {N d : ℕ} {ε : ℝ}

/-- One actual extension, with positive flight and tail, explicit ordered
distinct labels, unit oriented normal, exact contact, and strict incoming sign. -/
def IsCollisionExtension (p q : PhysicalFiniteTrajectory N d ε) : Prop :=
  ∃ (L : ℝ) (hL : 0 < L) (i j : Fin N) (hij : i ≠ j)
    (ω : Boltzmann.Velocity d) (hω : ‖ω‖ = 1)
    (hc : (p.position p.collisionCount + L • p.velocity p.collisionCount) i -
      (p.position p.collisionCount + L • p.velocity p.collisionCount) j = ε • ω)
    (hin : collisionCoefficient (p.velocity p.collisionCount i)
      (p.velocity p.collisionCount j) ω < 0)
    (tail : ℝ) (htail : 0 < tail),
    q = p.appendCollision L hL i j hij ω hω hc hin tail htail

/-- Every actual extension adds exactly one collision. -/
theorem IsCollisionExtension.collisionCount {p q : PhysicalFiniteTrajectory N d ε}
    (h : IsCollisionExtension p q) : q.collisionCount = p.collisionCount + 1 := by
  obtain ⟨L, hL, i, j, hij, ω, hω, hc, hin, tail, htail, rfl⟩ := h
  rfl

/-- Every actual extension preserves the initial position and velocity exactly. -/
theorem IsCollisionExtension.initial {p q : PhysicalFiniteTrajectory N d ε}
    (h : IsCollisionExtension p q) :
    q.position 0 = p.position 0 ∧ q.velocity 0 = p.velocity 0 := by
  obtain ⟨L, hL, i, j, hij, ω, hω, hc, hin, tail, htail, rfl⟩ := h
  exact ⟨p.appendCollision_position L hL i j hij ω hω hc hin tail htail 0 (Nat.zero_le _),
    p.appendCollision_velocity L hL i j hij ω hω hc hin tail htail 0 (Nat.zero_le _)⟩

/-- Any finite chain of actual extensions preserves the initial phase point. -/
theorem collisionExtensionReach_initial {p q : PhysicalFiniteTrajectory N d ε}
    (h : Relation.ReflTransGen IsCollisionExtension p q) :
    q.position 0 = p.position 0 ∧ q.velocity 0 = p.velocity 0 := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | tail _ he ih => exact ⟨he.initial.1.trans ih.1, he.initial.2.trans ih.2⟩

/-- Forward actual collision extension is well founded. The decreasing rank
is the remaining integer BFK allowance; its upper bound is a theorem, not a
certificate field or an additional assumption. -/
theorem collisionExtension_wellFounded (hε : 0 < ε) :
    WellFounded (fun q p : PhysicalFiniteTrajectory N d ε => IsCollisionExtension p q) := by
  apply (measure (fun p : PhysicalFiniteTrajectory N d ε =>
    ⌊bFKCollisionBound N⌋₊ - p.collisionCount)).wf.mono
  intro q p h
  have hq : q.collisionCount ≤ ⌊bFKCollisionBound N⌋₊ :=
    Nat.le_floor (q.collisionCount_le_bFKCollisionBound hε)
  have hc := h.collisionCount
  change ⌊bFKCollisionBound N⌋₊ - q.collisionCount <
    ⌊bFKCollisionBound N⌋₊ - p.collisionCount
  omega

/-- General termination for any explicitly chosen restriction of actual
collision extension. This theorem does not supply the restriction's physical
first-event or almost-everywhere invariance properties. -/
theorem exists_terminal_of_extension_relation (hε : 0 < ε)
    (R : PhysicalFiniteTrajectory N d ε → PhysicalFiniteTrajectory N d ε → Prop)
    (hR : ∀ p q, R p q → IsCollisionExtension p q)
    (p : PhysicalFiniteTrajectory N d ε) :
    ∃ q, Relation.ReflTransGen R p q ∧ ∀ r, ¬R q r := by
  have hw : WellFounded (fun q p => R p q) :=
    (collisionExtension_wellFounded hε).mono (fun q p h => hR p q h)
  obtain ⟨q, hq, hmin⟩ := hw.has_min
    {q | Relation.ReflTransGen R p q} ⟨p, Relation.ReflTransGen.refl⟩
  exact ⟨q, hq, fun r hr => hmin r (hq.tail hr) hr⟩

/-- General invariant-subset termination. The predicate is an explicit
parameter, not a claimed Alexander almost-everywhere good-history invariant. -/
theorem exists_terminal_invariant (hε : 0 < ε)
    (I : PhysicalFiniteTrajectory N d ε → Prop)
    (p : PhysicalFiniteTrajectory N d ε) (hp : I p) :
    ∃ q, I q ∧
      Relation.ReflTransGen (fun a b => IsCollisionExtension a b ∧ I b) p q ∧
      ∀ r, IsCollisionExtension q r → ¬I r := by
  obtain ⟨q, hq, ht⟩ := exists_terminal_of_extension_relation hε
    (fun a b => IsCollisionExtension a b ∧ I b) (fun _ _ h => h.1) p
  have hI : I q := by
    induction hq with
    | refl => exact hp
    | tail _ he _ => exact he.2
  exact ⟨q, hI, hq, fun r hr hi => ht r ⟨hr, hi⟩⟩

/-- The final affine piece has no future strictly incoming oriented contact.
The statement retains positive time, distinct labels, diameter, and unit normal. -/
def NoFutureStrictIncomingContact (p : PhysicalFiniteTrajectory N d ε) : Prop :=
  ∀ (L : ℝ), 0 < L → ∀ (i j : Fin N), i ≠ j →
    ∀ (ω : Boltzmann.Velocity d), ‖ω‖ = 1 →
      (p.position p.collisionCount + L • p.velocity p.collisionCount) i -
        (p.position p.collisionCount + L • p.velocity p.collisionCount) j = ε • ω →
      ¬collisionCoefficient (p.velocity p.collisionCount i)
        (p.velocity p.collisionCount j) ω < 0

/-- Terminality of the actual append relation is exactly absence of future
strictly incoming contacts, rather than an assumed count or oracle. -/
theorem no_extension_iff_noFutureStrictIncomingContact (p : PhysicalFiniteTrajectory N d ε) :
    (∀ q, ¬IsCollisionExtension p q) ↔ p.NoFutureStrictIncomingContact := by
  constructor
  · intro ht L hL i j hij ω hω hc hin
    exact ht (p.appendCollision L hL i j hij ω hω hc hin 1 zero_lt_one)
      ⟨L, hL, i, j, hij, ω, hω, hc, hin, 1, zero_lt_one, rfl⟩
  · intro ht q he
    obtain ⟨L, hL, i, j, hij, ω, hω, hc, hin, tail, htail, _⟩ := he
    exact ht L hL i j hij ω hω hc hin

/-- Every finite physical history has an actual finite terminal extension.
Initial phase data are retained, and terminality is stated as an exact
future-contact condition. No collision-count assumption occurs. -/
theorem exists_terminal_extension (hε : 0 < ε) (p : PhysicalFiniteTrajectory N d ε) :
    ∃ q, Relation.ReflTransGen IsCollisionExtension p q ∧
      q.position 0 = p.position 0 ∧ q.velocity 0 = p.velocity 0 ∧
      q.NoFutureStrictIncomingContact := by
  obtain ⟨q, hq, ht⟩ := exists_terminal_of_extension_relation hε
    IsCollisionExtension (fun _ _ h => h) p
  exact ⟨q, hq, (collisionExtensionReach_initial hq).1,
    (collisionExtensionReach_initial hq).2,
    (no_extension_iff_noFutureStrictIncomingContact q).mp ht⟩

/-- Every remaining incoming contact on a terminal affine tail is grazing.
This explicitly keeps the zero-coefficient case instead of deleting it. -/
theorem NoFutureStrictIncomingContact.coefficient_eq_zero
    {p : PhysicalFiniteTrajectory N d ε} (ht : p.NoFutureStrictIncomingContact)
    (L : ℝ) (hL : 0 < L) (i j : Fin N) (hij : i ≠ j)
    (ω : Boltzmann.Velocity d) (hω : ‖ω‖ = 1)
    (hc : (p.position p.collisionCount + L • p.velocity p.collisionCount) i -
      (p.position p.collisionCount + L • p.velocity p.collisionCount) j = ε • ω)
    (hin : collisionCoefficient (p.velocity p.collisionCount i)
      (p.velocity p.collisionCount j) ω ≤ 0) :
    collisionCoefficient (p.velocity p.collisionCount i)
      (p.velocity p.collisionCount j) ω = 0 := by
  exact le_antisymm hin (not_lt.mp (ht L hL i j hij ω hω hc))

/-- A future incoming contact on the terminal straight piece cannot produce
an actual collision update: the hard-sphere map is exactly the identity. -/
theorem NoFutureStrictIncomingContact.collision_identity
    {p : PhysicalFiniteTrajectory N d ε} (ht : p.NoFutureStrictIncomingContact)
    (L : ℝ) (hL : 0 < L) (i j : Fin N) (hij : i ≠ j)
    (ω : Boltzmann.Velocity d) (hω : ‖ω‖ = 1)
    (hc : (p.position p.collisionCount + L • p.velocity p.collisionCount) i -
      (p.position p.collisionCount + L • p.velocity p.collisionCount) j = ε • ω)
    (hin : collisionCoefficient (p.velocity p.collisionCount i)
      (p.velocity p.collisionCount j) ω ≤ 0) :
    configurationCollision i j ω (p.velocity p.collisionCount) =
      p.velocity p.collisionCount := by
  have hz := ht.coefficient_eq_zero L hL i j hij ω hω hc hin
  rw [configurationCollision_eq_reflection _ _ _ hij _, inner_collisionCylinderNormal, hz]
  simp

end Boltzmann.HardSphere.BFK.PhysicalFiniteTrajectory
