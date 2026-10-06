module

public import Boltzmann.HardSphere.AlexanderEnabledExtension

/-!
# Actual geometric contact uniqueness along the construction

The exceptional set excludes simultaneous geometric contacts, not merely
two velocity-jump witnesses. This module transports that exclusion along
the actual affine tail and through a real physical collision append.
Unordered particle pairs are retained by an explicit equality-or-swap
conclusion; no gate value or no-multiple-contact source premise is added
to the almost-everywhere construction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

/-- Every two distinct-label geometric contacts in a configuration have
the same unordered pair. This also covers outward and disabled contacts. -/
def HasUniqueContactPair {d N : ℕ} (ε : ℝ) (Z : Boltzmann.Configuration d N) : Prop :=
  ∀ i j k l : Fin N, i ≠ j → k ≠ l →
    dist (Z i).1 (Z j).1 = ε → dist (Z k).1 (Z l).1 = ε →
      (i = k ∧ j = l) ∨ (i = l ∧ j = k)

namespace BFK.PhysicalFiniteTrajectory

open scoped NNReal

variable {N d : ℕ} {ε : ℝ}

/-- The geometric unordered contact pair is unique on the complete closed
prefix, including all contacts not selected as collisions. -/
def UniqueContactPairThrough (p : PhysicalFiniteTrajectory N d ε) (a : ℝ≥0) : Prop :=
  ∀ t : ℝ≥0, t ≤ a → HasUniqueContactPair ε (p.rawTrajectory t)

/-- Exclusion of the actual real-time multiple-contact bad set controls
every point of the final affine tail after its regular restart. -/
theorem uniqueContactPair_on_tail (p : PhysicalFiniteTrajectory N d ε)
    (hε : 0 < ε) {a t : ℝ≥0} (ha : p.knotTime p.collisionCount < (a : ℝ))
    (hat : a ≤ t)
    (regular : p.rawTrajectory a ∉ linearMultipleContactInitialSet d N ε) :
    HasUniqueContactPair ε (p.rawTrajectory t) := by
  intro i j k l hij hkl first second
  obtain ⟨ω, hω⟩ := (exists_contactAtNormal_iff_dist_eq hε _ _).mpr first
  obtain ⟨ν, hν⟩ := (exists_contactAtNormal_iff_dist_eq hε _ _).mpr second
  exact p.tailContact_pair_eq_or_swap hε ha hat regular hij hkl hω hν

/-- A genuine contact-free interval preserves closed-prefix geometric
contact uniqueness, independently of any governing rule. -/
theorem UniqueContactPairThrough.extend_contactFree
    {p : PhysicalFiniteTrajectory N d ε} {a b : ℝ≥0}
    (uniquePair : p.UniqueContactPairThrough a)
    (noContact : ∀ t : ℝ≥0, a < t → t ≤ b → ∀ i j : Fin N,
      dist (p.rawTrajectory t i).1 (p.rawTrajectory t j).1 ≠ ε) :
    p.UniqueContactPairThrough b := by
  intro t ht i j k l hij hkl first second
  by_cases hta : t ≤ a
  · exact uniquePair t hta i j k l hij hkl first second
  · exact False.elim (noContact t (lt_of_not_ge hta) ht i j first)

/-- Closed-prefix equality and the actual affine restart exclusion
preserve geometric contact uniqueness through the newly appended event. -/
theorem appendCollision_uniqueContactPairThrough (p : PhysicalFiniteTrajectory N d ε)
    (L : ℝ) (hL : 0 < L) (i j : Fin N) (hij : i ≠ j)
    (ω : Boltzmann.Velocity d) (hω : ‖ω‖ = 1)
    (hc : (p.position p.collisionCount + L • p.velocity p.collisionCount) i -
      (p.position p.collisionCount + L • p.velocity p.collisionCount) j = ε • ω)
    (hin : collisionCoefficient (p.velocity p.collisionCount i)
      (p.velocity p.collisionCount j) ω < 0)
    (tail : ℝ) (htail : 0 < tail)
    (hε : 0 < ε) (a : ℝ≥0) (ha : p.knotTime p.collisionCount < (a : ℝ))
    (uniquePair : p.UniqueContactPairThrough a)
    (regular : p.rawTrajectory a ∉ alexanderLinearExceptionalSet d N ε) :
    (p.appendCollision L hL i j hij ω hω hc hin tail htail).UniqueContactPairThrough
      ((p.appendCollision L hL i j hij ω hω hc hin tail htail).eventTime
        (Fin.last p.collisionCount)) := by
  intro t ht
  rw [p.appendCollision_rawTrajectory_eq_of_le_eventTime
    L hL i j hij ω hω hc hin tail htail t ht]
  by_cases hta : t ≤ a
  · exact uniquePair t hta
  · exact p.uniqueContactPair_on_tail hε ha (le_of_not_ge hta)
      (fun h => regular (Or.inl (Or.inr h)))

end BFK.PhysicalFiniteTrajectory

end Boltzmann.HardSphere
