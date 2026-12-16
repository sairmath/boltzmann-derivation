module

public import Boltzmann.HardSphere.AlexanderScatteringTailDomain
public import Boltzmann.HardSphere.AlexanderOriginalOneCollisionEndcaps
public import Boltzmann.HardSphere.AlexanderOriginalLocalTimeTranslation
public import Boltzmann.HardSphere.AlexanderOneCollisionInverse

/-!
# Constructed open original extensions of geometric scattering tails

Strict separation at the tail origin supplies a genuine two-sided free
germ. Combining that germ with the entire geometric half-line constructs
original laws on arbitrarily long intervals extending strictly across the
origin. The past case reverses velocities only in a free geometric formula;
it never reverses a physical path through incoming collision values.

These are actual local original certificates derived from geometry, not
new realization premises. They will permit overlap gluing at both ends of
a finite original collision history. All finite dimensions and label sets
are retained; positive diameter is explicit in the original-law results.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open Boltzmann.Kinetic

/-- A genuine compact free window, with its exact translated clock,
constructs every original law on the corresponding open interval. -/
theorem originalOnOpenInterval_shiftedFree_of_realWindow
    {d N : ℕ} {ε a b center : ℝ} {Z : Boltzmann.Configuration d N}
    (positive : 0 < ε) (order : a < b)
    (separated : Z ∈ originalZeroCollisionRealWindowDomain d N ε
      (a - center) (b - center)) :
    OriginalHardSphereTrajectoryOnOpenInterval ε
      (fun t => configurationFreeTransport (t - center) Z) a b := by
  have translated :=
    (originalOnOpenInterval_configurationFreeTransport_of_realWindow positive
      (sub_lt_sub_right order center) separated).translateTime (-center)
  simpa only [sub_neg_eq_add, sub_add_cancel, neg_add_eq_sub] using translated

/-- Reversing velocities in a geometric future tail gives strict
separation of the actual un-reversed free shear at every past time. -/
theorem alexander_strictFree_of_reversedTail
    {d N : ℕ} {ε t : ℝ} {Z : Boltzmann.Configuration d N}
    (tail : reverseConfigurationVelocities Z ∈
      alexanderNondegenerateFreeTailDomain d N ε) (past : t ≤ 0)
    (i j : Fin N) (different : i ≠ j) :
    ε < dist (configurationFreeTransport t Z i).1
      (configurationFreeTransport t Z j).1 := by
  have separated := (tail i j different).2 (-t) (neg_nonneg.mpr past)
  simpa only [configurationFreeTransport, reverseConfigurationVelocities,
    freeTransport, smul_neg, neg_smul, neg_neg] using separated

/-- The whole geometric future and a derived free germ construct
original intervals of EVERY length beyond the same origin. -/
theorem alexander_futureTail_original_extensions
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (positive : 0 < ε) (tail : Z ∈ alexanderNondegenerateFreeTailDomain d N ε)
    (center : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ b : ℝ, center < b →
      OriginalHardSphereTrajectoryOnOpenInterval ε
        (fun t => configurationFreeTransport (t - center) Z) (center - r) b := by
  have strict : ∀ i j : Fin N, i ≠ j → ε < dist (Z i).1 (Z j).1 := by
    intro i j different
    simpa only [configurationFreeTransport, freeTransport_zero] using
      (tail i j different).2 0 le_rfl
  obtain ⟨r, radius, germ⟩ := exists_zeroCollisionRealWindow_of_strictSeparation strict
  refine ⟨r, radius, ?_⟩
  intro b later
  apply originalOnOpenInterval_shiftedFree_of_realWindow positive (by linarith)
  intro t ht i j different
  by_cases nonnegative : 0 ≤ t
  · exact (tail i j different).2 t nonnegative
  · apply germ t ?_ i j different
    constructor <;> linarith [ht.1, lt_of_not_ge nonnegative]

/-- The geometric reversed tail and a derived free germ construct
original intervals extending arbitrarily far into the ACTUAL past. -/
theorem alexander_pastTail_original_extensions
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (positive : 0 < ε) (tail : reverseConfigurationVelocities Z ∈
      alexanderNondegenerateFreeTailDomain d N ε) (center : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ a : ℝ, a < center →
      OriginalHardSphereTrajectoryOnOpenInterval ε
        (fun t => configurationFreeTransport (t - center) Z) a (center + r) := by
  have strict : ∀ i j : Fin N, i ≠ j → ε < dist (Z i).1 (Z j).1 := by
    intro i j different
    simpa only [configurationFreeTransport, freeTransport_zero] using
      alexander_strictFree_of_reversedTail tail (show (0 : ℝ) ≤ 0 from le_rfl) i j different
  obtain ⟨r, radius, germ⟩ := exists_zeroCollisionRealWindow_of_strictSeparation strict
  refine ⟨r, radius, ?_⟩
  intro a earlier
  apply originalOnOpenInterval_shiftedFree_of_realWindow positive (by linarith)
  intro t ht i j different
  by_cases nonpositive : t ≤ 0
  · exact alexander_strictFree_of_reversedTail tail nonpositive i j different
  · apply germ t ?_ i j different
    constructor <;> linarith [ht.2, lt_of_not_ge nonpositive]

end Boltzmann.HardSphere
