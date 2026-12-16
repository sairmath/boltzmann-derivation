module

public import Boltzmann.HardSphere.AlexanderFirstEvent
public import Boltzmann.HardSphere.AlexanderFiniteTrajectoryPrefix

/-!
# The next actually enabled contact of a finite physical history

The governing property is evaluated on the genuinely reconstructed
admissible straight-tail extension. Its enabled candidate set is a subset
of a proved finite geometric contact-time set. Therefore its first event
exists whenever the set is nonempty, without a measurability assumption on
the property and without a collision-selection oracle. Disabled inward
contacts are retained as overlaps rather than reflected automatically.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere.BFK.PhysicalFiniteTrajectory

open Set
open Boltzmann.Kinetic
open scoped NNReal

variable {N d : ℕ} {ε : ℝ}

/-- Every checkpoint strictly inside the final tail is an exact free-flight
base point for every later time, with no change of physical velocity. -/
theorem rawTrajectory_freeTransport_from_tail (p : PhysicalFiniteTrajectory N d ε)
    (a t : ℝ≥0) (ha : p.knotTime p.collisionCount < (a : ℝ)) (hat : a ≤ t) (i : Fin N) :
    p.rawTrajectory t i = freeTransport ((t : ℝ) - (a : ℝ)) (p.rawTrajectory a i) := by
  rw [p.rawTrajectory_straightTail t (ha.trans_le (by exact_mod_cast hat)) i,
    p.rawTrajectory_straightTail a ha i]
  apply Prod.ext
  · change p.position p.collisionCount i +
      ((t : ℝ) - p.knotTime p.collisionCount) • p.velocity p.collisionCount i =
      (p.position p.collisionCount i +
        ((a : ℝ) - p.knotTime p.collisionCount) • p.velocity p.collisionCount i) +
        ((t : ℝ) - (a : ℝ)) • p.velocity p.collisionCount i
    module
  · rfl

/-- Actual enabled contact times after a chosen straight-tail checkpoint.
The property sees the entire closed physical history, not only the state. -/
def enabledTailContactTimes (p : PhysicalFiniteTrajectory N d ε)
    (Pro : ModifiedGoverningProperty d N ε) (a : ℝ≥0) : Set ℝ≥0 :=
  {t | a < t ∧ ∃ pair : DistinctParticlePair N,
    ModifiedCollisionEnabledAt Pro p.rawTrajectory p.rawTrajectory_admissible t pair}

/-- The enabled carrier is genuinely finite, even for a nonmeasurable
history-dependent Boolean governing property. -/
theorem finite_enabledTailContactTimes (p : PhysicalFiniteTrajectory N d ε)
    (hε : 0 < ε) (Pro : ModifiedGoverningProperty d N ε) (a : ℝ≥0)
    (ha : p.knotTime p.collisionCount < (a : ℝ))
    (initial : p.rawTrajectory a ∉ configurationContactBoundary d N ε) :
    (p.enabledTailContactTimes Pro a).Finite := by
  let shift : ℝ≥0 → ℝ := fun t => (t : ℝ) - (a : ℝ)
  have hinj : Function.Injective shift := by
    intro t s h
    exact NNReal.coe_injective (sub_left_inj.mp h)
  have hfinite := (finite_linearInwardContactTimes hε (p.rawTrajectory a) initial).preimage
    hinj.injOn
  apply hfinite.subset
  intro t ht
  obtain ⟨hat, pair, ⟨i, j, ω, _, hij, pre⟩, _⟩ := ht
  refine ⟨sub_pos.mpr (by exact_mod_cast hat), i, j, ω, hij, ?_⟩
  rw [← p.rawTrajectory_freeTransport_from_tail a t ha hat.le i,
    ← p.rawTrajectory_freeTransport_from_tail a t ha hat.le j]
  exact pre

/-- A nonempty enabled carrier has a unique least absolute event time. -/
theorem existsUnique_least_enabledTailContactTime (p : PhysicalFiniteTrajectory N d ε)
    (hε : 0 < ε) (Pro : ModifiedGoverningProperty d N ε) (a : ℝ≥0)
    (ha : p.knotTime p.collisionCount < (a : ℝ))
    (initial : p.rawTrajectory a ∉ configurationContactBoundary d N ε)
    (nonempty : (p.enabledTailContactTimes Pro a).Nonempty) :
    ∃! t : ℝ≥0, IsLeast (p.enabledTailContactTimes Pro a) t := by
  obtain ⟨t, ht, hleast⟩ := Set.exists_min_image (p.enabledTailContactTimes Pro a) id
    (p.finite_enabledTailContactTimes hε Pro a ha initial) nonempty
  have hmin : IsLeast (p.enabledTailContactTimes Pro a) t := ⟨ht, hleast⟩
  exact ⟨t, hmin, fun s hs => hs.unique hmin⟩

/-- There is no enabled collision between the checkpoint and the selected
event. This does not exclude disabled inward contacts in that interval. -/
theorem not_enabled_before_least (p : PhysicalFiniteTrajectory N d ε)
    (Pro : ModifiedGoverningProperty d N ε) {a t s : ℝ≥0}
    (least : IsLeast (p.enabledTailContactTimes Pro a) t)
    (has : a < s) (hst : s < t) (pair : DistinctParticlePair N) :
    ¬ ModifiedCollisionEnabledAt Pro p.rawTrajectory p.rawTrajectory_admissible s pair := by
  intro h
  exact (not_le_of_gt hst) (least.2 ⟨has, pair, h⟩)

/-- Every future incoming contact of a good tail is strictly incoming.
Its sign follows from real-time nongrazing geometry, not from the property. -/
theorem tailPrecollisional_coefficient_lt_zero (p : PhysicalFiniteTrajectory N d ε)
    (hε : 0 < ε) {a t : ℝ≥0} (ha : p.knotTime p.collisionCount < (a : ℝ))
    (hat : a ≤ t) (nongrazing : p.rawTrajectory a ∉ linearGrazingInitialSet d N ε)
    {i j : Fin N} (hij : i ≠ j) {ω : Boltzmann.Velocity d}
    (pre : PrecollisionalAtNormal ε (p.rawTrajectory t i) (p.rawTrajectory t j) ω) :
    collisionCoefficient (p.velocity p.collisionCount i) (p.velocity p.collisionCount j) ω < 0 := by
  have hpre : PrecollisionalAtNormal ε
      (freeTransport ((t : ℝ) - (a : ℝ)) (p.rawTrajectory a i))
      (freeTransport ((t : ℝ) - (a : ℝ)) (p.rawTrajectory a j)) ω := by
    rwa [← p.rawTrajectory_freeTransport_from_tail a t ha hat i,
      ← p.rawTrajectory_freeTransport_from_tail a t ha hat j]
  have h := linearPrecollisional_coefficient_lt_zero hε (p.rawTrajectory a) nongrazing hij hpre
  rw [p.rawTrajectory_straightTail a ha i, p.rawTrajectory_straightTail a ha j] at h
  exact h

/-- Every actual contact on a nongrazing tail has nonzero normal velocity,
including outward contacts that are not pre-collisional. -/
theorem tailContact_coefficient_ne_zero (p : PhysicalFiniteTrajectory N d ε)
    (hε : 0 < ε) {a t : ℝ≥0} (ha : p.knotTime p.collisionCount < (a : ℝ))
    (hat : a ≤ t) (nongrazing : p.rawTrajectory a ∉ linearGrazingInitialSet d N ε)
    {i j : Fin N} (hij : i ≠ j) {ω : Boltzmann.Velocity d}
    (contact : ContactAtNormal ε (p.rawTrajectory t i).1 (p.rawTrajectory t j).1 ω) :
    collisionCoefficient (p.rawTrajectory t i).2 (p.rawTrajectory t j).2 ω ≠ 0 := by
  intro hz
  have pre : PrecollisionalAtNormal ε (p.rawTrajectory t i) (p.rawTrajectory t j) ω :=
    ⟨contact, hz.le⟩
  have hneg := p.tailPrecollisional_coefficient_lt_zero hε ha hat nongrazing hij pre
  rw [p.rawTrajectory_straightTail t (ha.trans_le (by exact_mod_cast hat)) i,
    p.rawTrajectory_straightTail t (ha.trans_le (by exact_mod_cast hat)) j] at hz
  exact (ne_of_lt hneg) hz

/-- The unordered pair of any future contact on a good tail is unique,
regardless of which orientation or governing-property value was supplied. -/
theorem tailContact_pair_eq_or_swap (p : PhysicalFiniteTrajectory N d ε)
    (hε : 0 < ε) {a t : ℝ≥0} (ha : p.knotTime p.collisionCount < (a : ℝ))
    (hat : a ≤ t) (uniquePair : p.rawTrajectory a ∉ linearMultipleContactInitialSet d N ε)
    {i j k l : Fin N} (hij : i ≠ j) (hkl : k ≠ l)
    {ω ν : Boltzmann.Velocity d}
    (first : ContactAtNormal ε (p.rawTrajectory t i).1 (p.rawTrajectory t j).1 ω)
    (second : ContactAtNormal ε (p.rawTrajectory t k).1 (p.rawTrajectory t l).1 ν) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  apply linearContact_pair_eq_or_swap (p.rawTrajectory a) uniquePair hij hkl
    (t := (t : ℝ) - (a : ℝ))
  · change dist (freeTransport _ (p.rawTrajectory a i)).1
      (freeTransport _ (p.rawTrajectory a j)).1 = ε
    rw [← p.rawTrajectory_freeTransport_from_tail a t ha hat i,
      ← p.rawTrajectory_freeTransport_from_tail a t ha hat j]
    exact contactAtNormal_dist hε.le first
  · change dist (freeTransport _ (p.rawTrajectory a k)).1
      (freeTransport _ (p.rawTrajectory a l)).1 = ε
    rw [← p.rawTrajectory_freeTransport_from_tail a t ha hat k,
      ← p.rawTrajectory_freeTransport_from_tail a t ha hat l]
    exact contactAtNormal_dist hε.le second

/-- Actual history-dependent first-event selection: no enabled future
contact, or a least one with explicit oriented geometric data and strictly
incoming physical velocities. Disabled contacts need not be absent. -/
theorem no_enabledContact_or_exists_firstEnabledEvent (p : PhysicalFiniteTrajectory N d ε)
    (hε : 0 < ε) (Pro : ModifiedGoverningProperty d N ε) (a : ℝ≥0)
    (ha : p.knotTime p.collisionCount < (a : ℝ))
    (regular : p.rawTrajectory a ∉ alexanderLinearExceptionalSet d N ε) :
    p.enabledTailContactTimes Pro a = ∅ ∨
      ∃ (t : ℝ≥0) (i j : Fin N) (hij : i ≠ j) (ω : Boltzmann.Velocity d),
        IsLeast (p.enabledTailContactTimes Pro a) t ∧ a < t ∧
        PrecollisionalAtNormal ε (p.rawTrajectory t i) (p.rawTrajectory t j) ω ∧
        ModifiedCollisionEnabledAt Pro p.rawTrajectory p.rawTrajectory_admissible t
          (distinctParticlePair i j hij) ∧
        collisionCoefficient (p.velocity p.collisionCount i)
          (p.velocity p.collisionCount j) ω < 0 := by
  have initial : p.rawTrajectory a ∉ configurationContactBoundary d N ε :=
    fun h => regular (Or.inl (Or.inl h))
  have nongrazing : p.rawTrajectory a ∉ linearGrazingInitialSet d N ε :=
    fun h => regular (Or.inr h)
  by_cases hempty : p.enabledTailContactTimes Pro a = ∅
  · exact Or.inl hempty
  · obtain ⟨t, least, _⟩ := p.existsUnique_least_enabledTailContactTime hε Pro a ha initial
      (Set.nonempty_iff_ne_empty.mpr hempty)
    obtain ⟨hat, pair, hpair⟩ := least.1
    obtain ⟨i, j, ω, heq, hij, pre⟩ := hpair.1
    have hpairEq : pair = distinctParticlePair i j hij := Subtype.ext heq
    refine Or.inr ⟨t, i, j, hij, ω, least, hat, pre, ?_, ?_⟩
    · simpa only [← hpairEq] using hpair
    · exact p.tailPrecollisional_coefficient_lt_zero hε ha hat.le nongrazing hij pre

/-- The first enabled event can be represented in canonical particle order
without changing its time, gate value or physical collision coefficient. -/
theorem no_enabledContact_or_exists_orderedFirstEnabledEvent
    (p : PhysicalFiniteTrajectory N d ε) (hε : 0 < ε)
    (Pro : ModifiedGoverningProperty d N ε) (a : ℝ≥0)
    (ha : p.knotTime p.collisionCount < (a : ℝ))
    (regular : p.rawTrajectory a ∉ alexanderLinearExceptionalSet d N ε) :
    p.enabledTailContactTimes Pro a = ∅ ∨
      ∃ (t : ℝ≥0) (i j : Fin N) (hij : i < j) (ω : Boltzmann.Velocity d),
        IsLeast (p.enabledTailContactTimes Pro a) t ∧ a < t ∧
        PrecollisionalAtNormal ε (p.rawTrajectory t i) (p.rawTrajectory t j) ω ∧
        ModifiedCollisionEnabledAt Pro p.rawTrajectory p.rawTrajectory_admissible t
          (distinctParticlePair i j (ne_of_lt hij)) ∧
        collisionCoefficient (p.velocity p.collisionCount i)
          (p.velocity p.collisionCount j) ω < 0 := by
  rcases p.no_enabledContact_or_exists_firstEnabledEvent hε Pro a ha regular with h | h
  · exact Or.inl h
  · obtain ⟨t, i, j, hij, ω, least, hat, pre, enabled, hin⟩ := h
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Or.inr ⟨t, i, j, hlt, ω, least, hat, pre, enabled, hin⟩
    · refine Or.inr ⟨t, j, i, hgt, -ω, least, hat, precollisionalAtNormal_swap_neg pre, ?_, ?_⟩
      · rw [distinctParticlePair_swap]
        exact enabled
      · simpa only [collisionCoefficient_swap_neg] using hin

end Boltzmann.HardSphere.BFK.PhysicalFiniteTrajectory
