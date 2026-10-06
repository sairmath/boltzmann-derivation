module

public import Boltzmann.HardSphere.AlexanderEnabledFirstEvent

/-!
# Exact governing-rule preservation under a selected physical append

Collision predicates are pulled through the actual chronological schedule,
including their unordered particle-pair carrier. A least enabled contact
can then be reflected while preserving the governing collision iff through
the new event. Uniqueness of the contact pair is proved from the concrete
real-time exceptional-set exclusion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere.BFK.PhysicalFiniteTrajectory

open Set
open scoped NNReal BigOperators

variable {N d : ℕ} {ε : ℝ}

/-- Every physical collision occurs no later than the final outgoing
vertex time. This is an inequality of actual cumulative durations. -/
theorem eventTime_le_finalKnot (p : PhysicalFiniteTrajectory N d ε)
    (k : Fin p.collisionCount) : (p.eventTime k : ℝ) ≤ p.knotTime p.collisionCount := by
  change (∑ l ∈ Finset.range (k + 1), p.flightDuration l) ≤
    ∑ l ∈ Finset.range p.collisionCount, p.flightDuration l
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
  intro l hl _
  exact (p.flightDuration_pos l (Finset.mem_range.mp hl).le).le

/-- The exact unordered pair carrier at every reconstructed collision. -/
theorem rawTrajectory_particlePairCollision_iff (p : PhysicalFiniteTrajectory N d ε)
    (t : ℝ≥0) (pair : DistinctParticlePair N) :
    ParticlePairCollisionAt ε p.rawTrajectory t pair ↔
      ∃ k : Fin p.collisionCount, p.eventTime k = t ∧
        pair.1 = Sym2.mk (p.first k) (p.second k) := by
  constructor
  · rintro ⟨i, j, ω, hp, hc⟩
    have ht : t ∈ collisionTimes ε p.rawTrajectory := ⟨i, j, ω, hc⟩
    rw [p.rawTrajectory_collisionTimes_eq] at ht
    obtain ⟨k, rfl⟩ := ht
    exact ⟨k, rfl, hp.trans (Sym2.eq_iff.mpr
      (hc.eq_or_swap (p.rawTrajectory_collisionAtPair k)))⟩
  · rintro ⟨k, rfl, hp⟩
    exact ⟨p.first k, p.second k, p.normal k, hp, p.rawTrajectory_collisionAtPair k⟩

/-- The straight terminal piece contains no genuine collision, retaining
the strict boundary that excludes the incoming last-event value. -/
theorem rawTrajectory_no_collision_on_tail (p : PhysicalFiniteTrajectory N d ε)
    (t : ℝ≥0) (ht : p.knotTime p.collisionCount < (t : ℝ)) :
    ¬ CollisionAt ε p.rawTrajectory t := by
  intro hc
  have hmem : t ∈ collisionTimes ε p.rawTrajectory := hc
  rw [p.rawTrajectory_collisionTimes_eq] at hmem
  obtain ⟨k, hk⟩ := hmem
  have hle := p.eventTime_le_finalKnot k
  rw [hk] at hle
  exact (not_le_of_gt ht) hle

section Append

variable (p : PhysicalFiniteTrajectory N d ε)
  (L : ℝ) (hL : 0 < L) (i j : Fin N) (hij : i ≠ j)
  (ω : Boltzmann.Velocity d) (hω : ‖ω‖ = 1)
  (hc : (p.position p.collisionCount + L • p.velocity p.collisionCount) i -
    (p.position p.collisionCount + L • p.velocity p.collisionCount) j = ε • ω)
  (hin : collisionCoefficient (p.velocity p.collisionCount i)
    (p.velocity p.collisionCount j) ω < 0)
  (tail : ℝ) (htail : 0 < tail)

local notation "q" => p.appendCollision L hL i j hij ω hω hc hin tail htail
local notation "τ" => eventTime (q) (Fin.last p.collisionCount)

/-- Before the newly appended event, the exact unordered-pair collision
predicate is unchanged, including its outgoing right-limit requirement. -/
theorem appendCollision_particlePairCollision_iff_before (t : ℝ≥0) (ht : t < τ)
    (pair : DistinctParticlePair N) :
    ParticlePairCollisionAt ε (q).rawTrajectory t pair ↔
      ParticlePairCollisionAt ε p.rawTrajectory t pair := by
  rw [(q).rawTrajectory_particlePairCollision_iff, p.rawTrajectory_particlePairCollision_iff]
  constructor
  · rintro ⟨k, hkt, hp⟩
    have hk : (k : ℕ) < p.collisionCount := by
      by_contra h
      have hkbound : (k : ℕ) < p.collisionCount + 1 := k.isLt
      have he : k = Fin.last p.collisionCount := Fin.ext (by simp only [Fin.val_last]; omega)
      rw [he] at hkt
      exact (ne_of_lt ht) hkt.symm
    let old : Fin p.collisionCount := ⟨k, hk⟩
    have hcast : old.castSucc = k := Fin.ext rfl
    have htime := p.appendCollision_eventTime_castSucc L hL i j hij ω hω hc hin tail htail old
    rw [hcast] at htime
    refine ⟨old, htime.symm.trans hkt, ?_⟩
    have hdata := p.appendCollision_eventData L hL i j hij ω hω hc hin tail htail k hk
    simpa only [hdata.1, hdata.2.1] using hp
  · rintro ⟨k, hkt, hp⟩
    refine ⟨k.castSucc, ?_, ?_⟩
    · rw [p.appendCollision_eventTime_castSucc L hL i j hij ω hω hc hin tail htail, hkt]
    · have hdata := p.appendCollision_eventData L hL i j hij ω hω hc hin tail htail k k.isLt
      simpa only [Fin.val_castSucc, hdata.1, hdata.2.1] using hp

/-- At the new event, the exact colliding unordered pair is the pair
actually appended, not a pair chosen from a count comparison. -/
theorem appendCollision_particlePairCollision_iff_new (pair : DistinctParticlePair N) :
    ParticlePairCollisionAt ε (q).rawTrajectory τ pair ↔ pair.1 = Sym2.mk i j := by
  rw [(q).rawTrajectory_particlePairCollision_iff]
  constructor
  · rintro ⟨k, hk, hp⟩
    have he := (q).eventTime_strictMono.injective hk
    subst k
    simpa [appendCollision] using hp
  · intro hp
    refine ⟨Fin.last p.collisionCount, rfl, ?_⟩
    simpa [appendCollision] using hp

end Append

/-- The exact governing collision iff on a closed finite time prefix. This
is an invariant of the construction, not a replacement existence premise. -/
def GoverningCorrectThrough (p : PhysicalFiniteTrajectory N d ε)
    (Pro : ModifiedGoverningProperty d N ε) (a : ℝ≥0) : Prop :=
  ∀ t : ℝ≥0, t ≤ a → ∀ pair : DistinctParticlePair N,
    ParticlePairCollisionAt ε p.rawTrajectory t pair ↔
      ModifiedCollisionEnabledAt Pro p.rawTrajectory p.rawTrajectory_admissible t pair

/-- All actual contacts on a closed reference prefix are nongrazing,
whether inward, outward, reflected or disabled by the governing rule. -/
def NongrazingThrough (p : PhysicalFiniteTrajectory N d ε) (a : ℝ≥0) : Prop :=
  ∀ t : ℝ≥0, t ≤ a → ∀ i j : Fin N, i ≠ j → ∀ ω : Boltzmann.Velocity d,
    ContactAtNormal ε (p.rawTrajectory t i).1 (p.rawTrajectory t j).1 ω →
      collisionCoefficient (p.rawTrajectory t i).2 (p.rawTrajectory t j).2 ω ≠ 0

section GoverningAppend

variable (p : PhysicalFiniteTrajectory N d ε)
  (L : ℝ) (hL : 0 < L) (i j : Fin N) (hij : i ≠ j)
  (ω : Boltzmann.Velocity d) (hω : ‖ω‖ = 1)
  (hc : (p.position p.collisionCount + L • p.velocity p.collisionCount) i -
    (p.position p.collisionCount + L • p.velocity p.collisionCount) j = ε • ω)
  (hin : collisionCoefficient (p.velocity p.collisionCount i)
    (p.velocity p.collisionCount j) ω < 0)
  (tail : ℝ) (htail : 0 < tail)

local notation "q" => p.appendCollision L hL i j hij ω hω hc hin tail htail
local notation "τ" => eventTime (q) (Fin.last p.collisionCount)

/-- Nongrazing is preserved through the selected event by actual closed
prefix equality and the proved real-time grazing exclusion at the restart. -/
theorem appendCollision_nongrazingThrough
    (hε : 0 < ε) (a : ℝ≥0) (ha : p.knotTime p.collisionCount < (a : ℝ))
    (nongrazing : p.NongrazingThrough a)
    (regular : p.rawTrajectory a ∉ alexanderLinearExceptionalSet d N ε) :
    (q).NongrazingThrough τ := by
  intro t ht k l hkl ν contact
  have he := p.appendCollision_rawTrajectory_eq_of_le_eventTime
    L hL i j hij ω hω hc hin tail htail t ht
  rw [he] at contact ⊢
  by_cases hta : t ≤ a
  · exact nongrazing t hta k l hkl ν contact
  · exact p.tailContact_coefficient_ne_zero hε ha (le_of_not_ge hta)
      (fun h => regular (Or.inr h)) hkl contact

/-- Selecting the least actually enabled contact and performing its real
elastic update preserves the full governing collision iff through the new
event. Other contacts between the checkpoint and event can be overlaps. -/
theorem appendCollision_governingCorrectThrough
    (hε : 0 < ε) (Pro : ModifiedGoverningProperty d N ε) (a : ℝ≥0)
    (ha : p.knotTime p.collisionCount < (a : ℝ))
    (correct : p.GoverningCorrectThrough Pro a)
    (regular : p.rawTrajectory a ∉ alexanderLinearExceptionalSet d N ε)
    (least : IsLeast (p.enabledTailContactTimes Pro a) τ) :
    (q).GoverningCorrectThrough Pro τ := by
  have hat : a < τ := least.1.1
  have hunique : p.rawTrajectory a ∉ linearMultipleContactInitialSet d N ε :=
    fun h => regular (Or.inl (Or.inr h))
  have hprefix := p.appendCollision_rawTrajectory_eq_of_le_eventTime
    L hL i j hij ω hω hc hin tail htail τ le_rfl
  have hpre : ContactAtNormal ε (p.rawTrajectory τ i).1 (p.rawTrajectory τ j).1 ω := by
    have h := ((q).rawTrajectory_collisionAtPair (Fin.last p.collisionCount)).precollisional.2.1
    have hi : (q).first (Fin.last p.collisionCount) = i := by simp [appendCollision]
    have hj : (q).second (Fin.last p.collisionCount) = j := by simp [appendCollision]
    have hn : (q).normal (Fin.last p.collisionCount) = ω := by simp [appendCollision]
    rw [hi, hj, hn] at h
    rw [hprefix] at h
    exact h
  have hepair : ∀ pair : DistinctParticlePair N,
      ModifiedCollisionEnabledAt Pro p.rawTrajectory p.rawTrajectory_admissible τ pair →
      pair.1 = Sym2.mk i j := by
    intro pair enabled
    obtain ⟨k, l, ν, hp, hkl, pre⟩ := enabled.1
    exact hp.trans (Sym2.eq_iff.mpr
      (p.tailContact_pair_eq_or_swap hε ha hat.le hunique hkl hij pre.1 hpre))
  have heiff : ∀ pair : DistinctParticlePair N,
      ModifiedCollisionEnabledAt Pro p.rawTrajectory p.rawTrajectory_admissible τ pair ↔
      pair.1 = Sym2.mk i j := by
    intro pair
    constructor
    · exact hepair pair
    · intro hp
      obtain ⟨_, other, enabled⟩ := least.1
      have he : pair = other := Subtype.ext (hp.trans (hepair other enabled).symm)
      simpa only [he] using enabled
  intro t ht pair
  rw [p.appendCollision_enabled_iff L hL i j hij ω hω hc hin tail htail Pro t ht pair]
  rcases lt_or_eq_of_le ht with hbefore | rfl
  · rw [p.appendCollision_particlePairCollision_iff_before
      L hL i j hij ω hω hc hin tail htail t hbefore pair]
    by_cases hta : t ≤ a
    · exact correct t hta pair
    · have hNoEnabled := p.not_enabled_before_least Pro least (lt_of_not_ge hta) hbefore pair
      have hNoCollision : ¬ ParticlePairCollisionAt ε p.rawTrajectory t pair := by
        rintro ⟨k, l, ν, _, collision⟩
        exact p.rawTrajectory_no_collision_on_tail t
          (ha.trans (by exact_mod_cast lt_of_not_ge hta)) ⟨k, l, ν, collision⟩
      exact iff_of_false hNoCollision hNoEnabled
  · rw [p.appendCollision_particlePairCollision_iff_new
      L hL i j hij ω hω hc hin tail htail pair]
    exact (heiff pair).symm

end GoverningAppend

end Boltzmann.HardSphere.BFK.PhysicalFiniteTrajectory
