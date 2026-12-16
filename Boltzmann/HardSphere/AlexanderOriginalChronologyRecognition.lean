module

public import Boltzmann.HardSphere.AlexanderOriginalOutgoingConfiguration
public import Boltzmann.HardSphere.AlexanderOriginalFinitePrefix
public import Boltzmann.HardSphere.AlexanderOriginalBranchChronology

/-!
# Recognizing an actual isolated collision as a geometric chronology cell

The hypotheses are genuine gaps in the actual original collision carrier,
an actual collision between them, actual endpoint freeness, and uniqueness
of its unordered particle pair. The resulting root, normal and both whole
flight configurations are derived from the source equations. No candidate
trajectory or chronology-membership premise is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open Boltzmann.Kinetic
open scoped NNReal Topology

/-- Under actual unordered-pair uniqueness at one event, the full outgoing
configuration is exactly that event's two-particle elastic update. -/
theorem OriginalHardSphereTrajectory.outgoingConfiguration_eq_collisionUpdate_of_uniquePair
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) {c : ℝ≥0}
    {i j : Fin N} {ω : Boltzmann.Velocity d}
    (collision : OriginalCollisionAtPair ε γ c i j ω)
    (uniquePair : ∀ k l : Fin N, ∀ η : Boltzmann.Velocity d,
      OriginalCollisionAtPair ε γ c k l η →
        (k = i ∧ l = j) ∨ (k = j ∧ l = i)) :
    original.outgoingConfiguration c = configurationCollisionUpdate (γ c) i j ω := by
  funext k
  have pair := original.outgoingConfiguration_pair collision
  by_cases first : k = i
  · subst k
    rw [configurationCollisionUpdate_apply_first _ _ _ _ collision.distinct]
    exact congrArg Prod.fst pair
  · by_cases second : k = j
    · subst k
      rw [configurationCollisionUpdate_apply_second]
      exact congrArg Prod.snd pair
    · rw [configurationCollisionUpdate_apply_other _ _ _ _ _ first second]
      apply original.outgoingConfiguration_apply_eq_of_not_particleCollision
      rintro ⟨l, η, event⟩
      rcases uniquePair k l η event with selected | selected
      · exact first selected.1
      · exact second selected.1

private theorem original_strict_other_pair_on_isolated_interval
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    {a c b : ℝ≥0} (leftGap : OriginalCollisionFreeInterval ε γ a c)
    (rightGap : OriginalCollisionFreeInterval ε γ c b)
    {i j : Fin N} (leftFree : ¬ OriginalCollisionAt ε γ a)
    (rightFree : ¬ OriginalCollisionAt ε γ b)
    (uniquePair : ∀ k l : Fin N, ∀ η : Boltzmann.Velocity d,
      OriginalCollisionAtPair ε γ c k l η →
        (k = i ∧ l = j) ∨ (k = j ∧ l = i))
    (k l : Fin N) (distinct : k ≠ l)
    (other : ¬ ((k = i ∧ l = j) ∨ (k = j ∧ l = i)))
    (t : ℝ≥0) (ht : t ∈ Icc a b) : ε < dist (γ t k).1 (γ t l).1 := by
  have notContact : dist (γ t k).1 (γ t l).1 ≠ ε := by
    intro distance
    obtain ⟨η, event⟩ := (original.exists_originalCollisionAtPair_iff_dist_eq hε).mpr
      ⟨distinct, distance⟩
    have actual : OriginalCollisionAt ε γ t := ⟨k, l, η, event⟩
    rcases lt_trichotomy t c with before | rfl | after
    · rcases eq_or_lt_of_le ht.1 with rfl | fromLeft
      · exact leftFree actual
      · exact (Set.disjoint_left.mp leftGap.2 ⟨fromLeft, before⟩) actual
    · exact other (uniquePair k l η event)
    · rcases lt_or_eq_of_le ht.2 with toRight | rfl
      · exact (Set.disjoint_left.mp rightGap.2 ⟨after, toRight⟩) actual
      · exact rightFree actual
  exact lt_of_le_of_ne (original.remainsNonoverlapping t k l distinct) notContact.symm

/-- An actual collision isolated by genuine left/right gaps belongs to
the exact geometric one-collision chronology domain when viewed from the
left endpoint. Endpoint collisions are explicitly excluded, while the
interior event retains its incoming value and its oriented normal. -/
theorem OriginalHardSphereTrajectory.mem_oneCollisionChronologyDomain_of_isolated_collision
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    {a c b : ℝ≥0} (leftGap : OriginalCollisionFreeInterval ε γ a c)
    (rightGap : OriginalCollisionFreeInterval ε γ c b)
    {i j : Fin N} {ω : Boltzmann.Velocity d}
    (collision : OriginalCollisionAtPair ε γ c i j ω)
    (leftFree : ¬ OriginalCollisionAt ε γ a)
    (rightFree : ¬ OriginalCollisionAt ε γ b)
    (uniquePair : ∀ k l : Fin N, ∀ η : Boltzmann.Velocity d,
      OriginalCollisionAtPair ε γ c k l η →
        (k = i ∧ l = j) ∨ (k = j ∧ l = i)) :
    γ a ∈ oneCollisionChronologyDomain ε ((b : ℝ) - a) i j := by
  have ac : (a : ℝ) < c := leftGap.1
  have cb : (c : ℝ) < b := rightGap.1
  have incoming := original.configurationAffine_on_Icc_of_collisionFree leftGap leftFree
  have stateAtContact := incoming c ⟨leftGap.1.le, le_rfl⟩
  have contact : ContactAtNormal ε (freeTransport ((c : ℝ) - a) (γ a i)).1
      (freeTransport ((c : ℝ) - a) (γ a j)).1 ω := by
    have observed := collision.contact
    rw [stateAtContact] at observed
    exact observed
  have coefficient : collisionCoefficient (γ a i).2 (γ a j).2 ω < 0 := by
    have observed := original.collisionCoefficient_lt_zero hε collision
    rw [stateAtContact] at observed
    exact observed
  have rootData := oneCollision_data_of_strictContact hε (γ a) i j ω contact coefficient
    (sub_pos.mpr ac) (sub_lt_sub_right cb (a : ℝ))
  let W := configurationCollisionUpdate (γ c) i j ω
  have update : original.outgoingConfiguration c = W :=
    original.outgoingConfiguration_eq_collisionUpdate_of_uniquePair collision uniquePair
  have actualOutgoing : ∀ k, HasOutgoingVelocityAt γ k c (W k).2 := by
    intro k
    change Tendsto (fun t => (γ t k).2) (𝓝[>] c) (𝓝 (W k).2)
    have limit := continuous_snd.continuousAt.tendsto.comp
      ((original.tendsto_outgoingConfiguration c).apply_nhds k)
    simpa only [Function.comp_def, update] using limit
  have startState : (fun k => ((γ c k).1, (W k).2)) = W := by
    funext k
    apply Prod.ext
    · exact (position_configurationCollisionUpdate (γ c) i j k ω collision.distinct).symm
    · rfl
  have outgoing : ∀ t ∈ Ioc c b, γ t = configurationFreeTransport ((t : ℝ) - c) W := by
    intro t ht
    simpa only [startState] using
      original.configurationAffine_on_Ioc_of_collisionFree rightGap (fun k => (W k).2)
        actualOutgoing t ht
  refine ⟨hε, collision.distinct, sub_pos.mpr (ac.trans cb), rootData.2.2, ?_⟩
  intro k l distinct other u hu
  have strict := original_strict_other_pair_on_isolated_interval original hε leftGap rightGap
    leftFree rightFree uniquePair k l distinct other
  constructor
  · let t : ℝ≥0 := ⟨(a : ℝ) + u * ((c : ℝ) - a),
      add_nonneg a.property (mul_nonneg hu.1 (sub_pos.mpr ac).le)⟩
    have timeBounds : t ∈ Icc a c := by
      constructor
      · change (a : ℝ) ≤ (a : ℝ) + u * ((c : ℝ) - a)
        nlinarith [mul_nonneg hu.1 (sub_pos.mpr ac).le]
      · change (a : ℝ) + u * ((c : ℝ) - a) ≤ c
        nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (sub_pos.mpr ac).le]
    have elapsed : (t : ℝ) - a = u * ((c : ℝ) - a) := by
      change (a : ℝ) + u * ((c : ℝ) - a) - a = u * ((c : ℝ) - a)
      ring
    have state : oneCollisionIncomingFlight ε i j (γ a) u = γ t := by
      unfold oneCollisionIncomingFlight
      rw [rootData.1]
      simpa only [elapsed] using (incoming t timeBounds).symm
    rw [state]
    exact strict t ⟨timeBounds.1, timeBounds.2.trans rightGap.1.le⟩
  · have branchState : oneCollisionOutgoingFlight ε ((b : ℝ) - a) i j (γ a) u =
        configurationFreeTransport (u * ((b : ℝ) - c)) W := by
      unfold oneCollisionOutgoingFlight
      rw [rootData.1, rootData.2.1, ← stateAtContact]
      congr 1
      ring
    rw [branchState]
    by_cases zero : u = 0
    · subst u
      have hstrict := strict c ⟨leftGap.1.le, rightGap.1.le⟩
      simp only [zero_mul, configurationFreeTransport, freeTransport_zero]
      change ε < dist (W k).1 (W l).1
      rw [show (W k).1 = (γ c k).1 from
        position_configurationCollisionUpdate (γ c) i j k ω collision.distinct,
        show (W l).1 = (γ c l).1 from
        position_configurationCollisionUpdate (γ c) i j l ω collision.distinct]
      exact hstrict
    · have positive : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm zero)
      let t : ℝ≥0 := ⟨(c : ℝ) + u * ((b : ℝ) - c),
        add_nonneg c.property (mul_nonneg hu.1 (sub_pos.mpr cb).le)⟩
      have timeBounds : t ∈ Ioc c b := by
        constructor
        · change (c : ℝ) < (c : ℝ) + u * ((b : ℝ) - c)
          nlinarith [mul_pos positive (sub_pos.mpr cb)]
        · change (c : ℝ) + u * ((b : ℝ) - c) ≤ b
          nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (sub_pos.mpr cb).le]
      have elapsed : (t : ℝ) - c = u * ((b : ℝ) - c) := by
        change (c : ℝ) + u * ((b : ℝ) - c) - c = u * ((b : ℝ) - c)
        ring
      have state := outgoing t timeBounds
      rw [elapsed] at state
      rw [← state]
      exact strict t ⟨leftGap.1.le.trans timeBounds.1.le, timeBounds.2⟩

end Boltzmann.HardSphere
