module

public import Boltzmann.HardSphere.AlexanderEnabledExtension
public import Boltzmann.HardSphere.AlexanderContactRegularity
public import Boltzmann.HardSphere.AlexanderPhysicalBranch
public import Boltzmann.HardSphere.AlexanderConcreteRegularSet
public import Boltzmann.HardSphere.AlexanderPostcollisionGap
public import Boltzmann.HardSphere.BFKPhysicalTrajectoryTermination

/-!
# The concrete regular rational-checkpoint invariant

The invariant retains an actual physical trajectory, an exact rational
sample on its outgoing tail, the explicit conull dynamical restart set,
and the governing collision iff already proved on the closed prefix.
Every field is constructed from the physical append, contact-free gap and
actual one-collision branch formulas.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere.BFK.PhysicalFiniteTrajectory

open Set
open Boltzmann.Kinetic
open scoped NNReal BigOperators

variable {N d : ℕ} {ε : ℝ}

/-- The actual rational outgoing checkpoint used by the finite physical
construction. The sample time is the exact cumulative sampling knot. -/
def HasRegularCheckpoint (p : PhysicalFiniteTrajectory N d ε)
    (Pro : ModifiedGoverningProperty d N ε) : Prop :=
  ∃ a : ℚ, 0 < (a : ℝ) ∧ p.knotTime (p.collisionCount + 1) = (a : ℝ) ∧
    p.rawTrajectory (Real.toNNReal (a : ℝ)) ∉ alexanderDynamicalExceptionalSet d N ε ∧
    p.GoverningCorrectThrough Pro (Real.toNNReal (a : ℝ)) ∧
    p.NongrazingThrough (Real.toNNReal (a : ℝ)) ∧
    p.UniqueContactPairThrough (Real.toNNReal (a : ℝ))

/-- Positivity of the actual last flight places its exact sampling knot
strictly after the final collision vertex. -/
theorem samplingKnot_after_last (p : PhysicalFiniteTrajectory N d ε) :
    p.knotTime p.collisionCount < p.knotTime (p.collisionCount + 1) := by
  exact p.knotTime_lt le_rfl (Nat.lt_succ_self _)

/-- A proved regular checkpoint excludes every grazing contact on the
entire reconstructed path: the prefix is tracked explicitly and the whole
remaining affine tail is controlled by its real-time grazing bad set. -/
theorem HasRegularCheckpoint.noGrazingContact
    {p : PhysicalFiniteTrajectory N d ε} {Pro : ModifiedGoverningProperty d N ε}
    (hε : 0 < ε) (checkpoint : p.HasRegularCheckpoint Pro) (t : ℝ≥0) :
    HasNoGrazingContact ε (p.rawTrajectory t) := by
  obtain ⟨a, ha, hsample, regular, _, nongrazing, _⟩ := checkpoint
  let A : ℝ≥0 := Real.toNNReal (a : ℝ)
  have hA : (A : ℝ) = (a : ℝ) := Real.coe_toNNReal _ ha.le
  have hlast : p.knotTime p.collisionCount < (A : ℝ) := by
    rw [hA, ← hsample]
    exact p.samplingKnot_after_last
  intro i j contact
  obtain ⟨ω, hω⟩ := (exists_contactAtNormal_iff_dist_eq hε _ _).mpr contact.2
  have hnonzero : collisionCoefficient (p.rawTrajectory t i).2 (p.rawTrajectory t j).2 ω ≠ 0 := by
    by_cases ht : t ≤ A
    · exact nongrazing t ht i j contact.1 ω hω
    · exact p.tailContact_coefficient_ne_zero hε hlast (le_of_not_ge ht)
        (fun h => notMem_linearExceptionalSet_of_dynamical regular (Or.inr h)) contact.1 hω
  exact fun hz => hnonzero
    ((contactNormalVelocityScalar_eq_zero_iff_collisionCoefficient_eq_zero hε _ _ _ _ hω).mp hz)

/-- The constructed checkpoint excludes two genuinely distinct geometric
contact pairs at every time, including disabled and outgoing contacts.
The prefix is proved during construction and the infinite tail is covered
by the actual real-time multiple-contact exceptional set. -/
theorem HasRegularCheckpoint.uniqueContactPair
    {p : PhysicalFiniteTrajectory N d ε} {Pro : ModifiedGoverningProperty d N ε}
    (hε : 0 < ε) (checkpoint : p.HasRegularCheckpoint Pro) (t : ℝ≥0) :
    HasUniqueContactPair ε (p.rawTrajectory t) := by
  obtain ⟨a, ha, hsample, regular, _, _, uniquePair⟩ := checkpoint
  let A : ℝ≥0 := Real.toNNReal (a : ℝ)
  have hA : (A : ℝ) = (a : ℝ) := Real.coe_toNNReal _ ha.le
  have hlast : p.knotTime p.collisionCount < (A : ℝ) := by
    rw [hA, ← hsample]
    exact p.samplingKnot_after_last
  by_cases ht : t ≤ A
  · exact uniquePair t ht
  · exact p.uniqueContactPair_on_tail hε hlast (le_of_not_ge ht)
      (fun h => notMem_linearExceptionalSet_of_dynamical regular (Or.inl (Or.inr h)))

/-- Extending a proved governing prefix through a contact-free interval
preserves its exact collision iff for every governing property. -/
theorem GoverningCorrectThrough.extend_contactFree
    {p : PhysicalFiniteTrajectory N d ε} {Pro : ModifiedGoverningProperty d N ε}
    {a b : ℝ≥0} (hε : 0 < ε) (correct : p.GoverningCorrectThrough Pro a)
    (noContact : ∀ t : ℝ≥0, a < t → t ≤ b → ∀ i j : Fin N,
      dist (p.rawTrajectory t i).1 (p.rawTrajectory t j).1 ≠ ε) :
    p.GoverningCorrectThrough Pro b := by
  intro t ht pair
  by_cases hta : t ≤ a
  · exact correct t hta pair
  · have hn : ¬ ParticlePairPrecollisionalAt ε p.rawTrajectory t pair := by
      rintro ⟨i, j, ω, _, _, pre⟩
      exact noContact t (lt_of_not_ge hta) ht i j (contactAtNormal_dist hε.le pre.1)
    exact iff_of_false (fun h => hn h.precollisional) (fun h => hn h.1)

/-- A genuine contact-free interval extends the all-contact nongrazing
property of the reference path, including its closed right endpoint. -/
theorem NongrazingThrough.extend_contactFree
    {p : PhysicalFiniteTrajectory N d ε} {a b : ℝ≥0} (hε : 0 < ε)
    (nongrazing : p.NongrazingThrough a)
    (noContact : ∀ t : ℝ≥0, a < t → t ≤ b → ∀ i j : Fin N,
      dist (p.rawTrajectory t i).1 (p.rawTrajectory t j).1 ≠ ε) :
    p.NongrazingThrough b := by
  intro t ht i j hij ω contact
  by_cases hta : t ≤ a
  · exact nongrazing t hta i j hij ω contact
  · exact False.elim (noContact t (lt_of_not_ge hta) ht i j
      (contactAtNormal_dist hε.le contact))

/-- If the actual enabled carrier is empty after a correct checkpoint,
the same physical trajectory satisfies the governing collision iff for
all nonnegative times, including its complete infinite tail. -/
theorem GoverningCorrectThrough.global_of_noEnabled_after
    {p : PhysicalFiniteTrajectory N d ε} {Pro : ModifiedGoverningProperty d N ε}
    {a : ℝ≥0} (correct : p.GoverningCorrectThrough Pro a)
    (ha : p.knotTime p.collisionCount < (a : ℝ))
    (empty : p.enabledTailContactTimes Pro a = ∅) :
    ∀ t : ℝ≥0, ∀ pair : DistinctParticlePair N,
      ParticlePairCollisionAt ε p.rawTrajectory t pair ↔
        ModifiedCollisionEnabledAt Pro p.rawTrajectory p.rawTrajectory_admissible t pair := by
  intro t pair
  by_cases ht : t ≤ a
  · exact correct t ht pair
  · have hn : ¬ ModifiedCollisionEnabledAt Pro p.rawTrajectory p.rawTrajectory_admissible t pair := by
      intro enabled
      have hmem : t ∈ p.enabledTailContactTimes Pro a := ⟨lt_of_not_ge ht, pair, enabled⟩
      rw [empty] at hmem
      exact hmem
    have hc : ¬ ParticlePairCollisionAt ε p.rawTrajectory t pair := by
      rintro ⟨i, j, ω, _, h⟩
      exact p.rawTrajectory_no_collision_on_tail t
        (ha.trans (by exact_mod_cast lt_of_not_ge ht)) ⟨i, j, ω, h⟩
    exact iff_of_false hc hn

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

/-- The outgoing zero-offset phase state of the actual append is exactly
the configuration collision update of its incoming raw event state. -/
theorem appendCollision_finalFlightState_zero :
    (q).finalFlightState 0 = configurationCollisionUpdate (p.rawTrajectory τ) i j ω := by
  have hτ : p.knotTime p.collisionCount < (τ : ℝ) := by
    rw [p.appendCollision_newEventTime L hL i j hij ω hω hc hin tail htail]
    linarith
  have hincoming (k : Fin N) : p.rawTrajectory τ k =
      ((p.position p.collisionCount + L • p.velocity p.collisionCount) k,
        p.velocity p.collisionCount k) := by
    rw [p.rawTrajectory_straightTail τ hτ k,
      p.appendCollision_newEventTime L hL i j hij ω hω hc hin tail htail]
    simp only [add_sub_cancel_left, PiLp.add_apply, PiLp.smul_apply]
  funext k
  by_cases hki : k = i
  · subst k
    rw [configurationCollisionUpdate_apply_first _ _ _ _ hij, hincoming i, hincoming j]
    simp [finalFlightState, appendCollision, configurationCollision, phaseCollisionMap,
      Boltzmann.position, Boltzmann.velocity]
  · by_cases hkj : k = j
    · subst k
      rw [configurationCollisionUpdate_apply_second, hincoming i, hincoming j]
      simp [finalFlightState, appendCollision, configurationCollision, hki,
        phaseCollisionMap, Boltzmann.position, Boltzmann.velocity]
    · rw [configurationCollisionUpdate_apply_other _ _ _ _ _ hki hkj, hincoming k]
      simp [finalFlightState, appendCollision, configurationCollision, hki, hkj]

/-- Every outgoing point of the actual appended path is free transport
of its exact collision-updated event state. This realizes the full gap,
not just one chosen terminal sample. -/
theorem appendCollision_rawTrajectory_after_event (t : ℝ≥0) (ht : τ < t) :
    (q).rawTrajectory t = configurationFreeTransport ((t : ℝ) - (τ : ℝ))
      (configurationCollisionUpdate (p.rawTrajectory τ) i j ω) := by
  rw [← p.appendCollision_finalFlightState_zero L hL i j hij ω hω hc hin tail htail]
  have htime : (q).knotTime (q).collisionCount = (τ : ℝ) := rfl
  rw [(q).rawTrajectory_eq_finalFlightState t (by rw [htime]; exact_mod_cast ht), htime]
  funext k
  simp [finalFlightState, configurationFreeTransport, freeTransport]

end Append

/-- The concrete regular-checkpoint construction makes progress: either
the existing physical path already obeys the governing rule globally, or
a genuine additional collision admits another proved regular rational
checkpoint. The restart regularity is derived from actual branch
nonsingularity; no next-event, branch-realization or invariant oracle occurs. -/
theorem HasRegularCheckpoint.globalGate_or_extension
    {p : PhysicalFiniteTrajectory N d ε} {Pro : ModifiedGoverningProperty d N ε}
    (hε : 0 < ε) (checkpoint : p.HasRegularCheckpoint Pro) :
    (∀ t : ℝ≥0, ∀ pair : DistinctParticlePair N,
      ParticlePairCollisionAt ε p.rawTrajectory t pair ↔
        ModifiedCollisionEnabledAt Pro p.rawTrajectory p.rawTrajectory_admissible t pair) ∨
      ∃ r : PhysicalFiniteTrajectory N d ε,
        IsCollisionExtension p r ∧ r.HasRegularCheckpoint Pro := by
  obtain ⟨a, ha, hsample, regular, correct, nongrazing, uniqueThrough⟩ := checkpoint
  let A : ℝ≥0 := Real.toNNReal (a : ℝ)
  have hA : (A : ℝ) = (a : ℝ) := Real.coe_toNNReal _ ha.le
  have hlast : p.knotTime p.collisionCount < (A : ℝ) := by
    rw [hA, ← hsample]
    exact p.samplingKnot_after_last
  have linearGood := notMem_linearExceptionalSet_of_dynamical regular
  rcases p.no_enabledContact_or_exists_orderedFirstEnabledEvent hε Pro A hlast linearGood with
    empty | selected
  · exact Or.inl (correct.global_of_noEnabled_after hlast empty)
  · obtain ⟨t, i, j, hij, ω, least, hat, pre, _, incoming⟩ := selected
    have htin : p.knotTime p.collisionCount < (t : ℝ) :=
      hlast.trans (by exact_mod_cast hat)
    let L : ℝ := (t : ℝ) - p.knotTime p.collisionCount
    have hL : 0 < L := sub_pos.mpr htin
    have hcontact : (p.position p.collisionCount + L • p.velocity p.collisionCount) i -
        (p.position p.collisionCount + L • p.velocity p.collisionCount) j = ε • ω := by
      have h := pre.1.1
      rw [p.rawTrajectory_straightTail t htin i, p.rawTrajectory_straightTail t htin j] at h
      simpa only [L, Boltzmann.position, PiLp.add_apply, PiLp.smul_apply] using h
    have hincoming : collisionCoefficient (p.rawTrajectory t i).2 (p.rawTrajectory t j).2 ω < 0 := by
      rw [p.rawTrajectory_straightTail t htin i, p.rawTrajectory_straightTail t htin j]
      exact incoming
    have uniquePair : ∀ k l : Fin N, k ≠ l → dist (p.rawTrajectory t k).1
        (p.rawTrajectory t l).1 = ε → (k = i ∧ l = j) ∨ (k = j ∧ l = i) := by
      intro k l hkl hc
      obtain ⟨ν, hν⟩ := (exists_contactAtNormal_iff_dist_eq hε _ _).mpr hc
      exact p.tailContact_pair_eq_or_swap hε hlast hat.le
        (fun h => linearGood (Or.inl (Or.inr h))) hkl (ne_of_lt hij) hν pre.1
    let Zplus : Boltzmann.Configuration d N := configurationCollisionUpdate (p.rawTrajectory t) i j ω
    obtain ⟨b, htb, gap⟩ := exists_rational_postCollision_checkpoint ε (t : ℝ) Zplus
      (exists_postCollision_contactFree_right_gap hε (p.rawTrajectory t) i j (ne_of_lt hij)
        ω pre.1.2 hincoming uniquePair)
    let δ : ℝ := (b : ℝ) - (t : ℝ)
    have hδ : 0 < δ := sub_pos.mpr htb
    let r := p.appendCollision L hL i j (ne_of_lt hij) ω pre.1.2 hcontact incoming δ hδ
    have hτ : r.eventTime (Fin.last p.collisionCount) = t := by
      apply NNReal.coe_injective
      calc
        (r.eventTime (Fin.last p.collisionCount) : ℝ) = p.knotTime p.collisionCount + L :=
          p.appendCollision_newEventTime L hL i j (ne_of_lt hij) ω pre.1.2 hcontact incoming δ hδ
        _ = (t : ℝ) := by dsimp [L]; ring
    have hvertex : r.knotTime r.collisionCount = (t : ℝ) :=
      congrArg (fun u : ℝ≥0 => (u : ℝ)) hτ
    have hb : 0 < (b : ℝ) := (t.coe_nonneg).trans_lt htb
    let B : ℝ≥0 := Real.toNNReal (b : ℝ)
    have hB : (B : ℝ) = (b : ℝ) := Real.coe_toNNReal _ hb.le
    have hnewSample : r.knotTime (r.collisionCount + 1) = (b : ℝ) := by
      rw [knotTime, Finset.sum_range_succ]
      change r.knotTime r.collisionCount + r.flightDuration r.collisionCount = _
      rw [hvertex]
      have hduration : r.flightDuration r.collisionCount = δ := by simp [r, appendCollision]
      rw [hduration]
      dsimp [δ]
      ring
    have hnewLast : r.knotTime r.collisionCount < (B : ℝ) := by rw [hvertex, hB]; exact htb
    have hleast : IsLeast (p.enabledTailContactTimes Pro A)
        (r.eventTime (Fin.last p.collisionCount)) := by simpa only [hτ] using least
    have correctEvent : r.GoverningCorrectThrough Pro t := by
      have h := p.appendCollision_governingCorrectThrough L hL i j (ne_of_lt hij) ω pre.1.2
        hcontact incoming δ hδ hε Pro A hlast correct linearGood hleast
      change r.GoverningCorrectThrough Pro (r.eventTime (Fin.last p.collisionCount)) at h
      rwa [hτ] at h
    have nongrazingEvent : r.NongrazingThrough t := by
      have h := p.appendCollision_nongrazingThrough L hL i j (ne_of_lt hij) ω pre.1.2
        hcontact incoming δ hδ hε A hlast nongrazing linearGood
      change r.NongrazingThrough (r.eventTime (Fin.last p.collisionCount)) at h
      rwa [hτ] at h
    have uniqueEvent : r.UniqueContactPairThrough t := by
      have h := p.appendCollision_uniqueContactPairThrough L hL i j (ne_of_lt hij) ω pre.1.2
        hcontact incoming δ hδ hε A hlast uniqueThrough linearGood
      change r.UniqueContactPairThrough (r.eventTime (Fin.last p.collisionCount)) at h
      rwa [hτ] at h
    have noContact : ∀ s : ℝ≥0, t < s → s ≤ B → ∀ k l : Fin N,
        dist (r.rawTrajectory s k).1 (r.rawTrajectory s l).1 ≠ ε := by
      intro s hts hsB k l
      have hts' : r.eventTime (Fin.last p.collisionCount) < s := by rwa [hτ]
      have hr := p.appendCollision_rawTrajectory_after_event L hL i j (ne_of_lt hij) ω pre.1.2
        hcontact incoming δ hδ s hts'
      change r.rawTrajectory s = configurationFreeTransport
        ((s : ℝ) - (r.eventTime (Fin.last p.collisionCount) : ℝ))
        (configurationCollisionUpdate (p.rawTrajectory (r.eventTime (Fin.last p.collisionCount)))
          i j ω) at hr
      rw [hτ] at hr
      rw [hr]
      exact gap ((s : ℝ) - (t : ℝ)) (sub_pos.mpr (by exact_mod_cast hts))
        (by
          have hs : (s : ℝ) ≤ (B : ℝ) := by exact_mod_cast hsB
          rw [hB] at hs
          exact sub_le_sub_right hs _)
        k l
    have newCorrect := GoverningCorrectThrough.extend_contactFree hε correctEvent noContact
    have newNongrazing := NongrazingThrough.extend_contactFree hε nongrazingEvent noContact
    have newUnique := UniqueContactPairThrough.extend_contactFree uniqueEvent noContact
    have haL : (a : ℝ) - p.knotTime p.collisionCount < L := by
      dsimp [L]
      exact sub_lt_sub_right (by rw [← hA]; exact_mod_cast hat) _
    have branch := appendCollision_realizes_oneCollisionBranch hε p L hL i j (ne_of_lt hij)
      ω pre.1.2 hcontact incoming δ hδ ((a : ℝ) - p.knotTime p.collisionCount) haL
    have duration : L - ((a : ℝ) - p.knotTime p.collisionCount) + δ = ((b - a : ℚ) : ℝ) := by
      dsimp [L, δ]
      push_cast
      ring
    have initialState : p.finalFlightState ((a : ℝ) - p.knotTime p.collisionCount) =
        p.rawTrajectory A := by
      rw [p.rawTrajectory_eq_finalFlightState A hlast, hA]
    have finalState : r.finalFlightState δ = r.rawTrajectory B := by
      rw [r.rawTrajectory_eq_finalFlightState B hnewLast, hvertex, hB]
    rw [duration, initialState] at branch
    change p.rawTrajectory A ∈ oneCollisionDomain ε ((b - a : ℚ) : ℝ) i j ∧
      oneCollisionBranch ε ((b - a : ℚ) : ℝ) i j (p.rawTrajectory A) = r.finalFlightState δ at branch
    rw [finalState] at branch
    have newRegular : r.rawTrajectory B ∉ alexanderDynamicalExceptionalSet d N ε := by
      have h := alexanderConcreteBranch_notMem_dynamicalExceptionalSet regular
        (some ⟨(i, j), hij⟩) (b - a) branch.1
      change oneCollisionBranch ε ((b - a : ℚ) : ℝ) i j (p.rawTrajectory A) ∉
        alexanderDynamicalExceptionalSet d N ε at h
      rwa [branch.2] at h
    exact Or.inr ⟨r, ⟨L, hL, i, j, ne_of_lt hij, ω, pre.1.2,
      hcontact, incoming, δ, hδ, rfl⟩,
      b, hb, hnewSample, newRegular, newCorrect, newNongrazing, newUnique⟩

end Boltzmann.HardSphere.BFK.PhysicalFiniteTrajectory
