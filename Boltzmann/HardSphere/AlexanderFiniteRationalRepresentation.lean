module

public import Boltzmann.HardSphere.AlexanderOneCollisionRealization
public import Boltzmann.HardSphere.AlexanderOneCollisionNullPullback
public import Boltzmann.HardSphere.AlexanderConcreteRegularSet
public import Boltzmann.HardSphere.AlexanderFiniteTrajectory

/-!
# Actual finite trajectories at rational checkpoints

Each successive physical collision is realized by the explicit smooth
one-collision branch between rational checkpoints. Particle pairs are put
in canonical order by reversing the contact normal when necessary. The
word domain checks every branch at the state actually reached. Observing
the trajectory exactly at a collision retains the incoming value: the
final free transport reaches that event without applying its reflection.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Boltzmann.Kinetic
open scoped NNReal InnerProductSpace

namespace BFK.PhysicalFiniteTrajectory

variable {N d : ℕ} {ε : ℝ}

private def pieceState (p : PhysicalFiniteTrajectory N d ε) (m : ℕ) (t : ℝ) :
    Boltzmann.Configuration d N :=
  fun i => (p.position m i + (t - p.knotTime m) • p.velocity m i, p.velocity m i)

private theorem pieceState_eq_raw (p : PhysicalFiniteTrajectory N d ε)
    (m : ℕ) (hm : m ≤ p.collisionCount) (t : ℝ≥0)
    (left : m = 0 ∨ p.knotTime m < (t : ℝ))
    (right : m = p.collisionCount ∨ (t : ℝ) ≤ p.knotTime (m + 1)) :
    p.pieceState m t = p.rawTrajectory t := by
  funext i
  exact (p.rawTrajectory_on_piece m hm t left right i).symm

private theorem knot_zero (p : PhysicalFiniteTrajectory N d ε) : p.knotTime 0 = 0 := by
  simp [knotTime]

private theorem knot_nonneg (p : PhysicalFiniteTrajectory N d ε)
    (m : ℕ) (hm : m ≤ p.collisionCount + 1) : 0 ≤ p.knotTime m := by
  by_cases hz : m = 0
  · simp [hz, knot_zero]
  · simpa only [p.knot_zero] using
      (p.knotTime_lt (a := 0) hm (Nat.pos_of_ne_zero hz)).le

private theorem strict_incoming (p : PhysicalFiniteTrajectory N d ε)
    (k : ℕ) (hk : k < p.collisionCount) :
    collisionCoefficient (p.velocity k (p.first k)) (p.velocity k (p.second k))
      (p.normal k) < 0 := by
  have hne : collisionCoefficient (p.velocity k (p.first k)) (p.velocity k (p.second k))
      (p.normal k) ≠ 0 := by
    intro hz
    apply p.collision_changes k hk
    rw [p.collision k hk, configurationCollision_eq_reflection _ _ _ (p.distinct k hk) _,
      inner_collisionCylinderNormal, hz]
    simp
  exact lt_of_le_of_ne (p.incoming k hk) hne

private theorem exists_canonical_collision (p : PhysicalFiniteTrajectory N d ε)
    (k : ℕ) (hk : k < p.collisionCount) :
    ∃ (pair : {ij : Fin N × Fin N // ij.1 < ij.2}) (omega : Boltzmann.Velocity d),
      ‖omega‖ = 1 ∧
      p.position (k + 1) pair.1.1 - p.position (k + 1) pair.1.2 = ε • omega ∧
      collisionCoefficient (p.velocity k pair.1.1) (p.velocity k pair.1.2) omega < 0 ∧
      p.velocity (k + 1) = configurationCollision pair.1.1 pair.1.2 omega (p.velocity k) := by
  by_cases hij : p.first k < p.second k
  · exact ⟨⟨(p.first k, p.second k), hij⟩, p.normal k,
      p.normal_unit k hk, p.contact k hk, p.strict_incoming k hk, p.collision k hk⟩
  · have hji : p.second k < p.first k := lt_of_le_of_ne (le_of_not_gt hij)
      (Ne.symm (p.distinct k hk))
    refine ⟨⟨(p.second k, p.first k), hji⟩, -p.normal k, ?_, ?_, ?_, ?_⟩
    · simpa only [norm_neg] using p.normal_unit k hk
    · change p.position (k + 1) (p.second k) - p.position (k + 1) (p.first k) =
        ε • (-p.normal k)
      rw [← neg_sub, p.contact k hk, smul_neg]
    · rw [collisionCoefficient_swap_neg]
      exact p.strict_incoming k hk
    · rw [configurationCollision_swap_neg _ _ _ (p.distinct k hk)]
      exact p.collision k hk

private theorem pieceState_freeTransport_to_vertex (p : PhysicalFiniteTrajectory N d ε)
    (k : ℕ) (hk : k < p.collisionCount) (a : ℝ) :
    configurationFreeTransport (p.knotTime (k + 1) - a) (p.pieceState k a) =
      (fun i => (p.position (k + 1) i, p.velocity k i)) := by
  funext i
  simp only [configurationFreeTransport, freeTransport, pieceState]
  apply Prod.ext
  · dsimp
    rw [p.flight k hk.le, PiLp.add_apply, PiLp.smul_apply]
    have ht : p.knotTime (k + 1) = p.knotTime k + p.flightDuration k := by
      simp [knotTime, Finset.sum_range_succ]
    rw [ht]
    module
  · rfl

private theorem vertex_collisionUpdate (p : PhysicalFiniteTrajectory N d ε)
    (k : ℕ) (pair : {ij : Fin N × Fin N // ij.1 < ij.2})
    (omega : Boltzmann.Velocity d)
    (hupdate : p.velocity (k + 1) = configurationCollision pair.1.1 pair.1.2 omega
      (p.velocity k)) :
    configurationCollisionUpdate (fun i => (p.position (k + 1) i, p.velocity k i))
      pair.1.1 pair.1.2 omega =
        (fun i => (p.position (k + 1) i, p.velocity (k + 1) i)) := by
  funext i
  rw [hupdate]
  by_cases hi : i = pair.1.1
  · subst i
    rw [configurationCollisionUpdate_apply_first _ _ _ _ (ne_of_lt pair.2)]
    simp [phaseCollisionMap, configurationCollision, Boltzmann.position, Boltzmann.velocity]
  · by_cases hj : i = pair.1.2
    · subst i
      rw [configurationCollisionUpdate_apply_second]
      simp [phaseCollisionMap, configurationCollision, Boltzmann.position, Boltzmann.velocity, hi]
    · rw [configurationCollisionUpdate_apply_other _ _ _ _ _ hi hj]
      simp [configurationCollision, hi, hj]

private theorem exists_branch_between_pieces (p : PhysicalFiniteTrajectory N d ε)
    (hepsilon : 0 < ε) (k : ℕ) (hk : k < p.collisionCount) (a b : ℝ)
    (ha : a < p.knotTime (k + 1)) (hb : p.knotTime (k + 1) < b) :
    ∃ pair : {ij : Fin N × Fin N // ij.1 < ij.2},
      p.pieceState k a ∈ oneCollisionDomain ε (b - a) pair.1.1 pair.1.2 ∧
      oneCollisionBranch ε (b - a) pair.1.1 pair.1.2 (p.pieceState k a) =
        p.pieceState (k + 1) b := by
  obtain ⟨pair, omega, hunit, hcontact, hincoming, hupdate⟩ := p.exists_canonical_collision k hk
  have hf := p.pieceState_freeTransport_to_vertex k hk a
  have hc : ContactAtNormal ε
      (freeTransport (p.knotTime (k + 1) - a) (p.pieceState k a pair.1.1)).1
      (freeTransport (p.knotTime (k + 1) - a) (p.pieceState k a pair.1.2)).1 omega := by
    have hfirst := congrArg (fun Z : Boltzmann.Configuration d N => (Z pair.1.1).1) hf
    have hsecond := congrArg (fun Z : Boltzmann.Configuration d N => (Z pair.1.2).1) hf
    dsimp only [configurationFreeTransport] at hfirst hsecond
    exact ⟨by rw [hfirst, hsecond]; exact hcontact, hunit⟩
  have hi : collisionCoefficient (p.pieceState k a pair.1.1).2
      (p.pieceState k a pair.1.2).2 omega < 0 := hincoming
  have hs := sub_pos.mpr ha
  have hst : p.knotTime (k + 1) - a < b - a := by linarith
  refine ⟨pair, (oneCollision_data_of_strictContact hepsilon _ _ _ _ hc hi hs hst).2.2, ?_⟩
  rw [oneCollisionBranch_eq_of_strictContact hepsilon _ _ _ (ne_of_lt pair.2) _ hc hi hs hst,
    hf, p.vertex_collisionUpdate k pair omega hupdate]
  funext i
  simp only [configurationFreeTransport, freeTransport, pieceState]
  apply Prod.ext
  · dsimp
    module
  · rfl

private theorem exists_word_to_pieceState (p : PhysicalFiniteTrajectory N d ε)
    (hepsilon : 0 < ε) (m : ℕ) (hm : m ≤ p.collisionCount) (q : ℚ)
    (hleft : (m = 0 ∧ q = 0) ∨ (0 < m ∧ p.knotTime m < (q : ℝ))) :
    ∃ word : AlexanderRationalWord (AlexanderCollisionChoice N),
      word.length = m ∧ (word.map Prod.snd).sum = q ∧
      (∀ a ∈ word, 0 < a.2) ∧
      p.rawTrajectory 0 ∈ alexanderRationalWordDomain (alexanderConcreteBranchDomain ε)
        (alexanderConcreteBranch ε) word ∧
      alexanderRationalWordMap (alexanderConcreteBranch ε) word (p.rawTrajectory 0) =
        p.pieceState m q := by
  induction m generalizing q with
  | zero =>
    have hq : q = 0 := (hleft.resolve_right (by rintro ⟨h, _⟩; omega)).2
    subst q
    refine ⟨[], rfl, rfl, by simp, Set.mem_univ _, ?_⟩
    funext i
    simpa only [alexanderRationalWordMap_nil, pieceState, knot_zero, Rat.cast_zero,
      sub_self, zero_smul, add_zero] using p.rawTrajectory_zero i
  | succ m ih =>
    have hq : p.knotTime (m + 1) < (q : ℝ) :=
      (hleft.resolve_left (by rintro ⟨h, _⟩; omega)).2
    have hex : ∃ r : ℚ, ((m = 0 ∧ r = 0) ∨ (0 < m ∧ p.knotTime m < (r : ℝ))) ∧
        (r : ℝ) < p.knotTime (m + 1) := by
      by_cases hmzero : m = 0
      · refine ⟨0, Or.inl ⟨hmzero, rfl⟩, ?_⟩
        simpa only [Rat.cast_zero, hmzero, knot_zero] using
          p.knotTime_lt (a := 0) (b := 1) (by omega) (by omega)
      · obtain ⟨r, hrlo, hrhi⟩ := exists_rat_btwn
          (p.knotTime_lt (a := m) (b := m + 1) (by omega) (by omega))
        exact ⟨r, Or.inr ⟨Nat.pos_of_ne_zero hmzero, hrlo⟩, hrhi⟩
    obtain ⟨r, hrleft, hrright⟩ := hex
    obtain ⟨word, hlength, hsum, hpositive, hdomain, hword⟩ := ih (by omega) r hrleft
    obtain ⟨pair, hbranchDomain, hbranch⟩ := p.exists_branch_between_pieces hepsilon m
      (by omega) r q hrright hq
    let a : AlexanderCollisionChoice N × ℚ := (some pair, q - r)
    refine ⟨word ++ [a], by simp [hlength], ?_, ?_, ?_, ?_⟩
    · simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, hsum, a]
      ring
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact hpositive b hb
      · have he : b = a := by simpa using hb
        subst b
        change 0 < q - r
        have : (r : ℝ) < (q : ℝ) := hrright.trans hq
        exact sub_pos.mpr (by exact_mod_cast this)
    · rw [alexanderRationalWordDomain_append]
      refine ⟨hdomain, ?_⟩
      change alexanderRationalWordMap (alexanderConcreteBranch ε) word (p.rawTrajectory 0) ∈
        alexanderRationalWordDomain (alexanderConcreteBranchDomain ε) (alexanderConcreteBranch ε) [a]
      rw [hword]
      change p.pieceState m r ∈ oneCollisionDomain ε ((q - r : ℚ) : ℝ)
        pair.1.1 pair.1.2 ∩ _
      exact ⟨by simpa only [Rat.cast_sub] using hbranchDomain, Set.mem_univ _⟩
    · rw [alexanderRationalWordMap_append, hword]
      simpa only [a, alexanderRationalWordMap_cons, alexanderRationalWordMap_nil,
        alexanderConcreteBranch, Rat.cast_sub] using hbranch

/-- Every observation time belongs to an actual incoming-closed physical
piece, selected by the largest event index strictly before that time. -/
theorem exists_rawTrajectory_piece (p : PhysicalFiniteTrajectory N d ε) (t : ℝ≥0) :
    ∃ m : ℕ, m ≤ p.collisionCount ∧ (m = 0 ∨ p.knotTime m < (t : ℝ)) ∧
      (m = p.collisionCount ∨ (t : ℝ) ≤ p.knotTime (m + 1)) := by
  classical
  let S := (Finset.range (p.collisionCount + 1)).filter
    (fun m => m = 0 ∨ p.knotTime m < (t : ℝ))
  have hzero : 0 ∈ S := by simp [S]
  let m := S.max' ⟨0, hzero⟩
  have hm : m ∈ S := Finset.max'_mem S ⟨0, hzero⟩
  obtain ⟨hcount, hleft⟩ := Finset.mem_filter.mp hm
  have hmc : m ≤ p.collisionCount := by have := Finset.mem_range.mp hcount; omega
  refine ⟨m, hmc, hleft, ?_⟩
  by_cases he : m = p.collisionCount
  · exact Or.inl he
  · apply Or.inr
    by_contra hnot
    have hs : m + 1 ∈ S := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_range.mpr (by omega), Or.inr (lt_of_not_ge hnot)⟩
    have hle : m + 1 ≤ m := Finset.le_max' S _ hs
    omega

/-- The exact phase at any fixed observation time is a genuine rational
word of local collision branches followed by a final free flight. The
word domain is checked on the actual initial phase. At an observation-time
collision the final free flight reaches its incoming value without adding
that reflection to the word. -/
theorem exists_finiteRationalRepresentation (p : PhysicalFiniteTrajectory N d ε)
    (hepsilon : 0 < ε) (t : ℝ≥0) :
    ∃ (q : ℚ) (word : AlexanderRationalWord (AlexanderCollisionChoice N)),
      0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (t : ℝ) ∧ word.length ≤ p.collisionCount ∧
      (word.map Prod.snd).sum = q ∧ (∀ a ∈ word, 0 < a.2) ∧
      p.rawTrajectory 0 ∈ alexanderRationalWordDomain (alexanderConcreteBranchDomain ε)
        (alexanderConcreteBranch ε) word ∧
      p.rawTrajectory t = configurationFreeTransport ((t : ℝ) - (q : ℝ))
        (alexanderRationalWordMap (alexanderConcreteBranch ε) word (p.rawTrajectory 0)) := by
  obtain ⟨m, hm, hleft, hright⟩ := p.exists_rawTrajectory_piece t
  have hex : ∃ q : ℚ, 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (t : ℝ) ∧
      ((m = 0 ∧ q = 0) ∨ (0 < m ∧ p.knotTime m < (q : ℝ))) := by
    rcases hleft with hz | hmt
    · exact ⟨0, by norm_num, by simp, Or.inl ⟨hz, rfl⟩⟩
    · by_cases hz : m = 0
      · exact ⟨0, by norm_num, by simp, Or.inl ⟨hz, rfl⟩⟩
      · obtain ⟨q, hmq, hqt⟩ := exists_rat_btwn hmt
        exact ⟨q, (p.knot_nonneg m (by omega)).trans hmq.le, hqt.le,
          Or.inr ⟨Nat.pos_of_ne_zero hz, hmq⟩⟩
  obtain ⟨q, hq, hqt, hqleft⟩ := hex
  obtain ⟨word, hlength, hsum, hpositive, hdomain, hword⟩ :=
    p.exists_word_to_pieceState hepsilon m hm q hqleft
  refine ⟨q, word, hq, hqt, by omega, hsum, hpositive, hdomain, ?_⟩
  rw [hword, ← p.pieceState_eq_raw m hm t hleft hright]
  funext i
  apply Prod.ext
  · change p.position m i + ((t : ℝ) - p.knotTime m) • p.velocity m i =
      (p.position m i + ((q : ℝ) - p.knotTime m) • p.velocity m i) +
        ((t : ℝ) - (q : ℝ)) • p.velocity m i
    module
  · rfl

end BFK.PhysicalFiniteTrajectory

end Boltzmann.HardSphere
