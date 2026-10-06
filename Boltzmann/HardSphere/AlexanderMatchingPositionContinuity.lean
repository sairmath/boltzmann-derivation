module

public import Boltzmann.HardSphere.AlexanderMatchingCandidate

/-!
# Joint position continuity for the actual matching candidate

The selected position coordinates are written using their genuine
collision root, normal, and impulse multiplied by `max 0 (t - τ)`.
These are exact identities for the displayed incoming-at-contact path,
not a smoothing or substitution of its clock. They give joint position
continuity in the initial phase and real time on the nondegenerate root
domains, including coincident roots of disjoint selected edges.

No full phase continuity is asserted: the actual selected velocities
jump at collision. The every-edge root domain is only a pairwise root
condition, not an all-particle nonoverlap or physical chronology domain.
In particular the empty matching still needs independent geometric
separation before its free path could be declared original.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open Boltzmann.Kinetic
open scoped Topology

/-- Exact first-label position formula on the unchanged real clock.
The reflected displacement begins only after the computed root; its
coefficient vanishes at equality, preserving the incoming contact value. -/
theorem oneCollisionRealCandidate_position_first
    {d N : ℕ} (ε : ℝ) (i j : Fin N) (hij : i ≠ j)
    (Z : Boltzmann.Configuration d N) (t : ℝ) :
    (oneCollisionRealCandidate ε i j Z t i).1 =
      (Z i).1 + t • (Z i).2 -
        max (0 : ℝ) (t - oneCollisionTime ε i j Z) •
          (collisionCoefficient (Z i).2 (Z j).2 (oneCollisionNormal ε i j Z) •
            oneCollisionNormal ε i j Z) := by
  let τ := oneCollisionTime ε i j Z
  let ω := oneCollisionNormal ε i j Z
  let impulse := collisionCoefficient (Z i).2 (Z j).2 ω • ω
  change (oneCollisionRealCandidate ε i j Z t i).1 =
    (Z i).1 + t • (Z i).2 - max (0 : ℝ) (t - τ) • impulse
  by_cases before : t ≤ τ
  · rw [oneCollisionRealCandidate_eq_incoming ε i j Z before]
    change (Z i).1 + t • (Z i).2 =
      (Z i).1 + t • (Z i).2 - max (0 : ℝ) (t - τ) • impulse
    rw [max_eq_left (sub_nonpos.mpr before), zero_smul, sub_zero]
  · have after : τ < t := lt_of_not_ge before
    have postFirst : oneCollisionRealCandidatePostState ε i j Z i =
        (phaseCollisionMap (freeTransport τ (Z i)) (freeTransport τ (Z j)) ω).1 :=
      configurationCollisionUpdate_apply_first _ i j ω hij
    rw [oneCollisionRealCandidate_eq_outgoing ε i j Z after]
    change (freeTransport (t - τ) (oneCollisionRealCandidatePostState ε i j Z i)).1 = _
    rw [postFirst]
    change (Z i).1 + τ • (Z i).2 + (t - τ) • ((Z i).2 - impulse) =
      (Z i).1 + t • (Z i).2 - max (0 : ℝ) (t - τ) • impulse
    rw [max_eq_right (sub_pos.mpr after).le]
    simp only [smul_sub, sub_smul]
    abel

/-- Exact second-label position formula. The opposite impulse has the
same actual onset time, and no positivity or time-order premise is used
for this algebraic identity. -/
theorem oneCollisionRealCandidate_position_second
    {d N : ℕ} (ε : ℝ) (i j : Fin N)
    (Z : Boltzmann.Configuration d N) (t : ℝ) :
    (oneCollisionRealCandidate ε i j Z t j).1 =
      (Z j).1 + t • (Z j).2 +
        max (0 : ℝ) (t - oneCollisionTime ε i j Z) •
          (collisionCoefficient (Z i).2 (Z j).2 (oneCollisionNormal ε i j Z) •
            oneCollisionNormal ε i j Z) := by
  let τ := oneCollisionTime ε i j Z
  let ω := oneCollisionNormal ε i j Z
  let impulse := collisionCoefficient (Z i).2 (Z j).2 ω • ω
  change (oneCollisionRealCandidate ε i j Z t j).1 =
    (Z j).1 + t • (Z j).2 + max (0 : ℝ) (t - τ) • impulse
  by_cases before : t ≤ τ
  · rw [oneCollisionRealCandidate_eq_incoming ε i j Z before]
    change (Z j).1 + t • (Z j).2 =
      (Z j).1 + t • (Z j).2 + max (0 : ℝ) (t - τ) • impulse
    rw [max_eq_left (sub_nonpos.mpr before), zero_smul, add_zero]
  · have after : τ < t := lt_of_not_ge before
    have postSecond : oneCollisionRealCandidatePostState ε i j Z j =
        (phaseCollisionMap (freeTransport τ (Z i)) (freeTransport τ (Z j)) ω).2 :=
      configurationCollisionUpdate_apply_second _ i j ω
    rw [oneCollisionRealCandidate_eq_outgoing ε i j Z after]
    change (freeTransport (t - τ) (oneCollisionRealCandidatePostState ε i j Z j)).1 = _
    rw [postSecond]
    change (Z j).1 + τ • (Z j).2 + (t - τ) • ((Z j).2 + impulse) =
      (Z j).1 + t • (Z j).2 + max (0 : ℝ) (t - τ) • impulse
    rw [max_eq_right (sub_pos.mpr after).le]
    simp only [smul_add, sub_smul]
    abel

private theorem continuousAt_pairRoot_and_impulse
    {d N : ℕ} {ε T : ℝ} {i j : Fin N}
    (p : Boltzmann.Configuration d N × ℝ)
    (pairDomain : p.1 ∈ oneCollisionDomain ε T i j) :
    ContinuousAt (fun q : Boltzmann.Configuration d N × ℝ =>
      oneCollisionTime ε i j q.1) p ∧
    ContinuousAt (fun q : Boltzmann.Configuration d N × ℝ =>
      collisionCoefficient (q.1 i).2 (q.1 j).2 (oneCollisionNormal ε i j q.1) •
        oneCollisionNormal ε i j q.1) p := by
  have root : ContinuousAt (fun q : Boltzmann.Configuration d N × ℝ =>
      oneCollisionTime ε i j q.1) p :=
    ((contDiffAt_oneCollisionTime ε i j p.1 (ne_of_gt pairDomain.1)
      (ne_of_gt pairDomain.2.1)).continuousAt).comp
        (x := p) (f := fun q : Boltzmann.Configuration d N × ℝ => q.1) continuousAt_fst
  have normal : ContinuousAt (fun q : Boltzmann.Configuration d N × ℝ =>
      oneCollisionNormal ε i j q.1) p :=
    ((contDiffAt_oneCollisionNormal ε i j p.1 (ne_of_gt pairDomain.1)
      (ne_of_gt pairDomain.2.1)).continuousAt).comp
        (x := p) (f := fun q : Boltzmann.Configuration d N × ℝ => q.1) continuousAt_fst
  have relative : ContinuousAt (fun q : Boltzmann.Configuration d N × ℝ =>
      (q.1 i).2 - (q.1 j).2) p := by fun_prop
  have coefficient : ContinuousAt (fun q : Boltzmann.Configuration d N × ℝ =>
      collisionCoefficient (q.1 i).2 (q.1 j).2 (oneCollisionNormal ε i j q.1)) p :=
    relative.inner normal
  exact ⟨root, coefficient.smul normal⟩

/-- Every coordinate position of the literal pair candidate is jointly
continuous in its initial configuration and real time on the true pair
root domain. This includes the moving contact hypersurface `t = τ(Z)`;
the full phase and the jumping velocities are not claimed continuous. -/
theorem continuousOn_oneCollisionRealCandidate_position
    {d N : ℕ} (ε T : ℝ) (i j : Fin N) (hij : i ≠ j) (k : Fin N) :
    ContinuousOn (fun p : Boltzmann.Configuration d N × ℝ =>
      (oneCollisionRealCandidate ε i j p.1 p.2 k).1)
      (oneCollisionDomain ε T i j ×ˢ (Set.univ : Set ℝ)) := by
  intro p hp
  obtain ⟨root, impulse⟩ := continuousAt_pairRoot_and_impulse p hp.1
  have onset : ContinuousAt (fun q : Boltzmann.Configuration d N × ℝ =>
      max (0 : ℝ) (q.2 - oneCollisionTime ε i j q.1)) p :=
    continuousAt_const.max (continuousAt_snd.sub root)
  by_cases first : k = i
  · subst k
    have position : ContinuousAt (fun q : Boltzmann.Configuration d N × ℝ =>
        (q.1 i).1) p := by fun_prop
    have velocity : ContinuousAt (fun q : Boltzmann.Configuration d N × ℝ =>
        (q.1 i).2) p := by fun_prop
    have explicit := (position.add (continuousAt_snd.smul velocity)).sub (onset.smul impulse)
    have formula : (fun q : Boltzmann.Configuration d N × ℝ =>
        (oneCollisionRealCandidate ε i j q.1 q.2 i).1) =
        (fun q => (q.1 i).1 + q.2 • (q.1 i).2 -
          max (0 : ℝ) (q.2 - oneCollisionTime ε i j q.1) •
            (collisionCoefficient (q.1 i).2 (q.1 j).2 (oneCollisionNormal ε i j q.1) •
              oneCollisionNormal ε i j q.1)) := by
      funext q
      exact oneCollisionRealCandidate_position_first ε i j hij q.1 q.2
    rw [formula]
    exact explicit.continuousWithinAt
  · by_cases second : k = j
    · subst k
      have position : ContinuousAt (fun q : Boltzmann.Configuration d N × ℝ =>
          (q.1 j).1) p := by fun_prop
      have velocity : ContinuousAt (fun q : Boltzmann.Configuration d N × ℝ =>
          (q.1 j).2) p := by fun_prop
      have explicit := (position.add (continuousAt_snd.smul velocity)).add (onset.smul impulse)
      have formula : (fun q : Boltzmann.Configuration d N × ℝ =>
          (oneCollisionRealCandidate ε i j q.1 q.2 j).1) =
          (fun q => (q.1 j).1 + q.2 • (q.1 j).2 +
            max (0 : ℝ) (q.2 - oneCollisionTime ε i j q.1) •
              (collisionCoefficient (q.1 i).2 (q.1 j).2 (oneCollisionNormal ε i j q.1) •
                oneCollisionNormal ε i j q.1)) := by
        funext q
        exact oneCollisionRealCandidate_position_second ε i j q.1 q.2
      rw [formula]
      exact explicit.continuousWithinAt
    · have formula : (fun q : Boltzmann.Configuration d N × ℝ =>
          (oneCollisionRealCandidate ε i j q.1 q.2 k).1) =
          (fun q => (configurationFreeTransport q.2 q.1 k).1) := by
        funext q
        exact congrArg Prod.fst
          (oneCollisionRealCandidate_apply_other ε i j q.1 k first second q.2)
      rw [formula]
      exact (show Continuous (fun q : Boltzmann.Configuration d N × ℝ =>
        (configurationFreeTransport q.2 q.1 k).1) by
          unfold configurationFreeTransport freeTransport
          fun_prop).continuousAt.continuousWithinAt

/-- Joint position continuity of the common-clock matching candidate
under exactly the individual edge root conditions. Tied roots are allowed;
no other-pair separation, whole-path continuity, or physical open-cell
realization is supplied or concluded here. -/
theorem continuousOn_matchingRealCandidate_position
    {d N m : ℕ} (ε T : ℝ) (M : CollisionLabelMatching N m) (k : Fin N) :
    ContinuousOn (fun p : Boltzmann.Configuration d N × ℝ =>
      (matchingRealCandidate ε M p.1 p.2 k).1)
      ({Z | ∀ e, Z ∈ oneCollisionDomain ε T (M.left e) (M.right e)} ×ˢ
        (Set.univ : Set ℝ)) := by
  by_cases hasEdge : ∃ e, M.Contains e k
  · obtain ⟨e, contains⟩ := hasEdge
    have formula : (fun p : Boltzmann.Configuration d N × ℝ =>
        (matchingRealCandidate ε M p.1 p.2 k).1) =
        (fun p => (oneCollisionRealCandidate ε (M.left e) (M.right e) p.1 p.2 k).1) := by
      funext p
      exact congrArg Prod.fst (matchingRealCandidate_apply_of_contains ε M p.1 p.2 e k contains)
    rw [formula]
    apply (continuousOn_oneCollisionRealCandidate_position
      ε T (M.left e) (M.right e) (M.left_ne_right e) k).mono
    intro p hp
    exact ⟨hp.1 e, hp.2⟩
  · have unused : ∀ e, ¬ M.Contains e k := not_exists.mp hasEdge
    have formula : (fun p : Boltzmann.Configuration d N × ℝ =>
        (matchingRealCandidate ε M p.1 p.2 k).1) =
        (fun p => (configurationFreeTransport p.2 p.1 k).1) := by
      funext p
      exact congrArg Prod.fst (matchingRealCandidate_apply_unused ε M p.1 p.2 k unused)
    rw [formula]
    exact (show Continuous (fun p : Boltzmann.Configuration d N × ℝ =>
      (configurationFreeTransport p.2 p.1 k).1) by
        unfold configurationFreeTransport freeTransport
        fun_prop).continuousOn

end Boltzmann.HardSphere
