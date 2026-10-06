module

public import Boltzmann.HardSphere.AlexanderMatchingRawSmooth
public import Boltzmann.HardSphere.AlexanderMatchingStableSectors
public import Boltzmann.HardSphere.AlexanderOneCollisionPairCongruence

/-!
# Actual fixed-mask backward reconstruction on a matching window

The source is the genuine geometric matching chronology domain. At each
actual observation in its closed physical horizon, the mask records
exactly the selected roots strictly before that observation. For those
edges alone the old positive-root branch inverse is applicable. Its
reversed raw data and inverse equality are transferred to the complete
matching output through the two literal selected phase values, never by
identifying the whole matching configuration with a single-pair branch.

Edges not yet reflected use their exact incoming free coordinate, and
unused labels use free transport once. The incoming value at an observed
root belongs to this free case, so the identities below also retain
collision observations and both horizon endpoints. The contact-free case
used for smooth chart transitions is a specialization, not an extra
physical premise hidden in the reconstruction theorem.

There is no backward-anchor test-domain assumption, global realization,
event ordering, nonsimultaneity, or supplied inverse-law premise. Disjoint
roots may coincide and the empty matching remains physical free motion
on its actual strict-separation domain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open Boltzmann.Kinetic

private theorem selected_candidate_eq_branch_after
    {d N : ℕ} (ε : ℝ) (i j : Fin N) (hij : i ≠ j)
    (Z : Boltzmann.Configuration d N) {t : ℝ}
    (after : oneCollisionTime ε i j Z < t) (k : Fin N)
    (selected : k = i ∨ k = j) :
    oneCollisionRealCandidate ε i j Z t k = oneCollisionBranch ε t i j Z k := by
  rw [oneCollisionRealCandidate_eq_outgoing ε i j Z after]
  rcases selected with first | second
  · subst k
    rw [oneCollisionBranch_first]
    simp only [configurationFreeTransport, oneCollisionRealCandidatePostState,
      configurationCollisionUpdate_apply_first _ _ _ _ hij]
  · subst k
    rw [oneCollisionBranch_second ε t i j hij]
    simp only [configurationFreeTransport, oneCollisionRealCandidatePostState,
      configurationCollisionUpdate_apply_second]

private theorem matching_selected_pair_eq_branch_after
    {d N m : ℕ} (ε : ℝ) (M : CollisionLabelMatching N m)
    (Z : Boltzmann.Configuration d N) {t : ℝ} (e : Fin m)
    (after : oneCollisionTime ε (M.left e) (M.right e) Z < t) :
    let Y := matchingRealCandidate ε M Z t
    let B := oneCollisionBranch ε t (M.left e) (M.right e) Z
    Y (M.left e) = B (M.left e) ∧ Y (M.right e) = B (M.right e) := by
  constructor
  · exact (matchingRealCandidate_apply_left ε M Z t e).trans
      (selected_candidate_eq_branch_after ε (M.left e) (M.right e)
        (M.left_ne_right e) Z after (M.left e) (Or.inl rfl))
  · exact (matchingRealCandidate_apply_right ε M Z t e).trans
      (selected_candidate_eq_branch_after ε (M.left e) (M.right e)
        (M.left_ne_right e) Z after (M.right e) (Or.inr rfl))

/-- The actual matching output has the reversed nonzero raw data on
every edge selected by its genuine strict-past mask. This follows from
the physical one-pair reversal laws at that edge and true pair locality;
unreflected edges are not burdened with an irrelevant backward root test. -/
theorem matchingRealCandidate_mem_reversed_matchingRawBranchDomain
    {d N m : ℕ} {ε T : ℝ} {M : CollisionLabelMatching N m}
    {Z : Boltzmann.Configuration d N}
    (member : Z ∈ matchingChronologyDomain ε T M) (t : Icc (0 : ℝ) T) :
    reverseConfigurationVelocities (matchingRealCandidate ε M Z t.1) ∈
      matchingRawBranchDomain ε M (matchingRootSideMask ε M Z t.1) := by
  intro e reflected
  have after : oneCollisionTime ε (M.left e) (M.right e) Z < t.1 :=
    of_decide_eq_true reflected
  have originalDomain := member.2.2.1 e
  have shortDomain : Z ∈ oneCollisionDomain ε t.1 (M.left e) (M.right e) :=
    ⟨originalDomain.1, originalDomain.2.1, originalDomain.2.2.1, after⟩
  let Y := matchingRealCandidate ε M Z t.1
  let B := oneCollisionBranch ε t.1 (M.left e) (M.right e) Z
  have pair := matching_selected_pair_eq_branch_after ε M Z e after
  have first : Y (M.left e) = B (M.left e) := pair.1
  have second : Y (M.right e) = B (M.right e) := pair.2
  have reversedDomain : reverseConfigurationVelocities B ∈
      oneCollisionDomain ε t.1 (M.left e) (M.right e) :=
    (oneCollisionBranch_reverse_data member.1 (M.left e) (M.right e)
      (M.left_ne_right e) Z shortDomain).2.2
  have reversedRaw : reverseConfigurationVelocities B ∈
      oneCollisionRawDomain ε (M.left e) (M.right e) :=
    ⟨ne_of_gt reversedDomain.1, ne_of_gt reversedDomain.2.1⟩
  change reverseConfigurationVelocities Y ∈
    oneCollisionRawDomain ε (M.left e) (M.right e)
  simpa only [oneCollisionRawDomain, mem_ofPred_eq,
    oneCollisionRelativePosition, oneCollisionRelativeVelocity,
    reverseConfigurationVelocities, first, second] using reversedRaw

/-- The fixed backward coordinate formula selected by the actual
strict-past mask recovers the literal starting configuration throughout
the genuine closed matching horizon. The source value at a root remains
incoming, so only strict-past edges invoke the old branch inverse. -/
theorem matchingFixedBackwardBranch_matchingRealCandidate
    {d N m : ℕ} {ε T : ℝ} {M : CollisionLabelMatching N m}
    {Z : Boltzmann.Configuration d N}
    (member : Z ∈ matchingChronologyDomain ε T M) (t : Icc (0 : ℝ) T) :
    matchingFixedBackwardBranch ε M (matchingRootSideMask ε M Z t.1)
      (matchingRealCandidate ε M Z t.1) t.1 = Z := by
  let Y := matchingRealCandidate ε M Z t.1
  change matchingFixedBackwardBranch ε M (matchingRootSideMask ε M Z t.1) Y t.1 = Z
  funext k
  by_cases hasEdge : ∃ e, M.Contains e k
  · obtain ⟨e, contains⟩ := hasEdge
    rw [matchingFixedBackwardBranch_apply_of_contains ε M
      (matchingRootSideMask ε M Z t.1) Y t.1 e k contains]
    by_cases after : oneCollisionTime ε (M.left e) (M.right e) Z < t.1
    · have reflected : matchingRootSideMask ε M Z t.1 e = true :=
        decide_eq_true after
      rw [ite_eq_left reflected]
      have originalDomain := member.2.2.1 e
      have shortDomain : Z ∈ oneCollisionDomain ε t.1 (M.left e) (M.right e) :=
        ⟨originalDomain.1, originalDomain.2.1, originalDomain.2.2.1, after⟩
      let B := oneCollisionBranch ε t.1 (M.left e) (M.right e) Z
      have pair := matching_selected_pair_eq_branch_after ε M Z e after
      have first : Y (M.left e) = B (M.left e) := pair.1
      have second : Y (M.right e) = B (M.right e) := pair.2
      calc
        oneCollisionInverse ε t.1 (M.left e) (M.right e) Y k =
            oneCollisionInverse ε t.1 (M.left e) (M.right e) B k :=
          oneCollisionInverse_apply_eq_of_pair_eq ε t.1 (M.left e) (M.right e) k
            Y B first second contains
        _ = Z k := congrArg (fun W : Boltzmann.Configuration d N => W k)
          (oneCollisionInverse_leftInverse member.1 (M.left e) (M.right e)
            (M.left_ne_right e) Z shortDomain)
    · have notReflected : matchingRootSideMask ε M Z t.1 e ≠ true := by
        intro reflected
        exact after (of_decide_eq_true reflected)
      rw [ite_eq_right notReflected]
      have actual : Y k = freeTransport t.1 (Z k) := by
        change matchingRealCandidate ε M Z t.1 k = _
        rw [matchingRealCandidate_apply_of_contains ε M Z t.1 e k contains,
          oneCollisionRealCandidate_eq_incoming ε (M.left e) (M.right e) Z
            (le_of_not_gt after)]
        rfl
      change freeTransport (-t.1) (Y k) = Z k
      rw [actual, ← freeTransport_add, neg_add_cancel, freeTransport_zero]
  · have unused : ∀ e, ¬ M.Contains e k := not_exists.mp hasEdge
    rw [matchingFixedBackwardBranch_apply_unused ε M
      (matchingRootSideMask ε M Z t.1) Y t.1 k unused]
    have actual : Y k = freeTransport t.1 (Z k) :=
      matchingRealCandidate_apply_unused ε M Z t.1 k unused
    change freeTransport (-t.1) (Y k) = Z k
    rw [actual, ← freeTransport_add, neg_add_cancel, freeTransport_zero]

end Boltzmann.HardSphere
