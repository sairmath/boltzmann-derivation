module

public import Boltzmann.Molecule.Cutting.Prop1218LowerPairSelection

/-!
# Source-produced next repair in Definition 13.12(4)--(5)

The actual step relation records the fewest-bonds pair choice, or a
distance-two triple only when no pair remains. Every nonproper state with
the source single-loss geometry constructs one of these actual Runs,
strictly decreases its carrier, and retains the same reference geometry.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The literal two branches and priority of the lower repair algorithm. -/
inductive proposition1218LowerRepairStep (M : RawIncidence) :
    Finset M.Atom → List (Finset M.Atom × Finset M.Atom) → Finset M.Atom → Prop
  | pair {S : Finset M.Atom} {a b : M.Atom} (segment : M.OvSegment)
      (marked : M.proposition1218LowerMarkedPair S a b)
      (witness : M.proposition1218LowerPairSegment S a b segment)
      (minimal : ∀ (x y : M.Atom) (other : M.OvSegment),
        M.proposition1218LowerMarkedPair S x y →
        M.proposition1218LowerPairSegment S x y other →
        segment.edges.countP (fun e => decide (M.edgeForm e = .bond)) ≤
          other.edges.countP (fun e => decide (M.edgeForm e = .bond))) :
      proposition1218LowerRepairStep M S [(S, {a, b})] (S \ {a, b})
  | triple {S : Finset M.Atom} {a b c : M.Atom}
      (noPair : ∀ x ∈ S, ∀ y ∈ S, M.degreeIn S x = 3 → M.degreeIn S y = 3 →
        M.proposition1218OvAdjacentIn S x y → x = y)
      (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (distinct : a ≠ c)
      (first : M.proposition1218OvAdjacentIn S a b)
      (last : M.proposition1218OvAdjacentIn S b c)
      (aThree : M.degreeIn S a = 3) (bFour : M.degreeIn S b = 4) (cThree : M.degreeIn S c = 3) :
      proposition1218LowerRepairStep M S [(S, {a}), (S \ {a}, {b, c})] (S \ {a, b, c})

private theorem cut_size {S B : Finset M.Atom}
    (inside : B ⊆ S) (nonempty : B.Nonempty) (small : B.card ≤ 3) :
    (S \ B).card < S.card ∧ S.card ≤ (S \ B).card + 3 := by
  have size := Finset.card_sdiff_add_card_eq_card inside
  have positive := Finset.card_pos.mpr nonempty
  omega

private theorem adjacent_distinct {S : Finset M.Atom} {a b : M.Atom}
    (edge : M.proposition1218OvAdjacentIn S a b) : a ≠ b := by
  rcases edge with ⟨_, _, _, _, different, _⟩ | ⟨_, _, _, _, different, _⟩
  · exact different.symm
  · exact different

/-- A nonproper source state constructs the original next repair, with
its literal Run, strict carrier descent, exact one-33 count and no Four.
No execution or output invariant is supplied as a premise. -/
theorem p1218_lower_repair_step_exists
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {R S : Finset M.Atom}
    (state : M.proposition1218LowerNearProper hbond R S)
    (nonproper : ¬ M.proposition1218StageThreeOvProper hbond S S) :
    ∃ P : M.proposition1217Run, P.start = S ∧
      M.proposition1218LowerRepairStep S P.steps P.remaining ∧
      M.proposition1218LowerNearProper hbond R P.remaining ∧
      P.remaining.card < S.card ∧ S.card ≤ P.remaining.card + 3 ∧
      (∀ sa ∈ P.steps, M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsThirtyThree sa.1 sa.2) ∧
      P.fourCount = 0 ∧
      P.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) = 1 ∧
      ∀ sa ∈ P.steps, ∀ q ∈ sa.1, M.degreeIn sa.1 q = 3 ∨ M.degreeIn sa.1 q = 4 := by
  classical
  by_cases available : ∃ a b, M.proposition1218LowerMarkedPair S a b
  · obtain ⟨a, b, segment, marked, witness, minimal⟩ := p1218_lower_minimal_pair_exists path available
    obtain ⟨ha, hb, distinct, edge, aThree, bThree⟩ := marked
    obtain ⟨P, start, steps, remaining, shape, four, count, next, _⟩ :=
      p1218_lower_nearProper_pair_run path acyclic regular noTwo state ha hb distinct edge aThree bThree
    have inside : ({a, b} : Finset M.Atom) ⊆ S :=
      Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
    have size := cut_size inside (by simp) (by simp [distinct])
    refine ⟨P, start, ?_, next, remaining ▸ size.1, remaining ▸ size.2, ?_, four, count, ?_⟩
    · rw [steps, remaining]
      exact .pair segment ⟨ha, hb, distinct, edge, aThree, bThree⟩ witness minimal
    · intro sa member
      rw [steps] at member
      have same := List.mem_singleton.mp member
      subst sa
      exact Or.inr shape
    · intro sa member
      rw [steps] at member
      have same := List.mem_singleton.mp member
      subst sa
      exact p1218_lower_nearProper_degrees state
  · have noPair : ∀ x ∈ S, ∀ y ∈ S, M.degreeIn S x = 3 → M.degreeIn S y = 3 →
        M.proposition1218OvAdjacentIn S x y → x = y := by
      intro x hx y hy xThree yThree edge
      by_contra distinct
      exact available ⟨x, y, hx, hy, distinct, edge, xThree, yThree⟩
    have violation : ∃ a ∈ S, ∃ c ∈ S, M.degreeIn S a = 3 ∧ M.degreeIn S c = 3 ∧
        M.proposition1218StageThreeSelectNear S S a c ∧ a ≠ c := by
      by_contra absent
      apply nonproper
      refine ⟨state.proper.1, p1218_lower_nearProper_degrees state, ?_⟩
      intro a ha c hc aThree cThree near
      by_contra distinct
      exact absent ⟨a, ha, c, hc, aThree, cThree, near, distinct⟩
    obtain ⟨a, ha, c, hc, aThree, cThree, near, distinct⟩ := violation
    rcases near with equal | direct | ⟨b, hb, first, last⟩
    · exact False.elim (distinct equal)
    · exact False.elim (distinct (noPair a ha c hc aThree cThree direct))
    · have bFour : M.degreeIn S b = 4 := by
        rcases p1218_lower_nearProper_degrees state b hb with three | four
        · exact False.elim (adjacent_distinct first (noPair a ha b hb aThree three first))
        · exact four
      obtain ⟨P, start, steps, remaining, shapes, four, count, intermediate, next, _⟩ :=
        p1218_lower_nearProper_triple_run path acyclic regular noTwo state noPair
          ha hb hc distinct first last aThree bFour cThree
      have inside : ({a, b, c} : Finset M.Atom) ⊆ S := by
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨ha, hb, hc⟩
      have small : ({a, b, c} : Finset M.Atom).card ≤ 3 := by
        have one := Finset.card_insert_le a ({b, c} : Finset M.Atom)
        have two := Finset.card_insert_le b ({c} : Finset M.Atom)
        simp only [Finset.card_singleton] at two
        omega
      have size := cut_size inside (by simp) small
      refine ⟨P, start, ?_, next, remaining ▸ size.1, remaining ▸ size.2, shapes, four, count, ?_⟩
      · rw [steps, remaining]
        exact .triple noPair ha hb hc distinct first last aThree bFour cThree
      · intro sa member
        rw [steps] at member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · exact p1218_lower_nearProper_degrees state
        · exact intermediate

end Boltzmann.Molecule.RawIncidence
