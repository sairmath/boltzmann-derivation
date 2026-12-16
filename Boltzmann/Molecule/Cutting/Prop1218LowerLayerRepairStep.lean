module

public import Boltzmann.Molecule.Cutting.Prop1218LowerLayerPairSelection
public import Boltzmann.Molecule.Cutting.Prop1218LowerLayerPairRun
public import Boltzmann.Molecule.Cutting.Prop1218LowerLayerTripleRun

/-!
# Source-produced lower repair while upper atoms remain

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
inductive proposition1218LowerLayerRepairStep (M : RawIncidence) :
    Finset M.Atom → Finset M.Atom → List (Finset M.Atom × Finset M.Atom) →
      Finset M.Atom → Finset M.Atom → Prop
  | pair {S L : Finset M.Atom} {a b : M.Atom} (segment : M.OvSegment)
      (marked : M.proposition1218LowerLayerMarkedPair S L a b)
      (witness : M.proposition1218LowerPairSegment S a b segment)
      (minimal : ∀ (x y : M.Atom) (other : M.OvSegment),
        M.proposition1218LowerLayerMarkedPair S L x y →
        M.proposition1218LowerPairSegment S x y other →
        segment.edges.countP (fun e => decide (M.edgeForm e = .bond)) ≤
          other.edges.countP (fun e => decide (M.edgeForm e = .bond))) :
      proposition1218LowerLayerRepairStep M S L [(S, {a, b})] (S \ {a, b}) (L \ {a, b})
  | triple {S L : Finset M.Atom} {a b c : M.Atom}
      (noPair : ∀ x ∈ L, ∀ y ∈ L, M.degreeIn S x = 3 → M.degreeIn S y = 3 →
        M.proposition1218OvAdjacentIn S x y → x = y)
      (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) (distinct : a ≠ c)
      (first : M.proposition1218OvAdjacentIn S a b)
      (last : M.proposition1218OvAdjacentIn S b c)
      (aThree : M.degreeIn S a = 3) (bFour : M.degreeIn S b = 4) (cThree : M.degreeIn S c = 3) :
      proposition1218LowerLayerRepairStep M S L [(S, {a}), (S \ {a}, {b, c})]
        (S \ {a, b, c}) (L \ {a, b, c})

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

/-- A nonproper lower carrier constructs the next original repair Run.
The actual priority and minimum-segment choice are retained. Descent and
atom cost concern the lower carrier, while all degrees use the whole state. -/
theorem p1218_lowerLayer_repair_step_exists
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {R : Finset M.Atom} {U : M.proposition1217UD}
    (state : M.proposition1218LowerLayerNearProper hbond R U.state U.lower)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (nonproper : ¬ M.proposition1218StageThreeOvProper hbond U.state U.lower) :
    ∃ P : M.proposition1217Run, P.start = U.state ∧
      M.proposition1218LowerLayerRepairStep U.state U.lower P.steps P.remaining (U.lower ∩ P.remaining) ∧
      M.proposition1218LowerLayerNearProper hbond R P.remaining (U.lower ∩ P.remaining) ∧
      (U.lower ∩ P.remaining).card < U.lower.card ∧
      U.lower.card ≤ (U.lower ∩ P.remaining).card + 3 ∧
      (∀ sa ∈ P.steps, M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsThirtyThree sa.1 sa.2) ∧
      P.fourCount = 0 ∧
      P.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) = 1 ∧
      (∀ sa ∈ P.steps, sa.2 ⊆ U.lower) ∧
      ∀ sa ∈ P.steps, ∀ q ∈ U.lower ∩ sa.1, M.degreeIn sa.1 q = 3 ∨ M.degreeIn sa.1 q = 4 := by
  classical
  have restrictCut (B : Finset M.Atom) : U.lower ∩ (U.state \ B) = U.lower \ B := by
    ext q
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, state.carrier h.1, h.2⟩⟩
  by_cases available : ∃ a b, M.proposition1218LowerLayerMarkedPair U.state U.lower a b
  · obtain ⟨a, b, segment, marked, witness, minimal⟩ := p1218_lowerLayer_minimal_pair_exists path available
    obtain ⟨ha, hb, distinct, edge, aThree, bThree⟩ := marked
    obtain ⟨P, start, steps, remaining, shape, four, count, next, _⟩ :=
      p1218_lowerLayer_nearProper_pair_run path acyclic regular noTwo state noReverse
        ha hb distinct edge aThree bThree
    have inside : ({a, b} : Finset M.Atom) ⊆ U.lower :=
      Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
    have size := cut_size inside (by simp) (by simp [distinct])
    have lower : U.lower ∩ P.remaining = U.lower \ {a, b} := by rw [remaining, restrictCut]
    refine ⟨P, start, ?_, ?_, ?_, ?_, ?_, four, count, ?_, ?_⟩
    · rw [steps, remaining, restrictCut]
      exact .pair segment ⟨ha, hb, distinct, edge, aThree, bThree⟩ witness minimal
    · simpa only [lower] using next
    · simpa only [lower] using size.1
    · simpa only [lower] using size.2
    · intro sa member
      rw [steps] at member
      have same := List.mem_singleton.mp member
      subst sa
      exact Or.inr shape
    · intro sa member
      rw [steps] at member
      have same := List.mem_singleton.mp member
      subst sa
      exact inside
    · intro sa member q alive
      rw [steps] at member
      have same := List.mem_singleton.mp member
      subst sa
      exact p1218_lowerLayer_nearProper_degrees state q (Finset.mem_inter.mp alive).1
  · have noPair : ∀ x ∈ U.lower, ∀ y ∈ U.lower,
        M.degreeIn U.state x = 3 → M.degreeIn U.state y = 3 →
        M.proposition1218OvAdjacentIn U.state x y → x = y := by
      intro x hx y hy xThree yThree edge
      by_contra distinct
      exact available ⟨x, y, hx, hy, distinct, edge, xThree, yThree⟩
    have violation : ∃ a ∈ U.lower, ∃ c ∈ U.lower,
        M.degreeIn U.state a = 3 ∧ M.degreeIn U.state c = 3 ∧
        M.proposition1218StageThreeSelectNear U.state U.lower a c ∧ a ≠ c := by
      by_contra absent
      apply nonproper
      refine ⟨state.proper.1, p1218_lowerLayer_nearProper_degrees state, ?_⟩
      intro a ha c hc aThree cThree near
      by_contra distinct
      exact absent ⟨a, ha, c, hc, aThree, cThree, near, distinct⟩
    obtain ⟨a, ha, c, hc, aThree, cThree, near, distinct⟩ := violation
    rcases near with equal | direct | ⟨b, hb, first, last⟩
    · exact False.elim (distinct equal)
    · exact False.elim (distinct (noPair a ha c hc aThree cThree direct))
    · have bFour : M.degreeIn U.state b = 4 := by
        rcases p1218_lowerLayer_nearProper_degrees state b hb with three | four
        · exact False.elim (adjacent_distinct first (noPair a ha b hb aThree three first))
        · exact four
      obtain ⟨P, start, steps, remaining, shapes, four, count, intermediate, next, _⟩ :=
        p1218_lowerLayer_nearProper_triple_run path acyclic regular noTwo state noReverse noPair
          ha hb hc distinct first last aThree bFour cThree
      have inside : ({a, b, c} : Finset M.Atom) ⊆ U.lower := by
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨ha, hb, hc⟩
      have small : ({a, b, c} : Finset M.Atom).card ≤ 3 := by
        have one := Finset.card_insert_le a ({b, c} : Finset M.Atom)
        have two := Finset.card_insert_le b ({c} : Finset M.Atom)
        simp only [Finset.card_singleton] at two
        omega
      have size := cut_size inside (by simp) small
      have lower : U.lower ∩ P.remaining = U.lower \ {a, b, c} := by rw [remaining, restrictCut]
      refine ⟨P, start, ?_, ?_, ?_, ?_, shapes, four, count, ?_, ?_⟩
      · rw [steps, remaining, restrictCut]
        exact .triple noPair ha hb hc distinct first last aThree bFour cThree
      · simpa only [lower] using next
      · simpa only [lower] using size.1
      · simpa only [lower] using size.2
      · intro sa member
        rw [steps] at member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · exact Finset.singleton_subset_iff.mpr ha
        · exact Finset.insert_subset_iff.mpr ⟨hb, Finset.singleton_subset_iff.mpr hc⟩
      · intro sa member q alive
        rw [steps] at member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · exact p1218_lowerLayer_nearProper_degrees state q (Finset.mem_inter.mp alive).1
        · apply intermediate q
          exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp alive).1,
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp alive).2).2⟩

end Boltzmann.Molecule.RawIncidence
