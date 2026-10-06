module

public import Boltzmann.Molecule.ActualRootedDescendantPartition
public import Boltzmann.Molecule.ActualRootClockDomain
public import Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# Actual root-coordinate clock Fubini

Locked arXiv:2408.07818v3, printed90--92, the root integration used in
(9.86) and (9.92). The domain below uses precisely the original descendant
atom coordinates. Its restriction identity with the existing full-clock
predicate is proved, so unused coordinates never contribute an infinite
Lebesgue factor and no values of omitted clocks are fixed as a substitute
for projection.

Root-coordinate Tonelli and the actual disjoint child-descendant partition
give the exact volume recurrence. The reusable finite-block identity is
proved from mathlib's finite-coordinate marginals, not supplied as a law.
Leaves, unary branches and arbitrary finite child sets are all included.
No binary branching, integrability, precomputed volume, source kernel,
projected-volume estimate or final descendant-factor formula is assumed.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualRootClockFubini

open Classical MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable section

/-- The literal descendant clock domain, with its native finite-product
Lebesgue measure and unchanged original atom labels. -/
def descendantClockDomain (M : RawIncidence) (root : M.Atom) (a b : ℝ) :
    Set ((atom : M.descendantsOf root) → ℝ) :=
  {times |
    (∀ atom, a < times atom ∧ times atom < b) ∧
      ∀ parent child, M.Parent parent.1 child.1 → times child < times parent}

/-- Restriction gives exactly the already-defined full-clock predicate;
the domain is independent of every coordinate outside the descendants. -/
theorem mem_descendantClockDomain_iff
    (M : RawIncidence) (root : M.Atom) (a b : ℝ)
    (times : Definition73RealAtomTimes M) :
    (fun atom : M.descendantsOf root => times atom.1) ∈
        descendantClockDomain M root a b ↔
      times ∈ ActualRootClockDomain.rootClockDomain M root a b := by
  constructor
  · rintro ⟨bounds, ordered⟩
    refine ⟨?_, ?_⟩
    · intro atom member
      exact bounds ⟨atom, member⟩
    · intro parent parentMember child childMember related
      exact ordered ⟨parent, parentMember⟩ ⟨child, childMember⟩ related
  · rintro ⟨bounds, ordered⟩
    refine ⟨?_, ?_⟩
    · intro atom
      exact bounds atom.1 atom.2
    · intro parent child related
      exact ordered parent.1 parent.2 child.1 child.2 related

theorem measurableSet_descendantClockDomain
    (M : RawIncidence) (root : M.Atom) (a b : ℝ) :
    MeasurableSet (descendantClockDomain M root a b) := by
  have openDomain : IsOpen (descendantClockDomain M root a b) := by
    unfold descendantClockDomain
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine (isOpen_iInter_of_finite fun atom => ?_).inter ?_
    · exact (isOpen_lt continuous_const (continuous_apply atom)).inter
        (isOpen_lt (continuous_apply atom) continuous_const)
    · refine isOpen_iInter_of_finite fun parent =>
        isOpen_iInter_of_finite fun child =>
        isOpen_iInter_of_finite fun _ => ?_
      exact isOpen_lt (continuous_apply child) (continuous_apply parent)
  exact openDomain.measurableSet

private theorem indicator_dependsOn_descendants
    (M : RawIncidence) (root : M.Atom) (a b : ℝ) :
    DependsOn
      ((ActualRootClockDomain.rootClockDomain M root a b).indicator
        (fun _ => (1 : ℝ≥0∞))) (M.descendantsOf root) := by
  intro first second same
  have restricted :
      (fun atom : M.descendantsOf root => first atom.1) =
        (fun atom : M.descendantsOf root => second atom.1) := by
    funext atom
    exact same atom.1 atom.2
  have membership :
      first ∈ ActualRootClockDomain.rootClockDomain M root a b ↔
        second ∈ ActualRootClockDomain.rootClockDomain M root a b := by
    rw [← mem_descendantClockDomain_iff M root a b first,
      ← mem_descendantClockDomain_iff M root a b second, restricted]
  by_cases member : first ∈ ActualRootClockDomain.rootClockDomain M root a b
  · rw [Set.indicator_of_mem member, Set.indicator_of_mem (membership.mp member)]
  · rw [Set.indicator_of_notMem member,
      Set.indicator_of_notMem (mt membership.mpr member)]

private theorem lmarginal_eq_of_dependsOn
    {I : Type*} [DecidableEq I] (s : Finset I)
    (f : (I → ℝ) → ℝ≥0∞) (depends : DependsOn f s) (first second : I → ℝ) :
    lmarginal (fun _ : I => (volume : Measure ℝ)) s f first =
      lmarginal (fun _ : I => (volume : Measure ℝ)) s f second := by
  unfold lmarginal
  apply lintegral_congr
  intro clocks
  apply depends
  intro coordinate member
  change coordinate ∈ s at member
  simp only [Function.updateFinset, member, dite_true]

/-- Finite-coordinate Tonelli for functions depending on disjoint blocks.
The factorization is proved, including empty blocks and infinite masses;
it supplies the same coordinate calculus for later literal projections. -/
theorem lmarginal_product_disjoint_blocks
    {I J : Type*} [DecidableEq I] [DecidableEq J]
    (indices : Finset J) (block : J → Finset I)
    (f : J → (I → ℝ) → ℝ≥0∞)
    (measurable : ∀ index, Measurable (f index))
    (depends : ∀ index, DependsOn (f index) (block index))
    (disjoint : Set.PairwiseDisjoint (↑indices) block) (base : I → ℝ) :
    lmarginal (fun _ : I => (volume : Measure ℝ)) (indices.biUnion block)
        (fun clocks => ∏ index ∈ indices, f index clocks) base =
      ∏ index ∈ indices,
        lmarginal (fun _ : I => (volume : Measure ℝ)) (block index) (f index) base := by
  classical
  revert disjoint base
  induction indices using Finset.induction_on with
  | empty =>
      intro _ base
      simp
  | @insert index indices notMember inductionHypothesis =>
      intro disjoint base
      have restDisjoint : Set.PairwiseDisjoint (↑indices) block := by
        intro first firstMember second secondMember different
        exact disjoint (Finset.mem_insert_of_mem firstMember)
          (Finset.mem_insert_of_mem secondMember) different
      have blockDisjoint : Disjoint (block index) (indices.biUnion block) := by
        apply (Finset.disjoint_biUnion_right _ _ _).mpr
        intro other otherMember
        exact disjoint (Finset.mem_insert_self index indices)
          (Finset.mem_insert_of_mem otherMember)
          (fun equal => notMember (equal.symm ▸ otherMember))
      have measurableRest : Measurable (fun clocks => ∏ other ∈ indices, f other clocks) :=
        indices.measurable_fun_prod (fun other _ => measurable other)
      have unchanged (base' : I → ℝ)
          (clocks : (coordinate : indices.biUnion block) → ℝ) :
          f index (Function.updateFinset base' (indices.biUnion block) clocks) =
            f index base' := by
        apply depends index
        intro coordinate member
        have outside : coordinate ∉ indices.biUnion block := by
          intro inRest
          exact Finset.disjoint_left.mp blockDisjoint member inRest
        simp only [Function.updateFinset, outside, dite_false]
      have inner (base' : I → ℝ) :
          lmarginal (fun _ : I => (volume : Measure ℝ)) (indices.biUnion block)
              (fun clocks => f index clocks * ∏ other ∈ indices, f other clocks) base' =
            f index base' * ∏ other ∈ indices,
              lmarginal (fun _ : I => (volume : Measure ℝ)) (block other) (f other) base := by
        calc
          _ = f index base' *
              lmarginal (fun _ : I => (volume : Measure ℝ)) (indices.biUnion block)
                (fun clocks => ∏ other ∈ indices, f other clocks) base' := by
            unfold lmarginal
            simp only [unchanged base']
            exact lintegral_const_mul (f index base')
              (measurableRest.comp measurable_updateFinset)
          _ = _ := by
            rw [inductionHypothesis restDisjoint base']
            congr 1
            apply Finset.prod_congr rfl
            intro other _
            exact lmarginal_eq_of_dependsOn (block other) (f other)
              (depends other) base' base
      simp only [Finset.biUnion_insert, Finset.prod_insert notMember]
      calc
        _ = lmarginal (fun _ : I => (volume : Measure ℝ)) (block index)
            (lmarginal (fun _ : I => (volume : Measure ℝ)) (indices.biUnion block)
              (fun clocks => f index clocks * ∏ other ∈ indices, f other clocks)) base :=
          congrFun (lmarginal_union (fun _ : I => (volume : Measure ℝ)) _
            ((measurable index).mul measurableRest) blockDisjoint) base
        _ = lmarginal (fun _ : I => (volume : Measure ℝ)) (block index)
            (fun clocks => f index clocks * ∏ other ∈ indices,
              lmarginal (fun _ : I => (volume : Measure ℝ))
                (block other) (f other) base) base := by
          congr 1
          funext clocks
          exact inner clocks
        _ = _ :=
          lintegral_mul_const _ ((measurable index).comp measurable_updateFinset)

private theorem lmarginal_indicator_eq_volume
    (M : RawIncidence) (root : M.Atom) (a b : ℝ)
    (base : Definition73RealAtomTimes M) :
    lmarginal (fun _ : M.Atom => (volume : Measure ℝ)) (M.descendantsOf root)
        ((ActualRootClockDomain.rootClockDomain M root a b).indicator
          (fun _ => (1 : ℝ≥0∞))) base =
      volume (descendantClockDomain M root a b) := by
  change (∫⁻ clocks : (atom : M.descendantsOf root) → ℝ,
    (ActualRootClockDomain.rootClockDomain M root a b).indicator
      (fun _ => (1 : ℝ≥0∞))
      (Function.updateFinset base (M.descendantsOf root) clocks)) = _
  calc
    _ = ∫⁻ clocks : (atom : M.descendantsOf root) → ℝ,
        (descendantClockDomain M root a b).indicator (fun _ => (1 : ℝ≥0∞)) clocks := by
      apply lintegral_congr
      intro clocks
      have restriction :
          (fun atom : M.descendantsOf root =>
            Function.updateFinset base (M.descendantsOf root) clocks atom.1) = clocks :=
        Function.restrict_updateFinset base clocks
      have membership := mem_descendantClockDomain_iff M root a b
        (Function.updateFinset base (M.descendantsOf root) clocks)
      rw [restriction] at membership
      by_cases member : clocks ∈ descendantClockDomain M root a b
      · rw [Set.indicator_of_mem (membership.mp member), Set.indicator_of_mem member]
      · rw [Set.indicator_of_notMem (mt membership.mpr member),
          Set.indicator_of_notMem member]
    _ = _ := lintegral_indicator_one (measurableSet_descendantClockDomain M root a b)

/-- Exact actual root-Fubini recurrence. Immediate children retain their
original descendant carriers; their upper endpoint is the integrated root
clock. This includes leaves and arbitrary finite branching, and is valid
for all real endpoints (also equal or reversed endpoints). -/
theorem volume_descendantClockDomain_eq_root_integral
    (M : RawIncidence) (acyclic : M.ParentAcyclic)
    (oneParent : ∀ {child first second : M.Atom},
      M.Parent first child → M.Parent second child → first = second)
    (root : M.Atom) (a b : ℝ) :
    volume (descendantClockDomain M root a b) =
      ∫⁻ rootTime in Ioo a b,
        ∏ child ∈ (Finset.univ : Finset M.Atom).filter (fun child => M.Parent root child),
          volume (descendantClockDomain M child a rootTime) := by
  classical
  let children := (Finset.univ : Finset M.Atom).filter (fun child => M.Parent root child)
  let test := (ActualRootClockDomain.rootClockDomain M root a b).indicator
    (fun _ => (1 : ℝ≥0∞))
  have measurableTest : Measurable test :=
    measurable_const.indicator (ActualRootClockDomain.measurableSet_rootClockDomain M root a b)
  have partition : (M.descendantsOf root).erase root = children.biUnion M.descendantsOf :=
    ActualRootedDescendantPartition.descendants_erase_eq_children_biUnion M acyclic root
  have disjoint : Set.PairwiseDisjoint (↑children) M.descendantsOf :=
    ActualRootedDescendantPartition.children_descendants_pairwiseDisjoint M acyclic oneParent root
  calc
    _ = lmarginal (fun _ : M.Atom => (volume : Measure ℝ))
        (M.descendantsOf root) test (fun _ => 0) :=
      (lmarginal_indicator_eq_volume M root a b (fun _ => 0)).symm
    _ = ∫⁻ rootTime,
        lmarginal (fun _ : M.Atom => (volume : Measure ℝ))
          ((M.descendantsOf root).erase root) test
          (Function.update (fun _ => 0) root rootTime) :=
      lmarginal_erase test measurableTest (M.self_mem_descendantsOf root) (fun _ => 0)
    _ = ∫⁻ rootTime, (Ioo a b).indicator
        (fun rootTime => ∏ child ∈ children,
          volume (descendantClockDomain M child a rootTime)) rootTime := by
      apply lintegral_congr
      intro rootTime
      let base : Definition73RealAtomTimes M := Function.update (fun _ => 0) root rootTime
      have rootValue (clocks : (atom : (M.descendantsOf root).erase root) → ℝ) :
          Function.updateFinset base ((M.descendantsOf root).erase root) clocks root =
            rootTime := by
        simp [Function.updateFinset, base]
      by_cases inWindow : rootTime ∈ Ioo a b
      · rw [Set.indicator_of_mem inWindow]
        let childTest (child : M.Atom) :=
          (ActualRootClockDomain.rootClockDomain M child a rootTime).indicator
            (fun _ => (1 : ℝ≥0∞))
        have measurableChild (child : M.Atom) : Measurable (childTest child) :=
          measurable_const.indicator
            (ActualRootClockDomain.measurableSet_rootClockDomain M child a rootTime)
        have factor (clocks : (atom : (M.descendantsOf root).erase root) → ℝ) :
            test (Function.updateFinset base ((M.descendantsOf root).erase root) clocks) =
              ∏ child ∈ children,
                childTest child
                  (Function.updateFinset base ((M.descendantsOf root).erase root) clocks) := by
          let times := Function.updateFinset base ((M.descendantsOf root).erase root) clocks
          have rootEq : times root = rootTime := rootValue clocks
          have membership :
              times ∈ ActualRootClockDomain.rootClockDomain M root a b ↔
                ∀ child ∈ children,
                  times ∈ ActualRootClockDomain.rootClockDomain M child a rootTime := by
            constructor
            · intro member child childMember
              have below :=
                ((ActualRootClockDomain.mem_rootClockDomain_iff_root_children
                  M root a b times).mp member).2 child (Finset.mem_filter.mp childMember).2
              simpa only [rootEq] using below
            · intro below
              apply (ActualRootClockDomain.mem_rootClockDomain_iff_root_children
                M root a b times).mpr
              refine ⟨?_, ?_⟩
              · simpa only [rootEq] using
                  (show a < rootTime ∧ rootTime < b from inWindow)
              · intro child related
                have member := below child (Finset.mem_filter.mpr ⟨Finset.mem_univ child, related⟩)
                simpa only [rootEq] using member
          change (ActualRootClockDomain.rootClockDomain M root a b).indicator
              (fun _ => (1 : ℝ≥0∞)) times =
            ∏ child ∈ children,
              (ActualRootClockDomain.rootClockDomain M child a rootTime).indicator
                (fun _ => (1 : ℝ≥0∞)) times
          by_cases member : times ∈ ActualRootClockDomain.rootClockDomain M root a b
          · rw [Set.indicator_of_mem member]
            symm
            apply Finset.prod_eq_one
            intro child childMember
            exact Set.indicator_of_mem (membership.mp member child childMember) _
          · rw [Set.indicator_of_notMem member]
            have failed := mt membership.mpr member
            push Not at failed
            obtain ⟨child, childMember, notMember⟩ := failed
            symm
            exact Finset.prod_eq_zero childMember (Set.indicator_of_notMem notMember _)
        calc
          _ = lmarginal (fun _ : M.Atom => (volume : Measure ℝ))
              ((M.descendantsOf root).erase root)
              (fun times => ∏ child ∈ children, childTest child times) base := by
            exact lintegral_congr factor
          _ = ∏ child ∈ children,
              lmarginal (fun _ : M.Atom => (volume : Measure ℝ))
                (M.descendantsOf child) (childTest child) base := by
            rw [partition]
            exact lmarginal_product_disjoint_blocks children M.descendantsOf childTest
              measurableChild (fun child => indicator_dependsOn_descendants M child a rootTime)
              disjoint base
          _ = _ := by
            apply Finset.prod_congr rfl
            intro child _
            exact lmarginal_indicator_eq_volume M child a rootTime base
      · rw [Set.indicator_of_notMem inWindow]
        change (∫⁻ clocks : (atom : (M.descendantsOf root).erase root) → ℝ,
          test (Function.updateFinset base ((M.descendantsOf root).erase root) clocks)) = 0
        have vanish (clocks : (atom : (M.descendantsOf root).erase root) → ℝ) :
            test (Function.updateFinset base ((M.descendantsOf root).erase root) clocks) = 0 := by
          apply Set.indicator_of_notMem
          intro member
          have bounds :=
            ((ActualRootClockDomain.mem_rootClockDomain_iff_root_children M root a b
              (Function.updateFinset base ((M.descendantsOf root).erase root) clocks)).mp member).1
          apply inWindow
          change a < rootTime ∧ rootTime < b
          simpa only [rootValue clocks] using bounds
        simp only [vanish, lintegral_zero]
    _ = _ := lintegral_indicator measurableSet_Ioo _

end

end Boltzmann.Molecule.ActualRootClockFubini
