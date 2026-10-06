module

public import Boltzmann.Molecule.ActualRootClockFubini
public import Boltzmann.Molecule.ActualProjectedRootClockSections

/-!
# Actual projected root-clock volume recurrences

Locked arXiv:2408.07818v3, printed91--92, the two recursive inequalities
in(9.92) and(9.95). The set is the literal image of the original descendant
clock domain under restriction to its retained coordinates.

We pull back the indicator of that ALREADY PROJECTED set, then integrate
only its retained coordinates. This is not the marginal of the original
domain over the omitted clocks. Its equality with the projected volume is
proved by restriction after finite-coordinate update. The actual child
blocks are disjoint under acyclicity and the original one-parent condition.
The proved block factorization of C1660 therefore applies without any
finite-mass or integrability assumption.

When the root is retained, Tonelli peels off its coordinate and the literal
section inclusion bounds the remaining integral. When the root is omitted,
there is no root integral: the original-endpoint child inclusion directly
bounds the product of child projected volumes. Empty retained blocks,
leaves, unary branches and arbitrary finite child families are included.
No factorial estimate or final projected-volume bound is claimed here.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualProjectedRootClockVolume

open Classical MeasureTheory Set
open ActualProjectedRootClockSections ActualRootClockFubini
open scoped ENNReal BigOperators

noncomputable section

private def projectedIndicator
    (M : RawIncidence) (root : M.Atom) (omitted : Finset M.Atom) (a b : ℝ) :
    Definition73RealAtomTimes M → ℝ≥0∞ :=
  fun times => (projectedRootDomain M root omitted a b).indicator
    (fun _ => (1 : ℝ≥0∞)) ((M.descendantsOf root \ omitted).restrict times)

private theorem measurable_projectedIndicator
    (M : RawIncidence) (root : M.Atom) (omitted : Finset M.Atom) (a b : ℝ) :
    Measurable (projectedIndicator M root omitted a b) := by
  exact (measurable_const.indicator
    (measurableSet_projectedRootDomain M root omitted a b)).comp
      (Finset.measurable_restrict (M.descendantsOf root \ omitted))

private theorem projectedIndicator_dependsOn
    (M : RawIncidence) (root : M.Atom) (omitted : Finset M.Atom) (a b : ℝ) :
    DependsOn (projectedIndicator M root omitted a b)
      (↑(M.descendantsOf root \ omitted) : Set M.Atom) := by
  intro first second same
  have restricted : (M.descendantsOf root \ omitted).restrict first =
      (M.descendantsOf root \ omitted).restrict second := by
    funext atom
    exact same atom.1 atom.2
  exact congrArg ((projectedRootDomain M root omitted a b).indicator
    (fun _ => (1 : ℝ≥0∞))) restricted

private theorem lmarginal_projectedIndicator_eq_volume
    (M : RawIncidence) (root : M.Atom) (omitted : Finset M.Atom) (a b : ℝ)
    (base : Definition73RealAtomTimes M) :
    lmarginal (fun _ : M.Atom => (volume : Measure ℝ))
        (M.descendantsOf root \ omitted) (projectedIndicator M root omitted a b) base =
      volume (projectedRootDomain M root omitted a b) := by
  change (∫⁻ clocks : (atom : ↥(M.descendantsOf root \ omitted)) → ℝ,
    (projectedRootDomain M root omitted a b).indicator (fun _ => (1 : ℝ≥0∞))
      ((M.descendantsOf root \ omitted).restrict
        (Function.updateFinset base (M.descendantsOf root \ omitted) clocks))) = _
  simp only [Function.restrict_updateFinset]
  exact lintegral_indicator_one (measurableSet_projectedRootDomain M root omitted a b)

private theorem retained_erase_root_eq_child_blocks
    (M : RawIncidence) (acyclic : M.ParentAcyclic)
    (root : M.Atom) (omitted : Finset M.Atom) :
    (M.descendantsOf root \ omitted).erase root =
      ((Finset.univ : Finset M.Atom).filter fun child => M.Parent root child).biUnion
        (fun child => M.descendantsOf child \ omitted) := by
  rw [← Finset.erase_sdiff_comm,
    ActualRootedDescendantPartition.descendants_erase_eq_children_biUnion M acyclic root]
  ext atom
  simp only [Finset.mem_sdiff, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨child, childMember, member⟩, notOmitted⟩
    exact ⟨child, childMember, member, notOmitted⟩
  · rintro ⟨child, childMember, member, notOmitted⟩
    exact ⟨⟨child, childMember, member⟩, notOmitted⟩

private theorem retained_child_blocks_disjoint
    (M : RawIncidence) (acyclic : M.ParentAcyclic)
    (oneParent : ∀ {child first second : M.Atom},
      M.Parent first child → M.Parent second child → first = second)
    (root : M.Atom) (omitted : Finset M.Atom) :
    Set.PairwiseDisjoint
      (↑((Finset.univ : Finset M.Atom).filter fun child => M.Parent root child))
      (fun child => M.descendantsOf child \ omitted) := by
  exact (ActualRootedDescendantPartition.children_descendants_pairwiseDisjoint
    M acyclic oneParent root).mono (fun _ => Finset.sdiff_subset)

/-- The actual projected volume is bounded by the integral of the child
projected-volume product when the root clock is retained. No original
omitted clock is integrated out or fixed to define this projection. -/
theorem volume_projectedRootDomain_le_root_integral
    (M : RawIncidence) (acyclic : M.ParentAcyclic)
    (oneParent : ∀ {child first second : M.Atom},
      M.Parent first child → M.Parent second child → first = second)
    (root : M.Atom) (omitted : Finset M.Atom) (a b : ℝ)
    (rootRetained : root ∉ omitted) :
    volume (projectedRootDomain M root omitted a b) ≤
      ∫⁻ rootTime in Ioo a b,
        ∏ child ∈ (Finset.univ : Finset M.Atom).filter (fun child => M.Parent root child),
          volume (projectedRootDomain M child omitted a rootTime) := by
  classical
  let children := (Finset.univ : Finset M.Atom).filter (fun child => M.Parent root child)
  let retained := M.descendantsOf root \ omitted
  let block (child : M.Atom) := M.descendantsOf child \ omitted
  let test := projectedIndicator M root omitted a b
  have measurableTest : Measurable test := measurable_projectedIndicator M root omitted a b
  have rootMember : root ∈ retained :=
    Finset.mem_sdiff.mpr ⟨M.self_mem_descendantsOf root, rootRetained⟩
  have partition : retained.erase root = children.biUnion block :=
    retained_erase_root_eq_child_blocks M acyclic root omitted
  have disjoint : Set.PairwiseDisjoint (↑children) block :=
    retained_child_blocks_disjoint M acyclic oneParent root omitted
  calc
    _ = lmarginal (fun _ : M.Atom => (volume : Measure ℝ)) retained test (fun _ => 0) :=
      (lmarginal_projectedIndicator_eq_volume M root omitted a b (fun _ => 0)).symm
    _ = ∫⁻ rootTime,
        lmarginal (fun _ : M.Atom => (volume : Measure ℝ)) (retained.erase root) test
          (Function.update (fun _ => 0) root rootTime) :=
      lmarginal_erase test measurableTest rootMember (fun _ => 0)
    _ ≤ ∫⁻ rootTime, (Ioo a b).indicator
        (fun rootTime => ∏ child ∈ children,
          volume (projectedRootDomain M child omitted a rootTime)) rootTime := by
      apply lintegral_mono
      intro rootTime
      let base : Definition73RealAtomTimes M := Function.update (fun _ => 0) root rootTime
      have rootValue (clocks : (atom : retained.erase root) → ℝ) :
          Function.updateFinset base (retained.erase root) clocks root = rootTime := by
        simp [Function.updateFinset, base]
      by_cases inWindow : rootTime ∈ Ioo a b
      · rw [Set.indicator_of_mem inWindow]
        let childTest (child : M.Atom) := projectedIndicator M child omitted a rootTime
        have measurableChild (child : M.Atom) : Measurable (childTest child) :=
          measurable_projectedIndicator M child omitted a rootTime
        have factor (clocks : (atom : retained.erase root) → ℝ) :
            test (Function.updateFinset base (retained.erase root) clocks) ≤
              ∏ child ∈ children,
                childTest child (Function.updateFinset base (retained.erase root) clocks) := by
          let times := Function.updateFinset base (retained.erase root) clocks
          have rootEq : times root = rootTime := rootValue clocks
          change (projectedRootDomain M root omitted a b).indicator
              (fun _ => (1 : ℝ≥0∞)) (retained.restrict times) ≤
            ∏ child ∈ children, childTest child times
          by_cases member : retained.restrict times ∈ projectedRootDomain M root omitted a b
          · rw [Set.indicator_of_mem member]
            have geometry := projectedRootDomain_subset_retained_root
              M root omitted a b rootRetained member
            have childOne (child : M.Atom) (childMember : child ∈ children) :
                childTest child times = 1 := by
              have childOfRoot : M.Parent root child := (Finset.mem_filter.mp childMember).2
              have below := geometry.2 child childOfRoot
              change (block child).restrict times ∈
                projectedRootDomain M child omitted a (times root) at below
              have selected : (block child).restrict times ∈
                  projectedRootDomain M child omitted a rootTime := by
                simpa only [rootEq] using below
              exact Set.indicator_of_mem selected _
            exact le_of_eq (Finset.prod_eq_one childOne).symm
          · rw [Set.indicator_of_notMem member]
            exact bot_le
        calc
          _ ≤ lmarginal (fun _ : M.Atom => (volume : Measure ℝ)) (retained.erase root)
              (fun times => ∏ child ∈ children, childTest child times) base :=
            lintegral_mono factor
          _ = ∏ child ∈ children,
              lmarginal (fun _ : M.Atom => (volume : Measure ℝ))
                (block child) (childTest child) base := by
            rw [partition]
            exact lmarginal_product_disjoint_blocks children block childTest measurableChild
              (fun child => projectedIndicator_dependsOn M child omitted a rootTime) disjoint base
          _ = _ := by
            apply Finset.prod_congr rfl
            intro child _
            exact lmarginal_projectedIndicator_eq_volume M child omitted a rootTime base
      · rw [Set.indicator_of_notMem inWindow]
        have vanish (clocks : (atom : retained.erase root) → ℝ) :
            test (Function.updateFinset base (retained.erase root) clocks) = 0 := by
          let times := Function.updateFinset base (retained.erase root) clocks
          change (projectedRootDomain M root omitted a b).indicator
            (fun _ => (1 : ℝ≥0∞)) (retained.restrict times) = 0
          apply Set.indicator_of_notMem
          intro member
          have bounds := (projectedRootDomain_subset_retained_root
            M root omitted a b rootRetained member).1
          change a < times root ∧ times root < b at bounds
          have rootEq : times root = rootTime := rootValue clocks
          rw [rootEq] at bounds
          exact inWindow bounds
        change (∫⁻ clocks : (atom : retained.erase root) → ℝ,
          test (Function.updateFinset base (retained.erase root) clocks)) ≤ 0
        simp only [vanish, lintegral_zero, le_refl]
    _ = _ := lintegral_indicator measurableSet_Ioo _

/-- When the root is omitted there is no root integral. The literal
projected volume is bounded directly by the child projected-volume product
with the unchanged original upper endpoint. -/
theorem volume_projectedRootDomain_le_children_product
    (M : RawIncidence) (acyclic : M.ParentAcyclic)
    (oneParent : ∀ {child first second : M.Atom},
      M.Parent first child → M.Parent second child → first = second)
    (root : M.Atom) (omitted : Finset M.Atom) (a b : ℝ)
    (rootOmitted : root ∈ omitted) :
    volume (projectedRootDomain M root omitted a b) ≤
      ∏ child ∈ (Finset.univ : Finset M.Atom).filter (fun child => M.Parent root child),
        volume (projectedRootDomain M child omitted a b) := by
  classical
  let children := (Finset.univ : Finset M.Atom).filter (fun child => M.Parent root child)
  let retained := M.descendantsOf root \ omitted
  let block (child : M.Atom) := M.descendantsOf child \ omitted
  let test := projectedIndicator M root omitted a b
  let childTest (child : M.Atom) := projectedIndicator M child omitted a b
  have partition : retained = children.biUnion block :=
    retained_carrier_eq_children_of_root_omitted M acyclic root omitted rootOmitted
  have disjoint : Set.PairwiseDisjoint (↑children) block :=
    retained_child_blocks_disjoint M acyclic oneParent root omitted
  have measurableChild (child : M.Atom) : Measurable (childTest child) :=
    measurable_projectedIndicator M child omitted a b
  have factor (times : Definition73RealAtomTimes M) :
      test times ≤ ∏ child ∈ children, childTest child times := by
    change (projectedRootDomain M root omitted a b).indicator
        (fun _ => (1 : ℝ≥0∞)) (retained.restrict times) ≤
      ∏ child ∈ children, childTest child times
    by_cases member : retained.restrict times ∈ projectedRootDomain M root omitted a b
    · rw [Set.indicator_of_mem member]
      have geometry := projectedRootDomain_subset_children M root omitted a b member
      have childOne (child : M.Atom) (childMember : child ∈ children) :
          childTest child times = 1 := by
        have childOfRoot : M.Parent root child := (Finset.mem_filter.mp childMember).2
        have below := geometry child childOfRoot
        change (block child).restrict times ∈ projectedRootDomain M child omitted a b at below
        exact Set.indicator_of_mem below _
      exact le_of_eq (Finset.prod_eq_one childOne).symm
    · rw [Set.indicator_of_notMem member]
      exact bot_le
  calc
    _ = lmarginal (fun _ : M.Atom => (volume : Measure ℝ)) retained test (fun _ => 0) :=
      (lmarginal_projectedIndicator_eq_volume M root omitted a b (fun _ => 0)).symm
    _ ≤ lmarginal (fun _ : M.Atom => (volume : Measure ℝ)) retained
        (fun times => ∏ child ∈ children, childTest child times) (fun _ => 0) :=
      lmarginal_mono factor (fun _ => 0)
    _ = ∏ child ∈ children,
        lmarginal (fun _ : M.Atom => (volume : Measure ℝ))
          (block child) (childTest child) (fun _ => 0) := by
      rw [partition]
      exact lmarginal_product_disjoint_blocks children block childTest measurableChild
        (fun child => projectedIndicator_dependsOn M child omitted a b) disjoint (fun _ => 0)
    _ = _ := by
      apply Finset.prod_congr rfl
      intro child _
      exact lmarginal_projectedIndicator_eq_volume M child omitted a b (fun _ => 0)

end

end Boltzmann.Molecule.ActualProjectedRootClockVolume
