module

public import Boltzmann.Molecule.Cutting.Prop1218MainudSurvivingConnections

/-!
# Actual lower components and the degree-three-minus-component quantity

The original full-lower connection assumption rules out a component with
no degree-three atom after upper is gone. Count the degree-three atoms in
their actual surviving-bond components. Every component contributes at
least one, and a component with m >= 2 contributes m <= 2(m - 1).
This gives the component arithmetic in (13.14) on the same actual state.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Every actual surviving lower component has a degree-three atom under
the original full-component connection assumption. No terminal mark or
component count is a premise. -/
theorem p1218_mainud_every_lower_component_three
    (path : M.LinePathWellFormed) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (connected : ∀ c : M.BondComponent U.lower,
      (∀ a ∈ M.componentOfClass U.lower c, M.degreeIn U.state a = 4) →
      (M.udIntactBondsBetween hbond U.state (M.componentOfClass U.lower c) U.upper).Nonempty)
    {S : Finset M.Atom} (inside : S ⊆ U.lower)
    (proper : M.proposition1218StageThreeOvProper hbond S S)
    {C : Finset M.Atom} (component : C ∈ M.proposition1218StageTwoLowerComponents S S) :
    (C ∩ M.proposition1218StageTwoDegreeThree S S).Nonempty := by
  classical
  have empty := p1218_mainud_lower_fullComponents_empty path regular top bottom connected inside
  by_contra absent
  obtain ⟨a, _, identity⟩ := (p1218_mem_lowerComponents S S C).mp component
  have inState : C ⊆ S := identity ▸ p1218_lowerComponent_subset S S a
  have full : M.r106IsFullIn S C := by
    intro b member
    apply (proper.2.1 b (inState member)).resolve_left
    intro three
    exact absent ⟨b, Finset.mem_inter.mpr ⟨member,
      (p1218_mem_stageTwoDegreeThree S S b).mpr ⟨inState member, three⟩⟩⟩
  have impossible : C ∈ M.p1218_fullLowerComponents S S := Finset.mem_filter.mpr ⟨component, full⟩
  rw [empty] at impossible
  exact Finset.notMem_empty C impossible

private theorem component_fiber (S Z : Finset M.Atom) (inside : Z ⊆ S)
    {C : Finset M.Atom} (member : C ∈ M.proposition1218StageTwoLowerComponents S S) :
    (Z.filter fun a => M.proposition1218StageTwoLowerComponent S S a = C) = C ∩ Z := by
  classical
  obtain ⟨b, _, component⟩ := (p1218_mem_lowerComponents S S C).mp member
  ext a
  constructor
  · intro ha
    obtain ⟨mark, identity⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_inter.mpr ⟨identity ▸ p1218_lowerComponent_self (inside mark), mark⟩
  · intro ha
    obtain ⟨inC, mark⟩ := Finset.mem_inter.mp ha
    exact Finset.mem_filter.mpr ⟨mark,
      (p1218_lowerComponent_eq_of_mem (component.symm ▸ inC)).trans component⟩

private theorem component_marks_sum (S Z : Finset M.Atom) (inside : Z ⊆ S) :
    Z.card = ∑ C ∈ M.proposition1218StageTwoLowerComponents S S, (C ∩ Z).card := by
  classical
  have source : (Z : Set M.Atom).MapsTo (M.proposition1218StageTwoLowerComponent S S)
      (M.proposition1218StageTwoLowerComponents S S) := by
    intro a member
    exact (p1218_mem_lowerComponents S S _).mpr ⟨a, inside member, rfl⟩
  rw [Finset.card_eq_sum_card_fiberwise source]
  apply Finset.sum_congr rfl
  intro C member
  rw [component_fiber S Z inside member]

/-- The actual number of surviving components is at most the actual
degree-three count. This is the nonnegativity needed before summing the
selected component contributions in (13.14). -/
theorem p1218_mainud_lower_components_card_le_degreeThree
    (path : M.LinePathWellFormed) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (connected : ∀ c : M.BondComponent U.lower,
      (∀ a ∈ M.componentOfClass U.lower c, M.degreeIn U.state a = 4) →
      (M.udIntactBondsBetween hbond U.state (M.componentOfClass U.lower c) U.upper).Nonempty)
    {S : Finset M.Atom} (inside : S ⊆ U.lower)
    (proper : M.proposition1218StageThreeOvProper hbond S S) :
    (M.proposition1218StageTwoLowerComponents S S).card ≤
      (M.proposition1218StageTwoDegreeThree S S).card := by
  have bound := Finset.sum_le_sum (fun C member => Nat.succ_le_of_lt
    (Finset.card_pos.mpr (p1218_mainud_every_lower_component_three
      path regular top bottom connected inside proper member)))
  rw [← component_marks_sum S (M.proposition1218StageTwoDegreeThree S S)
    (p1218_stageTwoDegreeThree_subset S S)] at bound
  simpa only [Finset.sum_const, smul_eq_mul, Nat.succ_eq_add_one, Nat.zero_add, mul_one] using bound

/-- The degree-three atoms in components with at least two such atoms
are bounded by twice degree-three-minus-components. This is the middle
component-counting inequality of (13.14), in a balanced natural form,
using actual surviving-bond components and the original source condition. -/
theorem p1218_mainud_two_mark_card_le_twice_excess
    (path : M.LinePathWellFormed) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (connected : ∀ c : M.BondComponent U.lower,
      (∀ a ∈ M.componentOfClass U.lower c, M.degreeIn U.state a = 4) →
      (M.udIntactBondsBetween hbond U.state (M.componentOfClass U.lower c) U.upper).Nonempty)
    {S : Finset M.Atom} (inside : S ⊆ U.lower)
    (proper : M.proposition1218StageThreeOvProper hbond S S) :
    (M.proposition1218StageTwoZ0 S S).card +
        2 * (M.proposition1218StageTwoLowerComponents S S).card ≤
      2 * (M.proposition1218StageTwoDegreeThree S S).card := by
  classical
  let Z := M.proposition1218StageTwoDegreeThree S S
  let A := M.proposition1218StageTwoZ0 S S
  have sub : A ⊆ Z := Finset.filter_subset _ _
  have localBound (C : Finset M.Atom) (member : C ∈ M.proposition1218StageTwoLowerComponents S S) :
      (C ∩ A).card + 2 ≤ 2 * (C ∩ Z).card := by
    have positive : 0 < (C ∩ Z).card := Finset.card_pos.mpr
      (p1218_mainud_every_lower_component_three path regular top bottom connected inside proper member)
    by_cases two : 2 ≤ (C ∩ Z).card
    · have bound := Finset.card_le_card (Finset.inter_subset_inter (Finset.Subset.refl C) sub)
      omega
    · have empty : C ∩ A = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro a ha
        obtain ⟨inC, mark⟩ := Finset.mem_inter.mp ha
        obtain ⟨_, count⟩ := (p1218_mem_stageTwoZ0 S S a).mp mark
        obtain ⟨b, _, identity⟩ := (p1218_mem_lowerComponents S S C).mp member
        have same := (p1218_lowerComponent_eq_of_mem (identity.symm ▸ inC)).trans identity
        rw [same] at count
        exact two count
      rw [empty, Finset.card_empty]
      omega
  have total := Finset.sum_le_sum localBound
  rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum,
    ← component_marks_sum S A (sub.trans (p1218_stageTwoDegreeThree_subset S S)),
    ← component_marks_sum S Z (p1218_stageTwoDegreeThree_subset S S)] at total
  simpa only [smul_eq_mul, Nat.mul_comm] using total

end Boltzmann.Molecule.RawIncidence
