module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoClosureBarrier
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoFirstTouch

/-!
# A geometric barrier for direction-independent region actions

An original ov-connected barrier with degree-four boundary confines every
selected cut and its degree-three partner. Its outside degree lower bound
also excludes cleanup cuts. Induction follows the literal Run states and
preserves the original complement without any choice-order assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Each actual action respects the original geometric barrier. -/
theorem p1218_regionAction_barrier
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed)
    {U : M.proposition1217UD} {A B T C : Finset M.Atom}
    (forest : M.IsForestIn hbond U.lower)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (inside : B ⊆ U.lower) (nonempty : B.Nonempty)
    (connected : ∀ x y : M.AtomIn B,
      M.proposition1218SameOvComponentWithin U.state B x y)
    (boundaryFour : ∀ q ∈ M.proposition1218StageTwoOvBoundary U.state U.lower B,
      M.degreeIn U.state q = 4)
    (oldThree : ∀ q ∈ U.lower, 3 ≤ M.degreeIn U.state q)
    (region : A ⊆ B) (subset : T ⊆ U.state) (keep : U.state \ B ⊆ T)
    (action : M.proposition1218StageTwoRegionAction U.lower A T C) : C ⊆ B := by
  classical
  cases action with
  | single selected _ _ _ _ => exact Finset.singleton_subset_iff.mpr (region selected)
  | pair selected _ member _ _ degree adjacent _ =>
      have partner := p1218_closureBarrier_pair_mem path regular noTwo hbond forest
        noReverse inside nonempty connected boundaryFour subset keep (region selected)
        (Finset.mem_inter.mp member).1 degree adjacent
      exact Finset.insert_subset_iff.mpr ⟨region selected, Finset.singleton_subset_iff.mpr partner⟩
  | @cleanup m member degree _ =>
      apply Finset.singleton_subset_iff.mpr
      by_contra outside
      have minimum := p1218_closureBarrier_degree_ge_three path acyclic regular noTwo
        hbond forest noReverse inside nonempty connected boundaryFour oldThree keep
        (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp member).1, outside⟩)
      omega

/-- Every displayed pre-state in the original chain preserves the barrier. -/
theorem p1218_regionChain_barrier
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed)
    {U : M.proposition1217UD} {A B : Finset M.Atom}
    (forest : M.IsForestIn hbond U.lower)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (inside : B ⊆ U.lower) (nonempty : B.Nonempty)
    (connected : ∀ x y : M.AtomIn B,
      M.proposition1218SameOvComponentWithin U.state B x y)
    (boundaryFour : ∀ q ∈ M.proposition1218StageTwoOvBoundary U.state U.lower B,
      M.degreeIn U.state q = 4)
    (oldThree : ∀ q ∈ U.lower, 3 ≤ M.degreeIn U.state q) (region : A ⊆ B)
    (steps : List (Finset M.Atom × Finset M.Atom)) (start : Finset M.Atom)
    (chain : steps.IsChain fun s t => t.1 = s.1 \ s.2)
    (head : ∀ sa ∈ steps.head?, sa.1 = start)
    (actions : ∀ sa ∈ steps, M.proposition1218StageTwoRegionAction U.lower A sa.1 sa.2)
    (subset : start ⊆ U.state) (keep : U.state \ B ⊆ start) :
    (∀ sa ∈ steps, sa.2 ⊆ B) ∧ U.state \ B ⊆ M.proposition1217Remaining start steps := by
  induction steps generalizing start with
  | nil => exact ⟨by simp, keep⟩
  | cons sa rest ih =>
      have state : sa.1 = start := head sa (by simp)
      have currentSubset : sa.1 ⊆ U.state := state.symm ▸ subset
      have currentKeep : U.state \ B ⊆ sa.1 := state.symm ▸ keep
      have first := p1218_regionAction_barrier path acyclic regular noTwo hbond forest
        noReverse inside nonempty connected boundaryFour oldThree region currentSubset
        currentKeep (actions sa (List.mem_cons_self))
      obtain ⟨link, tailChain⟩ := List.isChain_cons.mp chain
      have tailHead : ∀ sb ∈ rest.head?, sb.1 = start \ sa.2 := by
        intro sb member
        exact (link sb member).trans (congrArg (fun X => X \ sa.2) state)
      have nextKeep : U.state \ B ⊆ start \ sa.2 := by
        intro a member
        exact Finset.mem_sdiff.mpr
          ⟨keep member, fun cut => (Finset.mem_sdiff.mp member).2 (first cut)⟩
      obtain ⟨tailCuts, finalKeep⟩ := ih (start \ sa.2) tailChain tailHead
        (fun sb member => actions sb (List.mem_cons_of_mem sa member))
        (Finset.sdiff_subset.trans subset) nextKeep
      refine ⟨?_, finalKeep⟩
      intro sb member
      rcases List.mem_cons.mp member with rfl | member
      · exact first
      · exact tailCuts sb member

/-- The same original Run confines all cuts and preserves the old exterior. -/
theorem p1218_regionRun_barrier
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed)
    {U : M.proposition1217UD} {A B : Finset M.Atom}
    (forest : M.IsForestIn hbond U.lower)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (inside : B ⊆ U.lower) (nonempty : B.Nonempty)
    (connected : ∀ x y : M.AtomIn B,
      M.proposition1218SameOvComponentWithin U.state B x y)
    (boundaryFour : ∀ q ∈ M.proposition1218StageTwoOvBoundary U.state U.lower B,
      M.degreeIn U.state q = 4)
    (oldThree : ∀ q ∈ U.lower, 3 ≤ M.degreeIn U.state q) (region : A ⊆ B)
    (R : M.proposition1217Run) (start : R.start = U.state)
    (actions : ∀ sa ∈ R.steps, M.proposition1218StageTwoRegionAction U.lower A sa.1 sa.2) :
    (∀ sa ∈ R.steps, sa.2 ⊆ B) ∧ U.state \ B ⊆ R.remaining := by
  exact p1218_regionChain_barrier path acyclic regular noTwo hbond forest noReverse
    inside nonempty connected boundaryFour oldThree region R.steps R.start R.chain R.head
    actions (start.symm ▸ Finset.Subset.refl U.state) (start.symm ▸ Finset.sdiff_subset)

end Boltzmann.Molecule.RawIncidence
