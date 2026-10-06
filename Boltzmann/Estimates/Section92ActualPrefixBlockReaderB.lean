module

public import Boltzmann.Estimates.Section92ActualEventTransfersB

/-!
# The refined plan block of every node of the actual extended prefix

Locked arXiv:2408.07818v3: the fold (9.74)–(9.80) (printed pp. 88–89) along
the refined co-spine of Definitions 8.3, 8.11 and 8.16 (pp. 68–73), whose
blocks carry the (9.78) factors of Definition 9.4 (p. 76, pp. 83–84).

The actual extended prefix of a word leaf (`Section92ActualWordBuildPrefixB`)
walks the reversed refined plan
`(refinePlanB select (outputMolecule output.word leaf)).reverse`; its public
head `actual_build_prefix_headB` exposes the node at index `n` only through
its kind. This module reads every node back as the literal peel node of the
`n`-th block of the reversed plan, from the public readers of that module
alone (its frames are private and are not used or copied).

* `spineNextB`, `spine_eq_readbackB`: two nodes with the same literal spine
  have the same selection and the same continuation.
* `PrefixBuildB`, `prefixBuildB_of_lt`: at every index the prefix spine is the
  extended build `buildB` of the remaining reversed plan `plan.reverse.drop n`
  from the prefix remainder, whose atoms are exactly the remaining blocks'.
* `actual_prefix_node_peelB`: the actual node `actualPrefixNodeB … n more` is
  the literal `peelNodeB` of the block `B` with `plan.reverse[n]? = some B`
  (all earlier blocks free), unless `B` is a selected `{3}` block, in which
  case the node is neither kept nor `{33B}`.
* By block kind: `actual_prefix_node_twoB` (a kept `{2}` leaf),
  `actual_prefix_node_threeB` (a kept `{3}` node at the site of the block's
  atom), `actual_prefix_node_selectedB`, `actual_prefix_node_isolatedB` (the
  kept isolated step of the complement of the block; its piece has exactly
  the block's atoms) and `actual_prefix_node_thirtyThreeBB`.
* The component of a block: `mem_refinePlanB` and the shape readers
  `refineComponentB_*` (every block of the plan refines the run-output
  component at its `source` index, with the matching shape), and
  `earlier_atoms_subset_remainingB`: the atoms of every component listed
  before the block's component lie in the blocks still free after the node.

Nonclaims: no estimate and no measure statement; nothing about goodness.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualPrefixBlockReaderB

open Classical Boltzmann.Molecule
open HardSphere.Proposition97Qualified
open RawIncidence RawIncidence.CutComponent RawIncidence.OperationTree
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn TwoSidedLeaf)
open MoleculeData.GeneralCutComponents ActualProfileCutTree
open Section92ActualWordBuildPrefixB Section92ActualEventTransfersB

noncomputable section

/-! ## The continuation of a node -/

section Continuation

/-- The type of the continuation of an extended co-spine at a tree: a unit at
a leaf, the co-spine of the free output at a cut. -/
def SpineNextTypeB : {data : MoleculeData} → {wf : data.WellFormed} → CutTree data wf → Type
  | _, _, .leaf _ _ => PUnit
  | _, _, .cut _ free _ => CoSpineB free

/-- The continuation of an extended co-spine, whatever the kind of its root
node. -/
def spineNextB {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf} :
    CoSpineB tree → SpineNextTypeB tree
  | .leaf _ _ => PUnit.unit
  | .kept _ _ _ next => next
  | .thirtyThreeB _ _ _ next => next
  | .normalSelect _ _ _ next => next
  | .collisionSelect _ _ _ _ _ next => next

/-- The kind of the root of an extended co-spine: `0` a leaf, `1` kept, `2`
`{33B}`, `3` selected O, `4` selected C. -/
def spineKindB {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf} :
    CoSpineB tree → ℕ
  | .leaf _ _ => 0
  | .kept _ _ _ _ => 1
  | .thirtyThreeB _ _ _ _ => 2
  | .normalSelect _ _ _ _ => 3
  | .collisionSelect _ _ _ _ _ _ => 4

/-- The kind of a peel node, read on its leaf continuation. -/
def nodeKindB {R : MoleculeData} {wf : R.WellFormed} (node : PeelNodeB R wf) : ℕ :=
  spineKindB (node.node (CutTree.leaf _ _) (CoSpineB.leaf _ _))

/-- A kept node has kind `1`. -/
theorem nodeKindB_ofKept {R : MoleculeData} {wf : R.WellFormed}
    (selection : Finset R.incidence.Atom) (step : KeptStep R wf selection) :
    nodeKindB (PeelNodeB.ofKept selection step) = 1 := rfl

/-- A `{33B}` node has kind `2`. -/
theorem nodeKindB_thirtyThreeB {R : MoleculeData} {wf : R.WellFormed}
    (selection : Finset R.incidence.Atom)
    (leaf : TwoSidedLeaf (generalCutOutputData R wf selection false)
      (generalCutOutputData_wellFormed R wf selection false)) :
    nodeKindB (⟨selection, fun free next => .thirtyThreeB selection leaf free next⟩ :
      PeelNodeB R wf) = 2 := rfl

/-- A peel node whose continuation is read back by `spineNextB`. -/
def NextReadableB {R : MoleculeData} {wf : R.WellFormed} (node : PeelNodeB R wf) : Prop :=
  ∀ (free : CutTree (generalCutOutputData R wf node.selection true)
      (generalCutOutputData_wellFormed R wf node.selection true)) (next : CoSpineB free),
    spineNextB (node.node free next) = next

/-- Every node of the four kinds of the extended co-spine is read back. -/
theorem nextReadableB_of_cases {R : MoleculeData} {wf : R.WellFormed} {node : PeelNodeB R wf}
    (cases : ActualPrefixNodeCasesB R wf node) : NextReadableB node := by
  rcases cases with ⟨selection, step, rfl⟩ | ⟨selection, leaf, rfl⟩ |
    ⟨child, deletion, shape, rfl⟩ | ⟨site, kind, shape, rfl⟩ <;>
  · intro free next
    rfl

private theorem eq_mp_heqB {α β : Sort _} (h : α = β) (a : α) : HEq (Eq.mp h a) a := by
  subst h
  rfl

/-- **Two nodes with the same literal spine** have the same selection and the
same continuation. -/
theorem spine_eq_readbackB {R : MoleculeData} {wf : R.WellFormed}
    (node node' : PeelNodeB R wf) (read : NextReadableB node) (read' : NextReadableB node')
    (next : CoSpineBOn (generalCutOutputData R wf node.selection true)
      (generalCutOutputData_wellFormed R wf node.selection true))
    (next' : CoSpineBOn (generalCutOutputData R wf node'.selection true)
      (generalCutOutputData_wellFormed R wf node'.selection true))
    (same : (⟨.cut node.selection next.1 (.leaf _ _), node.node next.1 next.2⟩ :
        CoSpineBOn R wf) =
      ⟨.cut node'.selection next'.1 (.leaf _ _), node'.node next'.1 next'.2⟩) :
    node.selection = node'.selection ∧ HEq next next' := by
  obtain ⟨selection, f⟩ := node
  obtain ⟨selection', f'⟩ := node'
  obtain ⟨free, s⟩ := next
  obtain ⟨free', s'⟩ := next'
  obtain ⟨treeEq, spineEq⟩ := Sigma.mk.inj_iff.mp same
  obtain ⟨sameSelection, sameFree, -⟩ := CutTree.cut.inj treeEq
  subst sameSelection
  have freeEq := eq_of_heq sameFree
  subst freeEq
  have values : f free s = f' free s' := eq_of_heq spineEq
  have nexts : s = s' :=
    (read free s).symm.trans ((congrArg spineNextB values).trans (read' free s'))
  subst nexts
  exact ⟨rfl, HEq.rfl⟩

end Continuation

/-! ## Equal spines with a known kept or `{33B}` node -/

section KnownNode

variable {R : MoleculeData} {wf : R.WellFormed}

/-- **A node with the literal spine of a kept node is that kept node.** -/
theorem node_eq_ofKept_of_spineB {node : PeelNodeB R wf}
    (cases : ActualPrefixNodeCasesB R wf node)
    {selection : Finset R.incidence.Atom} {step : KeptStep R wf selection}
    {free : CutTree (generalCutOutputData R wf node.selection true)
      (generalCutOutputData_wellFormed R wf node.selection true)} {next : CoSpineB free}
    {free' : CutTree (generalCutOutputData R wf selection true)
      (generalCutOutputData_wellFormed R wf selection true)} {next' : CoSpineB free'}
    (same : (⟨.cut node.selection free (.leaf _ _), node.node free next⟩ : CoSpineBOn R wf) =
      ⟨.cut selection free' (.leaf _ _), .kept selection step free' next'⟩) :
    node = PeelNodeB.ofKept selection step := by
  rcases cases with ⟨selection₀, step₀, rfl⟩ | ⟨selection₀, leaf₀, rfl⟩ |
    ⟨child₀, deletion₀, shape₀, rfl⟩ | ⟨site₀, kind₀, shape₀, rfl⟩
  · obtain ⟨treeEq, spineEq⟩ := Sigma.mk.inj_iff.mp same
    obtain ⟨sameSelection, sameFree, -⟩ := CutTree.cut.inj treeEq
    change selection₀ = selection at sameSelection
    subst sameSelection
    have freeEq := eq_of_heq sameFree
    subst freeEq
    have values : CoSpineB.kept selection₀ step₀ free next =
        CoSpineB.kept selection₀ step free next' := eq_of_heq spineEq
    cases values
    rfl
  · obtain ⟨treeEq, spineEq⟩ := Sigma.mk.inj_iff.mp same
    obtain ⟨sameSelection, sameFree, -⟩ := CutTree.cut.inj treeEq
    change selection₀ = selection at sameSelection
    subst sameSelection
    have freeEq := eq_of_heq sameFree
    subst freeEq
    have values : CoSpineB.thirtyThreeB selection₀ leaf₀ free next =
        CoSpineB.kept selection₀ step free next' := eq_of_heq spineEq
    cases values
  · obtain ⟨treeEq, spineEq⟩ := Sigma.mk.inj_iff.mp same
    obtain ⟨sameSelection, sameFree, -⟩ := CutTree.cut.inj treeEq
    change Finset.univ.erase deletion₀.site.atom = selection at sameSelection
    subst sameSelection
    have freeEq := eq_of_heq sameFree
    subst freeEq
    have values : CoSpineB.normalSelect deletion₀ shape₀ free next =
        CoSpineB.kept (Finset.univ.erase deletion₀.site.atom) step free next' := eq_of_heq spineEq
    cases values
  · obtain ⟨treeEq, spineEq⟩ := Sigma.mk.inj_iff.mp same
    obtain ⟨sameSelection, sameFree, -⟩ := CutTree.cut.inj treeEq
    change Finset.univ.erase site₀ = selection at sameSelection
    subst sameSelection
    have freeEq := eq_of_heq sameFree
    subst freeEq
    have values : CoSpineB.collisionSelect wf site₀ kind₀ shape₀ free next =
        CoSpineB.kept (Finset.univ.erase site₀) step free next' := eq_of_heq spineEq
    cases values

/-- **A node with the literal spine of a `{33B}` node is that `{33B}` node.** -/
theorem node_eq_thirtyThreeB_of_spineB {node : PeelNodeB R wf}
    (cases : ActualPrefixNodeCasesB R wf node)
    {selection : Finset R.incidence.Atom}
    {leaf : TwoSidedLeaf (generalCutOutputData R wf selection false)
      (generalCutOutputData_wellFormed R wf selection false)}
    {free : CutTree (generalCutOutputData R wf node.selection true)
      (generalCutOutputData_wellFormed R wf node.selection true)} {next : CoSpineB free}
    {free' : CutTree (generalCutOutputData R wf selection true)
      (generalCutOutputData_wellFormed R wf selection true)} {next' : CoSpineB free'}
    (same : (⟨.cut node.selection free (.leaf _ _), node.node free next⟩ : CoSpineBOn R wf) =
      ⟨.cut selection free' (.leaf _ _), .thirtyThreeB selection leaf free' next'⟩) :
    node = ⟨selection, fun free next => .thirtyThreeB selection leaf free next⟩ := by
  rcases cases with ⟨selection₀, step₀, rfl⟩ | ⟨selection₀, leaf₀, rfl⟩ |
    ⟨child₀, deletion₀, shape₀, rfl⟩ | ⟨site₀, kind₀, shape₀, rfl⟩
  · obtain ⟨treeEq, spineEq⟩ := Sigma.mk.inj_iff.mp same
    obtain ⟨sameSelection, sameFree, -⟩ := CutTree.cut.inj treeEq
    change selection₀ = selection at sameSelection
    subst sameSelection
    have freeEq := eq_of_heq sameFree
    subst freeEq
    have values : CoSpineB.kept selection₀ step₀ free next =
        CoSpineB.thirtyThreeB selection₀ leaf free next' := eq_of_heq spineEq
    cases values
  · obtain ⟨treeEq, spineEq⟩ := Sigma.mk.inj_iff.mp same
    obtain ⟨sameSelection, sameFree, -⟩ := CutTree.cut.inj treeEq
    change selection₀ = selection at sameSelection
    subst sameSelection
    have freeEq := eq_of_heq sameFree
    subst freeEq
    have values : CoSpineB.thirtyThreeB selection₀ leaf₀ free next =
        CoSpineB.thirtyThreeB selection₀ leaf free next' := eq_of_heq spineEq
    cases values
    rfl
  · obtain ⟨treeEq, spineEq⟩ := Sigma.mk.inj_iff.mp same
    obtain ⟨sameSelection, sameFree, -⟩ := CutTree.cut.inj treeEq
    change Finset.univ.erase deletion₀.site.atom = selection at sameSelection
    subst sameSelection
    have freeEq := eq_of_heq sameFree
    subst freeEq
    have values : CoSpineB.normalSelect deletion₀ shape₀ free next =
        CoSpineB.thirtyThreeB (Finset.univ.erase deletion₀.site.atom) leaf free next' :=
      eq_of_heq spineEq
    cases values
  · obtain ⟨treeEq, spineEq⟩ := Sigma.mk.inj_iff.mp same
    obtain ⟨sameSelection, sameFree, -⟩ := CutTree.cut.inj treeEq
    change Finset.univ.erase site₀ = selection at sameSelection
    subst sameSelection
    have freeEq := eq_of_heq sameFree
    subst freeEq
    have values : CoSpineB.collisionSelect wf site₀ kind₀ shape₀ free next =
        CoSpineB.thirtyThreeB (Finset.univ.erase site₀) leaf free next' := eq_of_heq spineEq
    cases values

/-- A selected O node is not kept. -/
theorem normalSelect_node_ne_ofKeptB {child : MoleculeData} (deletion : ODeletion R child)
    (shape : (generalCutOutputData R wf (Finset.univ.erase deletion.site.atom)
      false).incidence.PieceIsThree Finset.univ Finset.univ)
    (selection : Finset R.incidence.Atom) (step : KeptStep R wf selection) :
    (⟨Finset.univ.erase deletion.site.atom,
        fun free next => .normalSelect deletion shape free next⟩ : PeelNodeB R wf) ≠
      PeelNodeB.ofKept selection step := by
  intro same
  have sameSelection : Finset.univ.erase deletion.site.atom = selection :=
    congrArg PeelNodeB.selection same
  subst sameSelection
  have nodes := eq_of_heq (PeelNodeB.mk.inj same).2
  have atLeaf := congrFun (congrFun nodes (ActualProfileCutTree.CutTree.leaf _ _))
    (CoSpineB.leaf _ _)
  cases atLeaf

/-- A selected C node is not kept. -/
theorem collisionSelect_node_ne_ofKeptB (site : R.incidence.Atom)
    (kind : R.incidence.atomKind site = .C)
    (shape : (generalCutOutputData R wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (selection : Finset R.incidence.Atom) (step : KeptStep R wf selection) :
    (⟨Finset.univ.erase site,
        fun free next => .collisionSelect wf site kind shape free next⟩ : PeelNodeB R wf) ≠
      PeelNodeB.ofKept selection step := by
  intro same
  have sameSelection : Finset.univ.erase site = selection := congrArg PeelNodeB.selection same
  subst sameSelection
  have nodes := eq_of_heq (PeelNodeB.mk.inj same).2
  have atLeaf := congrFun (congrFun nodes (ActualProfileCutTree.CutTree.leaf _ _))
    (CoSpineB.leaf _ _)
  cases atLeaf

/-- A selected O node is not a `{33B}` node. -/
theorem normalSelect_node_ne_thirtyThreeBB {child : MoleculeData} (deletion : ODeletion R child)
    (shape : (generalCutOutputData R wf (Finset.univ.erase deletion.site.atom)
      false).incidence.PieceIsThree Finset.univ Finset.univ)
    (selection : Finset R.incidence.Atom)
    (leaf : TwoSidedLeaf (generalCutOutputData R wf selection false)
      (generalCutOutputData_wellFormed R wf selection false)) :
    (⟨Finset.univ.erase deletion.site.atom,
        fun free next => .normalSelect deletion shape free next⟩ : PeelNodeB R wf) ≠
      ⟨selection, fun free next => .thirtyThreeB selection leaf free next⟩ := by
  intro same
  have sameSelection : Finset.univ.erase deletion.site.atom = selection :=
    congrArg PeelNodeB.selection same
  subst sameSelection
  have nodes := eq_of_heq (PeelNodeB.mk.inj same).2
  have atLeaf := congrFun (congrFun nodes (ActualProfileCutTree.CutTree.leaf _ _))
    (CoSpineB.leaf _ _)
  cases atLeaf

/-- A selected C node is not a `{33B}` node. -/
theorem collisionSelect_node_ne_thirtyThreeBB (site : R.incidence.Atom)
    (kind : R.incidence.atomKind site = .C)
    (shape : (generalCutOutputData R wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (selection : Finset R.incidence.Atom)
    (leaf : TwoSidedLeaf (generalCutOutputData R wf selection false)
      (generalCutOutputData_wellFormed R wf selection false)) :
    (⟨Finset.univ.erase site,
        fun free next => .collisionSelect wf site kind shape free next⟩ : PeelNodeB R wf) ≠
      ⟨selection, fun free next => .thirtyThreeB selection leaf free next⟩ := by
  intro same
  have sameSelection : Finset.univ.erase site = selection := congrArg PeelNodeB.selection same
  subst sameSelection
  have nodes := eq_of_heq (PeelNodeB.mk.inj same).2
  have atLeaf := congrFun (congrFun nodes (ActualProfileCutTree.CutTree.leaf _ _))
    (CoSpineB.leaf _ _)
  cases atLeaf

/-- A kept node is not a `{33B}` node. -/
theorem ofKept_ne_thirtyThreeBB (selection : Finset R.incidence.Atom)
    (step : KeptStep R wf selection) (selection' : Finset R.incidence.Atom)
    (leaf : TwoSidedLeaf (generalCutOutputData R wf selection' false)
      (generalCutOutputData_wellFormed R wf selection' false)) :
    PeelNodeB.ofKept selection step ≠
      ⟨selection', fun free next => .thirtyThreeB selection' leaf free next⟩ := by
  intro same
  have sameSelection : selection = selection' := congrArg PeelNodeB.selection same
  subst sameSelection
  have nodes := eq_of_heq (PeelNodeB.mk.inj same).2
  have atLeaf := congrFun (congrFun nodes (ActualProfileCutTree.CutTree.leaf _ _))
    (CoSpineB.leaf _ _)
  cases atLeaf

/-- A node with the literal spine of a node `P` that is a known kept node is
`P`. -/
theorem node_eq_ofKept_of_spine_peelB {node P : PeelNodeB R wf}
    (cases : ActualPrefixNodeCasesB R wf node)
    {selection : Finset R.incidence.Atom} {step : KeptStep R wf selection}
    (peelEq : P = PeelNodeB.ofKept selection step)
    {free : CutTree (generalCutOutputData R wf node.selection true)
      (generalCutOutputData_wellFormed R wf node.selection true)} {next : CoSpineB free}
    {free' : CutTree (generalCutOutputData R wf P.selection true)
      (generalCutOutputData_wellFormed R wf P.selection true)} {next' : CoSpineB free'}
    (same : (⟨.cut node.selection free (.leaf _ _), node.node free next⟩ : CoSpineBOn R wf) =
      ⟨.cut P.selection free' (.leaf _ _), P.node free' next'⟩) :
    node = P := by
  subst peelEq
  exact node_eq_ofKept_of_spineB cases same

/-- A node with the literal spine of a node `P` that is a known `{33B}` node
is `P`. -/
theorem node_eq_thirtyThreeB_of_spine_peelB {node P : PeelNodeB R wf}
    (cases : ActualPrefixNodeCasesB R wf node)
    {selection : Finset R.incidence.Atom}
    {leaf : TwoSidedLeaf (generalCutOutputData R wf selection false)
      (generalCutOutputData_wellFormed R wf selection false)}
    (peelEq : P = ⟨selection, fun free next => .thirtyThreeB selection leaf free next⟩)
    {free : CutTree (generalCutOutputData R wf node.selection true)
      (generalCutOutputData_wellFormed R wf node.selection true)} {next : CoSpineB free}
    {free' : CutTree (generalCutOutputData R wf P.selection true)
      (generalCutOutputData_wellFormed R wf P.selection true)} {next' : CoSpineB free'}
    (same : (⟨.cut node.selection free (.leaf _ _), node.node free next⟩ : CoSpineBOn R wf) =
      ⟨.cut P.selection free' (.leaf _ _), P.node free' next'⟩) :
    node = P := by
  subst peelEq
  exact node_eq_thirtyThreeB_of_spineB cases same

end KnownNode

/-! ## The literal peel node of one block -/

section PeelNode

variable {T : MoleculeData}

-- copy of the private actual_peel_node_casesB in Section92ActualWordBuildPrefixB
private theorem peel_node_casesB (wf : T.WellFormed) (treg : T.incidence.IsRegular)
    (noTwo : T.incidence.NoTwoOvSegments) (R : FreeRemainder T) (B : BlockB T.incidence)
    (rest : Finset T.incidence.Atom)
    (valid : B.Valid (Finset.univ \ rest)) (disjoint : Disjoint B.atoms rest)
    (image : ∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom) :
    ActualPrefixNodeCasesB R.data R.wf (peelNodeB wf treg noTwo R B rest valid disjoint image) := by
  have key : ∀ (tag : TagB) (htag : B.tag = tag),
      ActualPrefixNodeCasesB R.data R.wf
        (peelNodeOfTagB wf treg noTwo R B rest tag htag valid disjoint image) := by
    intro tag htag
    cases tag with
    | two =>
        simp only [peelNodeOfTagB, twoNodeB]
        split_ifs
        · exact Or.inl ⟨_, _, rfl⟩
        · unfold twoONodeB
          dsimp only
          split_ifs <;> exact Or.inl ⟨_, _, rfl⟩
    | three =>
        simp only [peelNodeOfTagB, threeNodeB]
        split_ifs
        · unfold threeCNodeB
          split_ifs
          · exact Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl⟩))
          · exact Or.inl ⟨_, _, rfl⟩
        · unfold threeONodeB
          dsimp only
          split_ifs
          · exact Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl⟩))
          · exact Or.inl ⟨_, _, rfl⟩
    | isolated => exact Or.inl ⟨_, _, rfl⟩
    | thirtyThreeB => exact Or.inr (Or.inl ⟨_, _, rfl⟩)
  exact key B.tag rfl

/-- **A selected `{3}` block is peeled by a selected node**, O (kind `3`) or
C (kind `4`). -/
theorem peelNodeB_selected_kindB (wf : T.WellFormed) (treg : T.incidence.IsRegular)
    (noTwo : T.incidence.NoTwoOvSegments) (R : FreeRemainder T) (B : BlockB T.incidence)
    (rest : Finset T.incidence.Atom)
    (valid : B.Valid (Finset.univ \ rest)) (disjoint : Disjoint B.atoms rest)
    (image : ∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom)
    (three : B.tag = .three) (selected : B.select = true) :
    nodeKindB (peelNodeB wf treg noTwo R B rest valid disjoint image) = 3 ∨
      nodeKindB (peelNodeB wf treg noTwo R B rest valid disjoint image) = 4 := by
  have key : ∀ (tag : TagB) (htag : B.tag = tag), tag = .three →
      nodeKindB (peelNodeOfTagB wf treg noTwo R B rest tag htag valid disjoint image) = 3 ∨
        nodeKindB (peelNodeOfTagB wf treg noTwo R B rest tag htag valid disjoint image) = 4 := by
    intro tag htag isThree
    subst isThree
    simp only [peelNodeOfTagB, threeNodeB]
    split_ifs
    · unfold threeCNodeB
      rw [ite_eq_left selected]
      exact Or.inr rfl
    · unfold threeONodeB
      dsimp only
      rw [ite_eq_left selected]
      exact Or.inl rfl
  exact key B.tag rfl three

/-- A selected `{3}` block is peeled by a node that is neither kept nor
`{33B}`. -/
theorem peelNodeB_selected_not_keptB (wf : T.WellFormed) (treg : T.incidence.IsRegular)
    (noTwo : T.incidence.NoTwoOvSegments) (R : FreeRemainder T) (B : BlockB T.incidence)
    (rest : Finset T.incidence.Atom)
    (valid : B.Valid (Finset.univ \ rest)) (disjoint : Disjoint B.atoms rest)
    (image : ∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom)
    (three : B.tag = .three) (selected : B.select = true) :
    (∀ (selection : Finset R.data.incidence.Atom) (step : KeptStep R.data R.wf selection),
      peelNodeB wf treg noTwo R B rest valid disjoint image ≠ PeelNodeB.ofKept selection step) ∧
    (∀ (selection : Finset R.data.incidence.Atom)
      (leaf : TwoSidedLeaf (generalCutOutputData R.data R.wf selection false)
        (generalCutOutputData_wellFormed R.data R.wf selection false)),
      peelNodeB wf treg noTwo R B rest valid disjoint image ≠
        ⟨selection, fun free next => .thirtyThreeB selection leaf free next⟩) := by
  have kind := peelNodeB_selected_kindB wf treg noTwo R B rest valid disjoint image three
    selected
  refine ⟨fun selection step same => ?_, fun selection leaf same => ?_⟩
  · rw [same] at kind
    rcases kind with kind | kind <;> cases kind
  · rw [same] at kind
    rcases kind with kind | kind <;> cases kind

end PeelNode

/-! ## One step of the extended build, read back -/

section BuildStep

variable {T : MoleculeData}

/-- **One step of the extended build, read back.** If a node of the four kinds
with continuation `next` has the same literal spine as the extended build of
`B :: B' :: rest`, its selection is that of the literal `peelNodeB … B` and
its continuation is the extended build of `B' :: rest` from the peeled
remainder. -/
theorem buildB_cons_cons_readbackB (twf : T.WellFormed) (treg : T.incidence.IsRegular)
    (noTwo : T.incidence.NoTwoOvSegments) (R : FreeRemainder T)
    (B B' : BlockB T.incidence) (rest : List (BlockB T.incidence))
    (valid : RevValidB ∅ (B :: B' :: rest))
    (image : ∀ x, x ∈ atomsOfB (B :: B' :: rest) ↔ x ∈ Set.range R.atom)
    (node : PeelNodeB R.data R.wf) (cases : ActualPrefixNodeCasesB R.data R.wf node)
    (next : CoSpineBOn (R.peel node.selection).data (R.peel node.selection).wf)
    (spine : buildB twf treg noTwo R (B :: B' :: rest) valid image =
      ⟨.cut node.selection next.1 (.leaf _ _), node.node next.1 next.2⟩) :
    node.selection = (peelNodeB twf treg noTwo R B (∅ ∪ atomsOfB (B' :: rest)) valid.1 valid.2.1
        (image_headB image)).selection ∧
      HEq next (buildB twf treg noTwo (R.peel (peelNodeB twf treg noTwo R B
        (∅ ∪ atomsOfB (B' :: rest)) valid.1 valid.2.1 (image_headB image)).selection)
          (B' :: rest) valid.2.2
          (image_nextB twf treg noTwo R B (B' :: rest) valid.1 valid.2.1 image)) := by
  rw [buildB_cons_cons] at spine
  exact spine_eq_readbackB node _ (nextReadableB_of_cases cases)
    (nextReadableB_of_cases (peel_node_casesB twf treg noTwo R B _ valid.1 valid.2.1
      (image_headB image))) next _ spine.symm

/-- **The node of one step of the extended build.** In the situation of
`buildB_cons_cons_readbackB`, the node is the literal `peelNodeB … B` unless
`B` is a selected `{3}` block, when it is neither kept nor `{33B}`. Every
block that is not a `{3}` block is assumed unselected (as every block of
`refinePlanB` is). -/
theorem buildB_cons_cons_nodeB (twf : T.WellFormed) (treg : T.incidence.IsRegular)
    (noTwo : T.incidence.NoTwoOvSegments) (R : FreeRemainder T)
    (B B' : BlockB T.incidence) (rest : List (BlockB T.incidence))
    (valid : RevValidB ∅ (B :: B' :: rest))
    (image : ∀ x, x ∈ atomsOfB (B :: B' :: rest) ↔ x ∈ Set.range R.atom)
    (node : PeelNodeB R.data R.wf) (cases : ActualPrefixNodeCasesB R.data R.wf node)
    (next : CoSpineBOn (R.peel node.selection).data (R.peel node.selection).wf)
    (spine : buildB twf treg noTwo R (B :: B' :: rest) valid image =
      ⟨.cut node.selection next.1 (.leaf _ _), node.node next.1 next.2⟩)
    (planSelect : B.tag ≠ .three → B.select = false) :
    (¬ (B.tag = .three ∧ B.select = true) →
      node = peelNodeB twf treg noTwo R B (∅ ∪ atomsOfB (B' :: rest)) valid.1 valid.2.1
        (image_headB image)) ∧
    (B.tag = .three → B.select = true →
      (∀ (selection : Finset R.data.incidence.Atom) (step : KeptStep R.data R.wf selection),
        node ≠ PeelNodeB.ofKept selection step) ∧
      (∀ (selection : Finset R.data.incidence.Atom)
        (leaf : TwoSidedLeaf (generalCutOutputData R.data R.wf selection false)
          (generalCutOutputData_wellFormed R.data R.wf selection false)),
        node ≠ ⟨selection, fun free next => .thirtyThreeB selection leaf free next⟩)) := by
  have peelCases : ActualPrefixNodeCasesB R.data R.wf (peelNodeB twf treg noTwo R B
      (∅ ∪ atomsOfB (B' :: rest)) valid.1 valid.2.1 (image_headB image)) :=
    peel_node_casesB twf treg noTwo R B _ valid.1 valid.2.1 (image_headB image)
  rw [buildB_cons_cons] at spine
  refine ⟨fun notSelected => ?_, fun three selected => ?_⟩
  · have unselected : B.select = false := by
      by_cases three : B.tag = .three
      · cases flag : B.select with
        | false => rfl
        | true => exact absurd ⟨three, flag⟩ notSelected
      · exact planSelect three
    obtain ⟨kept, thirtyThree⟩ := peelNodeB_kept twf treg noTwo R B _ valid.1 valid.2.1
      (image_headB image) unselected
    by_cases tag : B.tag = .thirtyThreeB
    · obtain ⟨leaf, leafEq, -⟩ := thirtyThree tag
      exact node_eq_thirtyThreeB_of_spine_peelB cases leafEq spine.symm
    · obtain ⟨selection, step, -, keptEq⟩ := kept tag
      exact node_eq_ofKept_of_spine_peelB cases keptEq spine.symm
  · obtain ⟨notKept, notThirtyThree⟩ := peelNodeB_selected_not_keptB twf treg noTwo R B _
      valid.1 valid.2.1 (image_headB image) three selected
    refine ⟨fun selection step nodeEq => ?_, fun selection leaf nodeEq => ?_⟩
    · subst nodeEq
      exact notKept selection step (node_eq_ofKept_of_spineB peelCases spine)
    · subst nodeEq
      exact notThirtyThree selection leaf (node_eq_thirtyThreeB_of_spineB peelCases spine)

private theorem buildB_peel_transportB (twf : T.WellFormed) (treg : T.incidence.IsRegular)
    (noTwo : T.incidence.NoTwoOvSegments) (R : FreeRemainder T)
    {A A' : Finset R.data.incidence.Atom} (same : A = A') (L : List (BlockB T.incidence))
    (valid : RevValidB ∅ L) (image' : ∀ x, x ∈ atomsOfB L ↔ x ∈ Set.range (R.peel A').atom)
    (S : CoSpineBOn (R.peel A).data (R.peel A).wf)
    (read : HEq S (buildB twf treg noTwo (R.peel A') L valid image')) :
    ∃ image : (∀ x, x ∈ atomsOfB L ↔ x ∈ Set.range (R.peel A).atom),
      S = buildB twf treg noTwo (R.peel A) L valid image := by
  subst same
  exact ⟨image', eq_of_heq read⟩

private theorem prefix_build_stepB (twf : T.WellFormed) (treg : T.incidence.IsRegular)
    (noTwo : T.incidence.NoTwoOvSegments)
    (R R' : FreeRemainder T) (L L' : List (BlockB T.incidence)) (B B' : BlockB T.incidence)
    (rest : List (BlockB T.incidence)) (hL : L = B :: B' :: rest) (hL' : L' = B' :: rest)
    (valid : RevValidB ∅ L) (image : ∀ x, x ∈ atomsOfB L ↔ x ∈ Set.range R.atom)
    (S : CoSpineBOn R.data R.wf) (S' : CoSpineBOn R'.data R'.wf)
    (hS : S = buildB twf treg noTwo R L valid image)
    (node : PeelNodeB R.data R.wf) (cases : ActualPrefixNodeCasesB R.data R.wf node)
    (remainderEq : R' = R.peel node.selection)
    (next : CoSpineBOn (R.peel node.selection).data (R.peel node.selection).wf)
    (hnext : HEq next S')
    (spine : S = ⟨.cut node.selection next.1 (.leaf _ _), node.node next.1 next.2⟩) :
    ∃ (valid' : RevValidB ∅ L') (image' : ∀ x, x ∈ atomsOfB L' ↔ x ∈ Set.range R'.atom),
      S' = buildB twf treg noTwo R' L' valid' image' := by
  subst hL hL' remainderEq hS
  obtain ⟨sameSelection, sameNext⟩ := buildB_cons_cons_readbackB twf treg noTwo R B B' rest
    valid image node cases next spine
  obtain ⟨image', read⟩ := buildB_peel_transportB twf treg noTwo R sameSelection (B' :: rest)
    valid.2.2 _ S' (hnext.symm.trans sameNext)
  exact ⟨valid.2.2, image', read⟩

private theorem prefix_node_genericB (twf : T.WellFormed) (treg : T.incidence.IsRegular)
    (noTwo : T.incidence.NoTwoOvSegments)
    (R : FreeRemainder T) (L : List (BlockB T.incidence)) (B B' : BlockB T.incidence)
    (rest : List (BlockB T.incidence)) (hL : L = B :: B' :: rest)
    (valid : RevValidB ∅ L) (image : ∀ x, x ∈ atomsOfB L ↔ x ∈ Set.range R.atom)
    (S : CoSpineBOn R.data R.wf) (hS : S = buildB twf treg noTwo R L valid image)
    (node : PeelNodeB R.data R.wf) (cases : ActualPrefixNodeCasesB R.data R.wf node)
    (next : CoSpineBOn (R.peel node.selection).data (R.peel node.selection).wf)
    (spine : S = ⟨.cut node.selection next.1 (.leaf _ _), node.node next.1 next.2⟩)
    (planSelect : B.tag ≠ .three → B.select = false) :
    ∃ (restAtoms : Finset T.incidence.Atom) (validB : B.Valid (Finset.univ \ restAtoms))
      (disjoint : Disjoint B.atoms restAtoms)
      (imageB : ∀ y, y ∈ B.atoms ∪ restAtoms ↔ y ∈ Set.range R.atom),
      restAtoms = atomsOfB (B' :: rest) ∧
      (¬ (B.tag = .three ∧ B.select = true) →
        node = peelNodeB twf treg noTwo R B restAtoms validB disjoint imageB) ∧
      (B.tag = .three → B.select = true →
        (∀ (selection : Finset R.data.incidence.Atom) (step : KeptStep R.data R.wf selection),
          node ≠ PeelNodeB.ofKept selection step) ∧
        (∀ (selection : Finset R.data.incidence.Atom)
          (leaf : TwoSidedLeaf (generalCutOutputData R.data R.wf selection false)
            (generalCutOutputData_wellFormed R.data R.wf selection false)),
          node ≠ ⟨selection, fun free next => .thirtyThreeB selection leaf free next⟩)) := by
  subst hL hS
  obtain ⟨peelEq, selected⟩ := buildB_cons_cons_nodeB twf treg noTwo R B B' rest valid image
    node cases next spine planSelect
  exact ⟨∅ ∪ atomsOfB (B' :: rest), valid.1, valid.2.1, image_headB image,
    Finset.empty_union _, peelEq, selected⟩

end BuildStep

/-! ## The component of a block -/

section Component

variable {M : RawIncidence}

/-- Every block of `refinePlanFromB` refines one component of the list. -/
theorem mem_refinePlanFromB (select : ℕ → Bool) :
    ∀ (i : ℕ) (mol : M.CutMolecule) (B : BlockB M), B ∈ refinePlanFromB select i mol →
      ∃ j X, mol[j]? = some X ∧ B ∈ refineComponentB (select (i + j)) (i + j) X
  | _, [], _, member => by simp [refinePlanFromB] at member
  | i, X :: rest, B, member => by
      simp only [refinePlanFromB, List.mem_append] at member
      rcases member with here | later
      · exact ⟨0, X, rfl, by simpa only [Nat.add_zero] using here⟩
      · obtain ⟨j, Y, lookup, inY⟩ := mem_refinePlanFromB select (i + 1) rest B later
        refine ⟨j + 1, Y, by simpa only [List.getElem?_cons_succ] using lookup, ?_⟩
        rw [show i + (j + 1) = i + 1 + j by omega]
        exact inY

/-- A refined block records the index of its component. -/
theorem refineComponentB_source {s : Bool} {k : ℕ} {X : M.CutComponent} {B : BlockB M}
    (member : B ∈ refineComponentB s k X) : B.source = k := by
  unfold refineComponentB at member
  split_ifs at member with two three iso pairA pairB
  · rw [List.mem_singleton] at member
    rw [member]
  · rw [List.mem_singleton] at member
    rw [member]
  · rw [List.mem_singleton] at member
    rw [member]
  · rcases List.mem_cons.mp member with first | second
    · rw [first]
    · rw [List.mem_singleton.mp second]
  · rw [List.mem_singleton] at member
    rw [member]
  · simp at member

/-- Every block of the plan refines the component at its `source` index. -/
theorem mem_refinePlanB (select : ℕ → Bool) (mol : M.CutMolecule) (B : BlockB M)
    (member : B ∈ refinePlanB select mol) :
    ∃ X, mol[B.source]? = some X ∧ B ∈ refineComponentB (select B.source) B.source X := by
  obtain ⟨j, X, lookup, inX⟩ := mem_refinePlanFromB select 0 mol B member
  have source : B.source = j := by
    rw [refineComponentB_source inX, Nat.zero_add]
  rw [source]
  exact ⟨X, lookup, by simpa only [Nat.zero_add] using inX⟩

/-- Only a `{3}` block can be selected. -/
theorem refineComponentB_select {s : Bool} {k : ℕ} {X : M.CutComponent} {B : BlockB M}
    (member : B ∈ refineComponentB s k X) (notThree : B.tag ≠ .three) : B.select = false := by
  unfold refineComponentB at member
  split_ifs at member with two three iso pairA pairB
  · rw [List.mem_singleton] at member
    rw [member]
  · rw [List.mem_singleton] at member
    rw [member] at notThree
    exact absurd rfl notThree
  · rw [List.mem_singleton] at member
    rw [member]
  · rcases List.mem_cons.mp member with first | second
    · rw [first] at notThree
      exact absurd rfl notThree
    · rw [List.mem_singleton.mp second]
  · rw [List.mem_singleton] at member
    rw [member]
  · simp at member

/-- Only `{3}` blocks of the plan are selected. -/
theorem plan_select_of_not_threeB (select : ℕ → Bool) (mol : M.CutMolecule) (B : BlockB M)
    (member : B ∈ refinePlanB select mol) (notThree : B.tag ≠ .three) : B.select = false := by
  obtain ⟨X, -, inX⟩ := mem_refinePlanB select mol B member
  exact refineComponentB_select inX notThree

/-- A `{3}` block refines a `{3}` component (with its atoms) or is the first
block of a `{33A}` component; its flag is the component's flag. -/
theorem refineComponentB_three {s : Bool} {k : ℕ} {X : M.CutComponent} {B : BlockB M}
    (member : B ∈ refineComponentB s k X) (three : B.tag = .three) :
    B.select = s ∧ ((X.IsThree ∧ B.atoms = X.atoms) ∨ (X.IsThirtyThreeA ∧ ¬ X.IsThree)) := by
  unfold refineComponentB at member
  split_ifs at member with two isThree iso pairA pairB
  · rw [List.mem_singleton] at member
    rw [member] at three
    cases three
  · rw [List.mem_singleton] at member
    rw [member]
    exact ⟨rfl, Or.inl ⟨isThree, rfl⟩⟩
  · rw [List.mem_singleton] at member
    rw [member] at three
    cases three
  · rcases List.mem_cons.mp member with first | second
    · rw [first]
      exact ⟨rfl, Or.inr ⟨pairA, isThree⟩⟩
    · rw [List.mem_singleton.mp second] at three
      cases three
  · rw [List.mem_singleton] at member
    rw [member] at three
    cases three
  · simp at member

/-- An isolated block refines a `{4}` or `{44}` component, with its atoms. -/
theorem refineComponentB_isolated {s : Bool} {k : ℕ} {X : M.CutComponent} {B : BlockB M}
    (member : B ∈ refineComponentB s k X) (isolated : B.tag = .isolated) :
    (X.IsFour ∨ X.IsFortyFour) ∧ B.atoms = X.atoms := by
  unfold refineComponentB at member
  split_ifs at member with two three iso pairA pairB
  · rw [List.mem_singleton] at member
    rw [member] at isolated
    cases isolated
  · rw [List.mem_singleton] at member
    rw [member] at isolated
    cases isolated
  · rw [List.mem_singleton] at member
    rw [member]
    exact ⟨iso, rfl⟩
  · rcases List.mem_cons.mp member with first | second
    · rw [first] at isolated
      cases isolated
    · rw [List.mem_singleton.mp second] at isolated
      cases isolated
  · rw [List.mem_singleton] at member
    rw [member] at isolated
    cases isolated
  · simp at member

/-- A `{33B}` block refines a `{33B}` component, with its atoms. -/
theorem refineComponentB_thirtyThreeB {s : Bool} {k : ℕ} {X : M.CutComponent} {B : BlockB M}
    (member : B ∈ refineComponentB s k X) (tag : B.tag = .thirtyThreeB) :
    X.IsThirtyThreeB ∧ B.atoms = X.atoms := by
  unfold refineComponentB at member
  split_ifs at member with two three iso pairA pairB
  · rw [List.mem_singleton] at member
    rw [member] at tag
    cases tag
  · rw [List.mem_singleton] at member
    rw [member] at tag
    cases tag
  · rw [List.mem_singleton] at member
    rw [member] at tag
    cases tag
  · rcases List.mem_cons.mp member with first | second
    · rw [first] at tag
      cases tag
    · rw [List.mem_singleton.mp second] at tag
      cases tag
  · rw [List.mem_singleton] at member
    rw [member]
    exact ⟨pairB, rfl⟩
  · simp at member

/-- The refined blocks of an elementary component cover exactly its atoms. -/
theorem atomsOfB_refineComponentB (s : Bool) (k : ℕ) (X : M.CutComponent)
    (elementary : X.IsElementary) : atomsOfB (refineComponentB s k X) = X.atoms := by
  unfold refineComponentB
  split_ifs with two three iso pairA pairB
  · simp [atomsOfB]
  · simp [atomsOfB]
  · simp [atomsOfB]
  · obtain ⟨_, atoms, _⟩ := thirtyThreeA_spec pairA
    simp only [atomsOfB, Finset.union_empty]
    rw [atoms]
    rfl
  · simp [atomsOfB]
  · exfalso
    rcases shape_casesB elementary with h | h | h | h | h
    · exact two h
    · exact three h
    · exact iso h
    · exact pairA h
    · exact pairB h

/-- Every elementary component of a list is covered by its refined blocks. -/
theorem subset_atomsOfB_refinePlanFromB (select : ℕ → Bool) :
    ∀ (i : ℕ) (mol : M.CutMolecule), (∀ X ∈ mol, X.IsElementary) →
      ∀ Y ∈ mol, Y.atoms ⊆ atomsOfB (refinePlanFromB select i mol)
  | _, [], _, _, member => by simp at member
  | i, X :: rest, elementary, Y, member => by
      simp only [refinePlanFromB]
      rw [atomsOfB_append]
      rcases List.mem_cons.mp member with here | later
      · subst here
        rw [atomsOfB_refineComponentB _ _ _ (elementary Y List.mem_cons_self)]
        exact Finset.subset_union_left
      · exact (subset_atomsOfB_refinePlanFromB select (i + 1) rest
          (fun Z hZ => elementary Z (List.mem_cons_of_mem _ hZ)) Y later).trans
            Finset.subset_union_right

-- adapted from the private refinePlanFrom_append in Section92ActualWordComponentFactor
-- (`refinePlanFrom` replaced by `refinePlanFromB`)
private theorem refinePlanFromB_append (select : ℕ → Bool) :
    ∀ (i : ℕ) (left right : M.CutMolecule),
      refinePlanFromB select i (left ++ right) = refinePlanFromB select i left ++
        refinePlanFromB select (i + left.length) right
  | _, [], _ => by simp only [List.nil_append, List.length_nil, Nat.add_zero, refinePlanFromB]
  | i, X :: left, right => by
      simp only [List.cons_append, refinePlanFromB]
      rw [refinePlanFromB_append select (i + 1) left right, List.append_assoc]
      have index : i + 1 + left.length = i + (X :: left).length := by
        simp only [List.length_cons]
        omega
      rw [index]

/-- **The atoms of the components before a block lie in the blocks after it
in the reversed plan.** If `B` is the `n`-th block of the reversed plan, every
atom of a component listed before `B`'s component is an atom of a block of
`plan.reverse.drop (n + 1)`. -/
theorem earlier_atoms_subset_remainingB (select : ℕ → Bool) (mol : M.CutMolecule)
    (elementary : ∀ X ∈ mol, X.IsElementary) (n : ℕ) (B : BlockB M)
    (block : (refinePlanB select mol).reverse[n]? = some B)
    (Y : M.CutComponent) (earlier : Y ∈ mol.take B.source) :
    Y.atoms ⊆ atomsOfB ((refinePlanB select mol).reverse.drop (n + 1)) := by
  set first := refinePlanFromB select 0 (mol.take B.source) with firstDef
  set second := refinePlanFromB select (0 + (mol.take B.source).length) (mol.drop B.source)
    with secondDef
  have split : refinePlanB select mol = first ++ second := by
    unfold refinePlanB
    conv_lhs => rw [← List.take_append_drop B.source mol]
    exact refinePlanFromB_append select 0 _ _
  have firstSources : ∀ B' ∈ first, B'.source < B.source := by
    intro B' member
    obtain ⟨X, lookup, -, -⟩ := source_of_mem_refinePlanFromB select 0 (mol.take B.source) B'
      member
    rw [Nat.sub_zero] at lookup
    obtain ⟨bound, -⟩ := List.getElem?_eq_some_iff.mp lookup
    rw [List.length_take] at bound
    omega
  have reversed : (refinePlanB select mol).reverse = second.reverse ++ first.reverse := by
    rw [split, List.reverse_append]
  have below : n + 1 ≤ second.reverse.length := by
    by_contra above
    have late : second.reverse.length ≤ n := by omega
    rw [reversed, List.getElem?_append_right late] at block
    have member : B ∈ first := List.mem_reverse.mp (List.mem_of_getElem? block)
    exact absurd (firstSources B member) (lt_irrefl _)
  rw [reversed, List.drop_append_of_le_length below, atomsOfB_append, atomsOfB_reverse]
  refine (subset_atomsOfB_refinePlanFromB select 0 (mol.take B.source)
    (fun X hX => elementary X (List.mem_of_mem_take hX)) Y earlier).trans ?_
  exact Finset.subset_union_right

end Component

/-! ## The actual extended prefix walks the reversed plan -/

section Prefix

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **The prefix spine at `n` is the extended build of the remaining reversed
plan** from the prefix remainder, whose atoms are exactly the atoms of the
remaining blocks. -/
def PrefixBuildB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (n : ℕ) :
    Prop :=
  ∃ (valid : RevValidB ∅ ((refinePlanB select (outputMolecule output.word leaf)).reverse.drop n))
    (image : ∀ x, x ∈ atomsOfB
        ((refinePlanB select (outputMolecule output.word leaf)).reverse.drop n) ↔
      x ∈ Set.range (actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom),
    actualBuildPrefixSpineB output leaf select noTwo n =
      buildB (output.word.trace leaf.1).target_wellFormed
        ((output.word.target leaf.1).incidence.isRegular_of_isFull (targetFullCore output leaf))
        (output_target_noTwoCore output leaf noTwo)
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n) _ valid image

/-- At index zero the prefix spine is the extended build of the whole reversed
plan from the root. -/
theorem prefixBuildB_zero (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    PrefixBuildB output leaf select noTwo 0 := by
  have chronology := chronoValidB_refinePlan_run
    (output.word.trace leaf.1).target_wellFormed.linePathWellFormed
    (output.word.trace leaf.1).target_wellFormed.parentAcyclic
    ((output.word.target leaf.1).incidence.isRegular_of_isFull (targetFullCore output leaf))
    select leaf.2 Set.univ (output.legal leaf) (output_shapesBCore output leaf)
  exact ⟨revValidB_reverse_of_chronoValidB ∅ _ chronology.1,
    image_rootB (output.word.trace leaf.1).target_wellFormed (targetFullCore output leaf)
      chronology.2,
    (actual_build_prefix_zeroB output leaf select noTwo).1⟩

/-- One step of the actual extended prefix peels the next block of the
reversed plan. -/
theorem prefixBuildB_succ (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (n : ℕ)
    (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (current : PrefixBuildB output leaf select noTwo n) :
    PrefixBuildB output leaf select noTwo (n + 1) := by
  obtain ⟨valid, image, spine⟩ := current
  obtain ⟨node, remainderEq, cases, spineEq, -⟩ :=
    actual_build_prefix_headB output leaf select noTwo n more
  have below : n < (refinePlanB select (outputMolecule output.word leaf)).reverse.length := by
    rw [List.length_reverse]
    omega
  have below' :
      n + 1 < (refinePlanB select (outputMolecule output.word leaf)).reverse.length := by
    rw [List.length_reverse]
    omega
  exact prefix_build_stepB _ _ _ _ _ _ _ _ _ _
    ((List.drop_eq_getElem_cons below).trans
      (congrArg (List.cons _) (List.drop_eq_getElem_cons below')))
    (List.drop_eq_getElem_cons below') valid image _ _ spine node cases remainderEq _
    (eq_mp_heqB _ _) spineEq

/-- **At every index of the actual extended prefix the spine is the extended
build of the remaining reversed plan.** -/
theorem prefixBuildB_of_lt (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    ∀ n, n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0 →
      PrefixBuildB output leaf select noTwo n
  | 0, _ => prefixBuildB_zero output leaf select noTwo
  | n + 1, bound => prefixBuildB_succ output leaf select noTwo n (by omega)
      (prefixBuildB_of_lt output leaf select noTwo n (Or.inl (by omega)))

/-- **The actual node at `n` is the literal peel node of the `n`-th block of
the reversed plan.** With all earlier blocks `rest` (the blocks after it in
the reversed plan) kept free, the actual node `actualPrefixNodeB … n more` is
`peelNodeB … B rest …`, unless `B` is a selected `{3}` block; a selected `{3}`
block is peeled by a node that is neither kept nor `{33B}`. -/
theorem actual_prefix_node_peelB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (n : ℕ)
    (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (B : BlockB (output.word.target leaf.1).incidence)
    (block : (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B) :
    ∃ (rest : Finset (output.word.target leaf.1).incidence.Atom)
      (valid : B.Valid (Finset.univ \ rest)) (disjoint : Disjoint B.atoms rest)
      (image : ∀ y, y ∈ B.atoms ∪ rest ↔
        y ∈ Set.range (actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom),
      rest = atomsOfB
          ((refinePlanB select (outputMolecule output.word leaf)).reverse.drop (n + 1)) ∧
        (¬ (B.tag = .three ∧ B.select = true) →
          actualPrefixNodeB output leaf select noTwo n more =
            peelNodeB (output.word.trace leaf.1).target_wellFormed
              ((output.word.target leaf.1).incidence.isRegular_of_isFull
                (targetFullCore output leaf))
              (output_target_noTwoCore output leaf noTwo)
              (actualBuildPrefixFreeRemainderB output leaf select noTwo n) B rest valid disjoint
              image) ∧
        (B.tag = .three → B.select = true →
          (∀ (selection : Finset
              (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Atom)
            (step : KeptStep (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
              (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf selection),
            actualPrefixNodeB output leaf select noTwo n more ≠ PeelNodeB.ofKept selection step) ∧
          (∀ (selection : Finset
              (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Atom)
            (leaf33 : TwoSidedLeaf (generalCutOutputData
                (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
                (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf selection false)
              (generalCutOutputData_wellFormed
                (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
                (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf selection false)),
            actualPrefixNodeB output leaf select noTwo n more ≠
              ⟨selection, fun free next => .thirtyThreeB selection leaf33 free next⟩)) := by
  obtain ⟨valid, image, spine⟩ := prefixBuildB_of_lt output leaf select noTwo n
    (Or.inl (by omega))
  have exposed := actual_build_prefix_headB output leaf select noTwo n more
  obtain ⟨remainderEq, cases, spineEq, -⟩ := Classical.choose_spec exposed
  have below : n < (refinePlanB select (outputMolecule output.word leaf)).reverse.length := by
    rw [List.length_reverse]
    omega
  have below' :
      n + 1 < (refinePlanB select (outputMolecule output.word leaf)).reverse.length := by
    rw [List.length_reverse]
    omega
  have blockEq : (refinePlanB select (outputMolecule output.word leaf)).reverse[n] = B := by
    rw [List.getElem?_eq_getElem below] at block
    exact Option.some.inj block
  have listEq : (refinePlanB select (outputMolecule output.word leaf)).reverse.drop n =
      B :: (refinePlanB select (outputMolecule output.word leaf)).reverse[n + 1] ::
        (refinePlanB select (outputMolecule output.word leaf)).reverse.drop (n + 2) := by
    rw [List.drop_eq_getElem_cons below, blockEq, List.drop_eq_getElem_cons below']
  have listEq' : (refinePlanB select (outputMolecule output.word leaf)).reverse.drop (n + 1) =
      (refinePlanB select (outputMolecule output.word leaf)).reverse[n + 1] ::
        (refinePlanB select (outputMolecule output.word leaf)).reverse.drop (n + 2) :=
    List.drop_eq_getElem_cons below'
  have planSelect : B.tag ≠ .three → B.select = false :=
    plan_select_of_not_threeB select _ B (List.mem_reverse.mp (List.mem_of_getElem? block))
  obtain ⟨rest, validB, disjoint, imageB, restEq, peelEq, selected⟩ := prefix_node_genericB _ _ _
    _ _ B _ _ listEq valid image _ spine (Classical.choose exposed) cases _ spineEq planSelect
  exact ⟨rest, validB, disjoint, imageB, restEq.trans (congrArg atomsOfB listEq'.symm), peelEq,
    selected⟩

/-- Every block of the reversed plan at a node index is a block of the plan. -/
theorem mem_plan_of_reverse_getElem? {M : RawIncidence} (plan : List (BlockB M)) (n : ℕ)
    (B : BlockB M) (block : plan.reverse[n]? = some B) : B ∈ plan :=
  List.mem_reverse.mp (List.mem_of_getElem? block)

/-- **A `{2}` block is peeled by a kept `{2}` leaf.** -/
theorem actual_prefix_node_twoB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (n : ℕ)
    (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (B : BlockB (output.word.target leaf.1).incidence)
    (block : (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B)
    (two : B.tag = .two) :
    ∃ (selection : Finset
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Atom)
      (step : KeptStep (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf selection),
      keptTagB step = .two ∧
        actualPrefixNodeB output leaf select noTwo n more = PeelNodeB.ofKept selection step := by
  obtain ⟨rest, valid, disjoint, image, -, peelEq, -⟩ :=
    actual_prefix_node_peelB output leaf select noTwo n more B block
  have notThree : B.tag ≠ .three := by rw [two]; decide
  have unselected : B.select = false := plan_select_of_not_threeB select _ B
    (mem_plan_of_reverse_getElem? _ n B block) notThree
  obtain ⟨kept, -⟩ := peelNodeB_kept (output.word.trace leaf.1).target_wellFormed
    ((output.word.target leaf.1).incidence.isRegular_of_isFull (targetFullCore output leaf))
    (output_target_noTwoCore output leaf noTwo)
    (actualBuildPrefixFreeRemainderB output leaf select noTwo n) B rest valid disjoint image unselected
  obtain ⟨selection, step, tagEq, keptEq⟩ := kept (by rw [two]; decide)
  exact ⟨selection, step, tagEq.trans two,
    (peelEq (fun h => notThree h.1)).trans keptEq⟩

/-- **An unselected `{3}` block is peeled by a kept `{3}` node at the site of
the block's atom.** -/
theorem actual_prefix_node_threeB (output : PerLeafCore constants input)
    (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (n : ℕ)
    (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (B : BlockB (output.word.target leaf.1).incidence)
    (block : (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B)
    (three : B.tag = .three) (unselected : B.select = false) :
    ∃ site : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Atom,
      KeptThreeNodeAt (actualPrefixNodeB output leaf select noTwo n more) site ∧
        B.atoms = {(actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom site} := by
  obtain ⟨rest, valid, disjoint, image, -, peelEq, -⟩ :=
    actual_prefix_node_peelB output leaf select noTwo n more B block
  have nodeEq := peelEq (fun h => by rw [unselected] at h; exact Bool.false_ne_true h.2)
  obtain ⟨kept, -⟩ := peelNodeB_kept (output.word.trace leaf.1).target_wellFormed
    ((output.word.target leaf.1).incidence.isRegular_of_isFull (targetFullCore output leaf))
    (output_target_noTwoCore output leaf noTwo)
    (actualBuildPrefixFreeRemainderB output leaf select noTwo n) B rest valid disjoint image unselected
  obtain ⟨selection, step, tagEq, keptEq⟩ := kept (by rw [three]; decide)
  have selectionEq := peelNodeB_selection (output.word.trace leaf.1).target_wellFormed
    ((output.word.target leaf.1).incidence.isRegular_of_isFull (targetFullCore output leaf))
    (output_target_noTwoCore output leaf noTwo)
    (actualBuildPrefixFreeRemainderB output leaf select noTwo n) B rest valid disjoint image
  have siteExists : ∃ site, KeptThreeNodeAt (actualPrefixNodeB output leaf select noTwo n more)
      site := by
    rw [nodeEq, keptEq]
    rw [three] at tagEq
    cases step with
    | normalThree deletion shape => exact ⟨_, KeptThreeNodeAt.of_normalThree rfl⟩
    | normalC site kind shape geometry => exact ⟨_, KeptThreeNodeAt.of_normalC rfl⟩
    | sameSideTwo deletion shape sameSide => cases tagEq
    | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed =>
        cases tagEq
    | twoC site kind shape side sideShape => cases tagEq
    | isolated selected unaffected => cases tagEq
  obtain ⟨site, keptAt⟩ := siteExists
  refine ⟨site, keptAt, ?_⟩
  have erased := keptAt.selection_eq
  rw [nodeEq, selectionEq] at erased
  -- `erased : filter (atom ∉ B.atoms) = univ.erase site`
  have threeValid := valid
  unfold BlockB.Valid at threeValid
  rw [three] at threeValid
  obtain ⟨x, atomsEq, -⟩ := threeValid
  have siteIn : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom site ∈
      B.atoms := by
    by_contra outside
    have member : site ∈ Finset.univ.filter (fun a =>
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom a ∉ B.atoms) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact outside
    rw [erased] at member
    exact (Finset.mem_erase.mp member).1 rfl
  rw [atomsEq, Finset.mem_singleton] at siteIn
  rw [atomsEq, siteIn]

/-- **A selected `{3}` block is peeled by a node that is neither kept nor
`{33B}`.** -/
theorem actual_prefix_node_selectedB (output : PerLeafCore constants input)
    (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (n : ℕ)
    (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (B : BlockB (output.word.target leaf.1).incidence)
    (block : (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B)
    (three : B.tag = .three) (selected : B.select = true) :
    (∀ (selection : Finset
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Atom)
      (step : KeptStep (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf selection),
      actualPrefixNodeB output leaf select noTwo n more ≠ PeelNodeB.ofKept selection step) ∧
    (∀ (selection : Finset
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Atom)
      (leaf33 : TwoSidedLeaf (generalCutOutputData
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf selection false)
        (generalCutOutputData_wellFormed
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf selection false)),
      actualPrefixNodeB output leaf select noTwo n more ≠
        ⟨selection, fun free next => .thirtyThreeB selection leaf33 free next⟩) := by
  obtain ⟨-, -, -, -, -, -, selectedNode⟩ :=
    actual_prefix_node_peelB output leaf select noTwo n more B block
  exact selectedNode three selected

/-- **An isolated block is peeled by the kept isolated step of the
complement of the block**; its piece has exactly the block's atoms. -/
theorem actual_prefix_node_isolatedB (output : PerLeafCore constants input)
    (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (n : ℕ)
    (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (B : BlockB (output.word.target leaf.1).incidence)
    (block : (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B)
    (isolated : B.tag = .isolated) :
    ∃ unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf.linePathWellFormed
        (Finset.univ.filter (fun a =>
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom a ∉ B.atoms))),
      actualPrefixNodeB output leaf select noTwo n more =
          PeelNodeB.ofKept _ (.isolated _ unaffected) ∧
        ((Finset.univ : Finset (generalCutOutputData
            (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf
            (Finset.univ.filter (fun a =>
              (actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom a ∉ B.atoms))
            false).incidence.Atom).map
          (ActualProfileCutTree.P818.outputAtomEmbedding
            (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf
            (Finset.univ.filter (fun a =>
              (actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom a ∉ B.atoms))
            false)).map (actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom =
          B.atoms := by
  obtain ⟨rest, valid, disjoint, image, -, peelEq, -⟩ :=
    actual_prefix_node_peelB output leaf select noTwo n more B block
  have notThree : B.tag ≠ .three := by rw [isolated]; decide
  have unselected : B.select = false := plan_select_of_not_threeB select _ B
    (mem_plan_of_reverse_getElem? _ n B block) notThree
  have nodeEq := peelEq (fun h => notThree h.1)
  obtain ⟨kept, -⟩ := peelNodeB_kept (output.word.trace leaf.1).target_wellFormed
    ((output.word.target leaf.1).incidence.isRegular_of_isFull (targetFullCore output leaf))
    (output_target_noTwoCore output leaf noTwo)
    (actualBuildPrefixFreeRemainderB output leaf select noTwo n) B rest valid disjoint image unselected
  obtain ⟨selection, step, tagEq, keptEq⟩ := kept (by rw [isolated]; decide)
  have selectionEq := peelNodeB_selection (output.word.trace leaf.1).target_wellFormed
    ((output.word.target leaf.1).incidence.isRegular_of_isFull (targetFullCore output leaf))
    (output_target_noTwoCore output leaf noTwo)
    (actualBuildPrefixFreeRemainderB output leaf select noTwo n) B rest valid disjoint image
  rw [keptEq] at selectionEq
  rw [isolated] at tagEq
  cases step with
  | normalThree deletion shape => cases tagEq
  | sameSideTwo deletion shape sameSide => cases tagEq
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed =>
      cases tagEq
  | normalC site kind shape geometry => cases tagEq
  | twoC site kind shape side sideShape => cases tagEq
  | isolated _ unaffected =>
      change selection = _ at selectionEq
      subst selectionEq
      exact ⟨unaffected, nodeEq.trans keptEq, fixedLeaf_atoms _ B.atoms
        (fun x hx => (image x).mp (Finset.mem_union_left _ hx))⟩

/-- **A `{33B}` block is peeled by the `{33B}` node of the complement of the
block**; its fixed leaf has exactly the block's atoms. -/
theorem actual_prefix_node_thirtyThreeBB (output : PerLeafCore constants input)
    (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (n : ℕ)
    (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (B : BlockB (output.word.target leaf.1).incidence)
    (block : (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B)
    (tag : B.tag = .thirtyThreeB) :
    ∃ leaf33 : TwoSidedLeaf (generalCutOutputData
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf
        (Finset.univ.filter (fun a =>
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom a ∉ B.atoms)) false)
      (generalCutOutputData_wellFormed
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf
        (Finset.univ.filter (fun a =>
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom a ∉ B.atoms)) false),
      actualPrefixNodeB output leaf select noTwo n more =
        ⟨_, fun free next => .thirtyThreeB _ leaf33 free next⟩ := by
  obtain ⟨rest, valid, disjoint, image, -, peelEq, -⟩ :=
    actual_prefix_node_peelB output leaf select noTwo n more B block
  have notThree : B.tag ≠ .three := by rw [tag]; decide
  have unselected : B.select = false := plan_select_of_not_threeB select _ B
    (mem_plan_of_reverse_getElem? _ n B block) notThree
  obtain ⟨-, thirtyThree⟩ := peelNodeB_kept (output.word.trace leaf.1).target_wellFormed
    ((output.word.target leaf.1).incidence.isRegular_of_isFull (targetFullCore output leaf))
    (output_target_noTwoCore output leaf noTwo)
    (actualBuildPrefixFreeRemainderB output leaf select noTwo n) B rest valid disjoint image unselected
  obtain ⟨leaf33, leafEq, -⟩ := thirtyThree tag
  exact ⟨leaf33, (peelEq (fun h => notThree h.1)).trans leafEq⟩

/-- **The atoms still free after the node.** If `B` is the `n`-th block of the
reversed plan, every atom of a component listed before `B`'s component is,
after the node, an atom of the free output of any selection that erases a site
of `B`. -/
theorem earlier_atom_free_after_nodeB (output : PerLeafCore constants input)
    (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (n : ℕ)
    (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (B : BlockB (output.word.target leaf.1).incidence)
    (block : (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B)
    (site : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Atom)
    (siteIn : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom site ∈ B.atoms)
    (Y : (output.word.target leaf.1).incidence.CutComponent)
    (earlier : Y ∈ (outputMolecule output.word leaf).take B.source)
    (x : (output.word.target leaf.1).incidence.Atom) (xIn : x ∈ Y.atoms) :
    ∃ a : ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).peel
        (Finset.univ.erase site)).data.incidence.Atom,
      ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).peel
        (Finset.univ.erase site)).atom a = x := by
  obtain ⟨rest, -, disjoint, image, restEq, -, -⟩ :=
    actual_prefix_node_peelB output leaf select noTwo n more B block
  have remaining : x ∈ rest := by
    rw [restEq]
    exact earlier_atoms_subset_remainingB select (outputMolecule output.word leaf)
      (output_elementaryCore output leaf) n B block Y earlier xIn
  obtain ⟨b, hb⟩ := (image x).mp (Finset.mem_union_right _ remaining)
  have notSite : b ≠ site := by
    intro same
    subst same
    exact Finset.disjoint_left.mp disjoint siteIn (hb ▸ remaining)
  exact (FreeRemainder.mem_range_peel_atom _ _ x).mpr ⟨b, Finset.mem_erase.mpr
    ⟨notSite, Finset.mem_univ _⟩, hb⟩

/-- The component of a block of the plan, with the block in its refinement. -/
theorem block_componentB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (n : ℕ) (B : BlockB (output.word.target leaf.1).incidence)
    (block : (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B)
    (X : (output.word.target leaf.1).incidence.CutComponent)
    (lookup : (outputMolecule output.word leaf)[B.source]? = some X) :
    B ∈ refineComponentB (select B.source) B.source X := by
  obtain ⟨X', lookup', inX'⟩ := mem_refinePlanB select (outputMolecule output.word leaf) B
    (mem_plan_of_reverse_getElem? _ n B block)
  have same : X' = X := Option.some.inj (lookup'.symm.trans lookup)
  subst same
  exact inX'

end Prefix

end

end Boltzmann.Estimates.Section92ActualPrefixBlockReaderB
