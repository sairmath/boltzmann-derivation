module

public import Boltzmann.Molecule.ActualForestPathConvexity

/-!
# Actual rooted blocks in an oriented forest

Locked arXiv:2408.07818v3, printed92--93, Proposition9.8 proof part2,
Figure17. In a connected surviving carrier, the descendants of a chosen
atom form a rooted connected block with at most one parent INSIDE that
block. The ancestor block satisfies the dual one-child statement.

The existing `descendantsIn` and `ancestorsIn` keep the original atom
identities. C1673 identifies these global-intersection carriers with
directed paths whose every intermediate atom survives. Those paths give
connectedness. If two distinct parents in a rooted descendant block led
to the same child, their directed root paths would bypass the first
parent-child edge, contradicting the actual forest's bridge property.
The dual proof reverses the relation only, not the molecule or its data.

The inputs are actual Parent acyclicity, literal `NoBondCycle`, induced
connectedness of the surviving set, and membership of its chosen root.
No C-kind, fixed-side boundary, global one-parent/one-child, or block-cover
assumption is added. No binary valence is assumed: the result remains
valid for unary branches and any finite child count. Isolated empty ends
are unchanged and do not enter an atom carrier. This is not a construction
of the complete alternating partition or an analytic source estimate.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

universe u

namespace Boltzmann.Molecule.ActualForestRootedBlocks

private theorem reachable_delete_edge_of_oriented_chain
    {V : Type u} (G : SimpleGraph V) (relation : V → V → Prop)
    (adjacent : ∀ {first last}, relation first last → G.Adj first last)
    (blocked other : V) {first last : V}
    (chain : Relation.ReflTransGen relation first last)
    (avoids : ¬ Relation.ReflTransGen relation blocked last) :
    (G.deleteEdges {s(other, blocked)}).Reachable first last := by
  induction chain using Relation.ReflTransGen.head_induction_on with
  | refl => exact SimpleGraph.Reachable.refl _
  | @head first next step suffix inductionHypothesis =>
      have notDeleted : s(first, next) ∉ ({s(other, blocked)} : Set (Sym2 V)) := by
        simp only [Set.mem_singleton_iff]
        intro equal
        rcases Sym2.eq_iff.mp equal with equal | equal
        · exact avoids (equal.2 ▸ suffix)
        · exact avoids (equal.1 ▸ Relation.ReflTransGen.head step suffix)
      exact (SimpleGraph.deleteEdges_adj.mpr ⟨adjacent step, notDeleted⟩).reachable.trans
        inductionHypothesis

private theorem parent_unique_of_common_oriented_root
    {V : Type u} (G : SimpleGraph V) (relation : V → V → Prop)
    (acyclic : ∀ vertex, ¬ Relation.TransGen relation vertex vertex)
    (adjacent : ∀ {first last}, relation first last → G.Adj first last)
    (forest : G.IsAcyclic) {root child first second : V}
    (firstPath : Relation.ReflTransGen relation root first)
    (secondPath : Relation.ReflTransGen relation root second)
    (firstParent : relation first child) (secondParent : relation second child) :
    first = second := by
  by_contra different
  have avoidsFirst : ¬ Relation.ReflTransGen relation child first := by
    intro back
    exact acyclic child (Relation.TransGen.tail' back firstParent)
  have avoidsSecond : ¬ Relation.ReflTransGen relation child second := by
    intro back
    exact acyclic child (Relation.TransGen.tail' back secondParent)
  have firstWalk := reachable_delete_edge_of_oriented_chain
    G relation adjacent child first firstPath avoidsFirst
  have secondWalk := reachable_delete_edge_of_oriented_chain
    G relation adjacent child first secondPath avoidsSecond
  have notDeleted : s(second, child) ∉ ({s(first, child)} : Set (Sym2 V)) := by
    simp only [Set.mem_singleton_iff]
    intro equal
    rcases Sym2.eq_iff.mp equal with equal | equal
    · exact different equal.1.symm
    · exact (adjacent firstParent).ne equal.2.symm
  have bridge := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp forest
    (adjacent firstParent)
  exact bridge ((firstWalk.symm.trans secondWalk).trans
    (SimpleGraph.deleteEdges_adj.mpr ⟨adjacent secondParent, notDeleted⟩).reachable)

/-- The actual surviving descendants form a nonempty connected block.
Uniqueness is asserted only for parents WITHIN this block, not for the
original molecule's unrestricted parent relation. -/
theorem descendantsIn_nonempty_preconnected_oneParent
    (M : RawIncidence) (acyclic : M.ParentAcyclic) (forest : M.NoBondCycle)
    (carrier : Finset M.Atom)
    (connected : (M.bondSimpleGraph carrier).Preconnected)
    (root : M.Atom) (rootMember : root ∈ carrier) :
    (M.descendantsIn carrier root).Nonempty ∧
      (M.bondSimpleGraph (M.descendantsIn carrier root)).Preconnected ∧
      ∀ {child first second : M.AtomIn (M.descendantsIn carrier root)},
        M.Parent first.1 child.1 → M.Parent second.1 child.1 → first = second := by
  let block := M.descendantsIn carrier root
  let rootInCarrier : M.AtomIn carrier := ⟨root, rootMember⟩
  have rootInBlock : root ∈ block := M.mem_descendantsIn_self rootMember
  have inside (atom : M.AtomIn carrier)
      (chain : Relation.ReflTransGen
        (fun x y : M.AtomIn carrier => M.Parent x.1 y.1) rootInCarrier atom) :
      atom.1 ∈ block :=
    (ActualForestPathConvexity.mem_descendantsIn_iff_restricted_parent
      M acyclic forest carrier connected rootInCarrier atom).mpr chain
  have rootPath {atom : M.AtomIn carrier}
      (chain : Relation.ReflTransGen
        (fun x y : M.AtomIn carrier => M.Parent x.1 y.1) rootInCarrier atom) :
      M.SameBondComponentWithin block ⟨root, rootInBlock⟩
        ⟨atom.1, inside atom chain⟩ := by
    induction chain with
    | refl => exact Relation.EqvGen.refl _
    | @tail before atom _ step inductionHypothesis =>
        exact Relation.EqvGen.trans _ _ _ inductionHypothesis
          (Relation.EqvGen.rel _ _ (Or.inl step))
  refine ⟨⟨root, rootInBlock⟩, ?_, ?_⟩
  · intro first second
    let firstInCarrier : M.AtomIn carrier :=
      ⟨first.1, M.descendantsIn_subset carrier root first.2⟩
    let secondInCarrier : M.AtomIn carrier :=
      ⟨second.1, M.descendantsIn_subset carrier root second.2⟩
    have firstPath := rootPath
      ((ActualForestPathConvexity.mem_descendantsIn_iff_restricted_parent
        M acyclic forest carrier connected rootInCarrier firstInCarrier).mp first.2)
    have secondPath := rootPath
      ((ActualForestPathConvexity.mem_descendantsIn_iff_restricted_parent
        M acyclic forest carrier connected rootInCarrier secondInCarrier).mp second.2)
    exact (M.bondSimpleGraph_reachable_iff block first second).mpr
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ firstPath) secondPath)
  · intro child first second firstParent secondParent
    have adjacent : ∀ {a b : M.Atom}, M.Parent a b → M.bondGraph.Adj a b := by
      intro a b parent
      obtain ⟨edge, via⟩ := parent
      exact (M.bondGraph_adj_iff a b).mpr
        ⟨acyclic.parent_ne ⟨edge, via⟩, edge, Or.inl via⟩
    apply Subtype.ext
    exact parent_unique_of_common_oriented_root M.bondGraph M.Parent acyclic adjacent forest.1
      ((M.toy_mem_descendantsIn_iff carrier root first.1).mp first.2).2
      ((M.toy_mem_descendantsIn_iff carrier root second.1).mp second.2).2
      firstParent secondParent

/-- The actual surviving ancestors give the dual rooted block, with at
most one child within that block and the original edge orientations kept. -/
theorem ancestorsIn_nonempty_preconnected_oneChild
    (M : RawIncidence) (acyclic : M.ParentAcyclic) (forest : M.NoBondCycle)
    (carrier : Finset M.Atom)
    (connected : (M.bondSimpleGraph carrier).Preconnected)
    (root : M.Atom) (rootMember : root ∈ carrier) :
    (M.ancestorsIn carrier root).Nonempty ∧
      (M.bondSimpleGraph (M.ancestorsIn carrier root)).Preconnected ∧
      ∀ {parent first second : M.AtomIn (M.ancestorsIn carrier root)},
        M.Parent parent.1 first.1 → M.Parent parent.1 second.1 → first = second := by
  let block := M.ancestorsIn carrier root
  let rootInCarrier : M.AtomIn carrier := ⟨root, rootMember⟩
  have rootInBlock : root ∈ block := M.mem_ancestorsIn_self rootMember
  have inside (atom : M.AtomIn carrier)
      (chain : Relation.ReflTransGen
        (fun x y : M.AtomIn carrier => M.Parent x.1 y.1) atom rootInCarrier) :
      atom.1 ∈ block :=
    (ActualForestPathConvexity.mem_ancestorsIn_iff_restricted_parent
      M acyclic forest carrier connected rootInCarrier atom).mpr chain
  have rootPath {atom : M.AtomIn carrier}
      (chain : Relation.ReflTransGen
        (fun x y : M.AtomIn carrier => M.Parent x.1 y.1) atom rootInCarrier) :
      M.SameBondComponentWithin block ⟨atom.1, inside atom chain⟩
        ⟨root, rootInBlock⟩ := by
    induction chain using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.EqvGen.refl _
    | @head atom next step suffix inductionHypothesis =>
        exact Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.rel _ _ (Or.inl step)) inductionHypothesis
  have restricted (atom : M.AtomIn block) :
      Relation.ReflTransGen
        (fun x y : M.AtomIn carrier => M.Parent x.1 y.1)
        ⟨atom.1, M.ancestorsIn_subset carrier root atom.2⟩ rootInCarrier :=
    (ActualForestPathConvexity.mem_ancestorsIn_iff_restricted_parent
      M acyclic forest carrier connected rootInCarrier
        ⟨atom.1, M.ancestorsIn_subset carrier root atom.2⟩).mp atom.2
  refine ⟨⟨root, rootInBlock⟩, ?_, ?_⟩
  · intro first second
    exact (M.bondSimpleGraph_reachable_iff block first second).mpr
      (Relation.EqvGen.trans _ _ _ (rootPath (restricted first))
        (Relation.EqvGen.symm _ _ (rootPath (restricted second))))
  · intro parent first second firstChild secondChild
    have reverseAcyclic : ∀ atom, ¬ Relation.TransGen (Function.swap M.Parent) atom atom := by
      intro atom cycle
      exact acyclic atom (Relation.transGen_swap.mp cycle)
    have reverseAdjacent : ∀ {a b : M.Atom},
        Function.swap M.Parent a b → M.bondGraph.Adj a b := by
      intro a b child
      obtain ⟨edge, via⟩ := child
      exact ((M.bondGraph_adj_iff b a).mpr
        ⟨acyclic.parent_ne ⟨edge, via⟩, edge, Or.inl via⟩).symm
    have firstPath : Relation.ReflTransGen (Function.swap M.Parent) root first.1 :=
      Relation.reflTransGen_swap.mpr
        ((restricted first).lift Subtype.val (fun _ _ relation => relation))
    have secondPath : Relation.ReflTransGen (Function.swap M.Parent) root second.1 :=
      Relation.reflTransGen_swap.mpr
        ((restricted second).lift Subtype.val (fun _ _ relation => relation))
    apply Subtype.ext
    exact parent_unique_of_common_oriented_root M.bondGraph (Function.swap M.Parent)
      reverseAcyclic reverseAdjacent forest.1 firstPath secondPath firstChild secondChild

end Boltzmann.Molecule.ActualForestRootedBlocks
