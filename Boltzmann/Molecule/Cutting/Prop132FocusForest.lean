module

public import Boltzmann.Molecule.Cutting.Prop132UpperAnchor
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoBoundaryGraph

/-!
# The original upper forest on a frozen 2CONNUP focus

Only live source paths define the focus. No-reverse geometry keeps each
such path in the original upper carrier. Its actual induced forest then
leaves at most one parent bond into a child from the same rooted focus.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

universe u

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

private theorem live_chain_within_upper
    {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {a b : M.Atom} (chain : Relation.ReflTransGen (M.proposition1218LiveParent U.state) a b) :
    ∀ (ha : a ∈ U.upper) (hb : b ∈ U.upper),
      Relation.ReflTransGen (fun x y : M.AtomIn U.upper => M.Parent x.1 y.1) ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction chain with
  | refl => intro ha hb; exact Relation.ReflTransGen.refl
  | @tail c b chain step ih =>
      intro ha hb
      have cState := (M.p1218_mem_of_liveParent step).1
      have cParts : c ∈ U.upper ∪ U.lower := U.union_eq.symm ▸ cState
      have cUpper := (Finset.mem_union.mp cParts).resolve_right
        (fun lower => noReverse c lower b hb (M.p1218_parent_of_liveParent step))
      exact (ih ha cUpper).tail (M.p1218_parent_of_liveParent step)

/-- Two parents from one original frozen focus have the same bond into
an upper child. Root paths use live source bonds; the original upper
forest and no-two-segments property supply the uniqueness internally. -/
theorem p132_focus_parent_bond_unique
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (noTwo : M.NoTwoOvSegments) (hbond : M.BondOrientationWellFormed)
    {U : M.proposition1217UD} (forest : M.IsForestIn hbond U.upper)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {n p b c : M.Atom} (anchor : n ∈ U.upper) (child : p ∈ U.upper)
    (bFocus : b ∈ M.proposition132UpperFocus U n)
    (cFocus : c ∈ M.proposition132UpperFocus U n)
    {e f : M.Edge} (he : M.ParentVia e b p) (hf : M.ParentVia f c p) : e = f := by
  classical
  obtain ⟨bUpper, bLive⟩ := Finset.mem_inter.mp bFocus
  obtain ⟨cUpper, cLive⟩ := Finset.mem_inter.mp cFocus
  have bPath := live_chain_within_upper noReverse (Finset.mem_filter.mp bLive).2 anchor bUpper
  have cPath := live_chain_within_upper noReverse (Finset.mem_filter.mp cLive).2 anchor cUpper
  have noCycle : ∀ atom : M.AtomIn U.upper,
      ¬ Relation.TransGen (fun x y : M.AtomIn U.upper => M.Parent x.1 y.1) atom atom := by
    intro atom cycle
    exact acyclic atom.1 (cycle.lift Subtype.val (fun _ _ parent => parent))
  have adjacent : ∀ {x y : M.AtomIn U.upper}, M.Parent x.1 y.1 →
      (M.bondSimpleGraph U.upper).Adj x y := by
    intro x y parent
    exact (M.bondSimpleGraph_adj U.upper x y).mpr
      ⟨fun equal => acyclic.parent_ne parent (congrArg Subtype.val equal), Or.inl parent⟩
  have equal : b = c := congrArg Subtype.val
    (parent_unique_of_common_oriented_root (M.bondSimpleGraph U.upper)
      (fun x y : M.AtomIn U.upper => M.Parent x.1 y.1) noCycle adjacent
      (M.p1218_bondSimpleGraph_isAcyclic_of_isForestIn hbond U.upper forest)
      (root := ⟨n, anchor⟩) (child := ⟨p, child⟩)
      (first := ⟨b, bUpper⟩) (second := ⟨c, cUpper⟩) bPath cPath ⟨e, he⟩ ⟨f, hf⟩)
  subst c
  have different : b ≠ p := acyclic.parent_ne ⟨e, he⟩
  have eAtoms := M.r106_mem_segmentAtoms_of_parentVia he
  have fAtoms := M.r106_mem_segmentAtoms_of_parentVia hf
  have same := noTwo b p different e f eAtoms.1 eAtoms.2 fAtoms.1 fAtoms.2
  obtain ⟨r, rAtom, rSide, rEdge⟩ := M.exists_port_of_edgeAtAtomOnSide he.2.2
  obtain ⟨s, sAtom, sSide, sEdge⟩ := M.exists_port_of_edgeAtAtomOnSide hf.2.2
  have lines : M.lineOfEdge (M.portEdge r) = M.lineOfEdge (M.portEdge s) := by
    rw [rEdge, sEdge]
    exact M.lineOfEdge_eq_of_sameMaximalOvSegment same
  have ports := M.port_eq_of_same_atom_side_line path acyclic
    (rAtom.trans sAtom.symm) (rSide.trans sSide.symm) lines
  exact rEdge.symm.trans ((congrArg M.portEdge ports).trans sEdge)

end Boltzmann.Molecule.RawIncidence
