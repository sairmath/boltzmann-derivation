module

public import Boltzmann.Estimates.Prop1217ActualUpPhaseParents
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoBoundaryGraph
public import Boltzmann.Molecule.Cutting.Remark106

/-!
# UP on an actual forest cannot create two C-top fixed ends in one phase

The complete choice-time descendant paths live in the source forest.
Their unique incoming bond, together with the creating-cut history,
bounds actual fixed top ports by one. No phase-parent certificate is an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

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

private theorem parent_bond_unique
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (noTwo : M.NoTwoOvSegments) (hbond : M.BondOrientationWellFormed)
    (forest : M.IsForestIn hbond Finset.univ)
    {S : Finset M.Atom} {root child first second : M.Atom}
    (firstMember : first ∈ M.descendantsIn S root)
    (secondMember : second ∈ M.descendantsIn S root)
    {e f : M.Edge} (firstParent : M.ParentVia e first child)
    (secondParent : M.ParentVia f second child) : e = f := by
  let embed : M.Atom → M.AtomIn Finset.univ := fun a => ⟨a, Finset.mem_univ a⟩
  have within : ∀ {a b : M.Atom}, Relation.ReflTransGen M.Parent a b →
      Relation.ReflTransGen (fun x y : M.AtomIn Finset.univ => M.Parent x.val y.val)
        (embed a) (embed b) := by
    intro a b chain
    induction chain with
    | refl => exact .refl
    | tail _ step ih => exact ih.tail step
  have noCycle : ∀ atom : M.AtomIn Finset.univ,
      ¬ Relation.TransGen (fun x y : M.AtomIn Finset.univ => M.Parent x.val y.val) atom atom := by
    intro atom cycle
    exact acyclic atom.val (cycle.lift Subtype.val (fun _ _ parent => parent))
  have adjacent : ∀ {x y : M.AtomIn Finset.univ}, M.Parent x.val y.val →
      (M.bondSimpleGraph Finset.univ).Adj x y := by
    intro x y parent
    exact (M.bondSimpleGraph_adj Finset.univ x y).mpr
      ⟨fun equal => acyclic.parent_ne parent (congrArg Subtype.val equal), Or.inl parent⟩
  have same : first = second := congrArg Subtype.val
    (parent_unique_of_common_oriented_root (M.bondSimpleGraph Finset.univ)
      (fun x y : M.AtomIn Finset.univ => M.Parent x.val y.val) noCycle adjacent
      (M.p1218_bondSimpleGraph_isAcyclic_of_isForestIn hbond Finset.univ forest)
      (root := embed root) (child := embed child) (first := embed first) (second := embed second)
      (within ((M.toy_mem_descendantsIn_iff S root first).mp firstMember).2)
      (within ((M.toy_mem_descendantsIn_iff S root second).mp secondMember).2)
      ⟨e, firstParent⟩ ⟨f, secondParent⟩)
  subst second
  have different : first ≠ child := acyclic.parent_ne ⟨e, firstParent⟩
  have eAtoms := M.r106_mem_segmentAtoms_of_parentVia firstParent
  have fAtoms := M.r106_mem_segmentAtoms_of_parentVia secondParent
  have sameSegment := noTwo first child different e f eAtoms.1 eAtoms.2 fAtoms.1 fAtoms.2
  obtain ⟨r, rOwner, rSide, rEdge⟩ := M.exists_port_of_edgeAtAtomOnSide firstParent.2.2
  obtain ⟨s, sOwner, sSide, sEdge⟩ := M.exists_port_of_edgeAtAtomOnSide secondParent.2.2
  have lines : M.lineOfEdge (M.portEdge r) = M.lineOfEdge (M.portEdge s) := by
    rw [rEdge, sEdge]
    exact M.lineOfEdge_eq_of_sameMaximalOvSegment sameSegment
  have ports := M.port_eq_of_same_atom_side_line path acyclic
    (rOwner.trans sOwner.symm) (rSide.trans sSide.symm) lines
  exact rEdge.symm.trans ((congrArg M.portEdge ports).trans sEdge)

/-- The real UP phase on a source forest creates at most one fixed top
port at each surviving C-atom. The source need not be full. -/
theorem q1217_up_forest_fixed_top_card
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (noTwo : M.NoTwoOvSegments) (hbond : M.BondOrientationWellFormed)
    (forest : M.IsForestIn hbond Finset.univ) (noTop : M.NoCTopFixedEnd)
    {st : UpState M} (run : M.UpRun M.initialUpState st)
    {p : M.Atom} (focus : p ∈ st.focus) (kind : M.atomKind p = .C) :
    (M.fixedPortsIn st.remaining p ∩ M.topPortsAt p).card ≤ 1 := by
  obtain ⟨choice, root, Sq, same, _member, parents⟩ :=
    q1217_up_fixed_top_phase_parents path acyclic regular top bottom noTop run focus kind
  refine Finset.card_le_one.mpr ?_
  intro r hr s hs
  obtain ⟨a, aPhase, aParent⟩ := parents r hr
  obtain ⟨b, bPhase, bParent⟩ := parents s hs
  have edges := parent_bond_unique path acyclic noTwo hbond forest
    (same ▸ aPhase) (same ▸ bPhase) aParent bParent
  obtain ⟨rOwner, rSide⟩ := (M.mem_topPortsAt p r).mp (Finset.mem_inter.mp hr).2
  obtain ⟨sOwner, sSide⟩ := (M.mem_topPortsAt p s).mp (Finset.mem_inter.mp hs).2
  exact M.port_eq_of_same_atom_side_line path acyclic (rOwner.trans sOwner.symm)
    (rSide.trans sSide.symm) (congrArg M.lineOfEdge edges)

/-- Original MONO and the actual source forest exclude degree two at
C-atoms of the strict surviving UP focus. -/
theorem q1217_up_forest_strict_focus_C_degree
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (noTwo : M.NoTwoOvSegments) (hbond : M.BondOrientationWellFormed)
    (forest : M.IsForestIn hbond Finset.univ) (noTop : M.NoCTopFixedEnd)
    {st : UpState M} (run : M.UpRun M.initialUpState st)
    {p : M.Atom} (focus : p ∈ st.focus \ st.anchor) (kind : M.atomKind p = .C) :
    3 ≤ M.degreeIn st.remaining p := by
  have mono := (M.upRun_invariants path acyclic regular top bottom run
    M.p1210_upInvariant_initialUpState (M.monoProperty_initialUpState noTop)).2
  have bounded := q1217_up_forest_fixed_top_card path acyclic regular top bottom noTwo hbond
    forest noTop run (Finset.mem_sdiff.mp focus).1 kind
  have fixedTop : M.fixedPortsIn st.remaining p ⊆ M.topPortsAt p := by
    intro r member
    obtain ⟨owner, fixed⟩ := (M.mem_fixedPortsIn st.remaining p r).mp member
    refine (M.mem_topPortsAt p r).mpr ⟨owner, ?_⟩
    cases side : M.portSide r with
    | top => rfl
    | bottom => exact False.elim (mono.1 r (owner ▸ focus) (owner ▸ kind) side fixed)
  rw [Finset.inter_eq_left.mpr fixedTop] at bounded
  have total := M.degreeIn_add_card_fixedPortsIn top bottom st.remaining p
  omega

end Boltzmann.HardSphere
