module

public import Boltzmann.Molecule.Cutting.TreeCount
public import Boltzmann.Molecule.Cutting.ToyRelativeSelection
public import Boltzmann.Molecule.Cutting.Down

/-!
# Actual forest path convexity

Locked arXiv:2408.07818v3, printed92--93, Proposition9.8 proof part2,
Figure17. The descendants or ancestors of an attachment atom must be
computed inside the surviving tree, not along a path that leaves it.

An injectively embedded connected subgraph of a forest contains the
entire ambient simple path between any two of its vertices. Applied to
the actual induced bond graph, this proves that the existing
`descendantsIn` and `ancestorsIn` carriers, which intersect GLOBAL
reachability with the surviving atom set, are exactly reachability by
oriented bonds whose every intermediate atom survives.

The actual endpoints retain `NoBondCycle`, including its no-loop and
no-parallel-bond clauses. The path-convexity argument itself only uses
its simple-graph clause; it does not infer uniqueness of literal bonds
from a simple graph. Parent acyclicity makes a directed walk a simple
path. No C-kind, fixed-end, unique-parent, nonempty, or coverage premise
is imposed. Original atom and edge identities are unchanged. Unary
branches and isolated empty ends are not discarded.

This is a path/reachability bridge, not an alternating partition,
submolecule realization, source identity, or clock-volume estimate.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

universe u v

namespace Boltzmann.Molecule.ActualForestPathConvexity

/-- A connected embedded graph contains the unique ambient forest path
between two of its vertices. This includes connected induced subsets. -/
theorem path_support_mem_range_of_preconnected
    {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (forest : G.IsAcyclic) (connected : H.Preconnected)
    (inclusion : H →g G) (injective : Function.Injective inclusion)
    (first last : W) (path : G.Walk (inclusion first) (inclusion last))
    (simple : path.IsPath) {vertex : V} (member : vertex ∈ path.support) :
    vertex ∈ Set.range inclusion := by
  obtain ⟨inside, insideSimple⟩ := (connected first last).exists_isPath
  have same : path = inside.map inclusion :=
    congrArg Subtype.val ((forest.subsingleton_path _ _).elim ⟨path, simple⟩
      ⟨inside.map inclusion, insideSimple.map injective⟩)
  rw [same, SimpleGraph.Walk.support_map] at member
  obtain ⟨original, _originalMember, image⟩ := List.mem_map.mp member
  exact ⟨original, image⟩

private theorem oriented_path_of_reflTransGen
    {V : Type u} (G : SimpleGraph V) (relation : V → V → Prop)
    (acyclic : ∀ vertex, ¬ Relation.TransGen relation vertex vertex)
    (adjacent : ∀ {first last}, relation first last → G.Adj first last)
    {first last : V} (reachable : Relation.ReflTransGen relation first last) :
    ∃ path : G.Walk first last, path.IsPath ∧
      (∀ vertex ∈ path.support, Relation.ReflTransGen relation vertex last) ∧
      ∀ (carrier : Set V) (inside : ∀ vertex ∈ path.support, vertex ∈ carrier),
        Relation.ReflTransGen (fun x y : carrier => relation x.1 y.1)
          ⟨first, inside first path.start_mem_support⟩
          ⟨last, inside last path.end_mem_support⟩ := by
  induction reachable with
  | refl =>
      refine ⟨.nil, by simp, ?_, ?_⟩
      · intro vertex member
        have equal : vertex = first := by simpa using member
        subst vertex
        exact Relation.ReflTransGen.refl
      · intro carrier inside
        exact Relation.ReflTransGen.refl
  | @tail previous last _ step inductionHypothesis =>
      obtain ⟨path, simple, suffix, restrict⟩ := inductionHypothesis
      have fresh : last ∉ path.support := by
        intro member
        exact acyclic last (Relation.TransGen.tail' (suffix last member) step)
      refine ⟨path.concat (adjacent step), simple.concat fresh (adjacent step), ?_, ?_⟩
      · intro vertex member
        rw [SimpleGraph.Walk.support_concat, List.mem_append,
          List.mem_singleton] at member
        rcases member with member | rfl
        · exact (suffix vertex member).tail step
        · exact Relation.ReflTransGen.refl
      · intro carrier inside
        have before : ∀ vertex ∈ path.support, vertex ∈ carrier := by
          intro vertex member
          exact inside vertex (path.support_subset_support_concat (adjacent step) member)
        exact (restrict carrier before).tail step

/-- Global directed ancestry between two surviving atoms is equivalent
to directed reachability on the literal surviving subtype. Connectedness
and foresthood prove that no intermediate atom can leave the carrier. -/
theorem isDescendant_iff_restricted_parent
    (M : RawIncidence) (acyclic : M.ParentAcyclic) (forest : M.NoBondCycle)
    (carrier : Finset M.Atom)
    (connected : (M.bondSimpleGraph carrier).Preconnected)
    (first last : M.AtomIn carrier) :
    M.IsDescendant last.1 first.1 ↔
      Relation.ReflTransGen (fun x y : M.AtomIn carrier => M.Parent x.1 y.1)
        first last := by
  constructor
  · intro reachable
    have adjacent : ∀ {a b : M.Atom}, M.Parent a b → M.bondGraph.Adj a b := by
      intro a b parent
      obtain ⟨edge, via⟩ := parent
      exact (M.bondGraph_adj_iff a b).mpr
        ⟨acyclic.parent_ne ⟨edge, via⟩, edge, Or.inl via⟩
    obtain ⟨path, simple, _suffix, restrict⟩ :=
      oriented_path_of_reflTransGen M.bondGraph M.Parent acyclic adjacent reachable
    let inclusion : M.bondSimpleGraph carrier →g M.bondGraph :=
      { toFun := Subtype.val
        map_rel' := by
          intro a b relation
          obtain ⟨_different, parent | child⟩ :=
            (M.bondSimpleGraph_adj carrier a b).mp relation
          · exact adjacent parent
          · exact (adjacent child).symm }
    have injective : Function.Injective inclusion := by
      intro a b equal
      exact Subtype.ext equal
    have inside : ∀ vertex ∈ path.support, vertex ∈ (carrier : Set M.Atom) := by
      intro vertex member
      obtain ⟨original, image⟩ :=
        path_support_mem_range_of_preconnected forest.1 connected inclusion injective
          first last path simple member
      exact image ▸ original.2
    exact restrict (carrier : Set M.Atom) inside
  · intro reachable
    exact reachable.lift Subtype.val (fun _ _ parent => parent)

/-- The existing surviving-descendant carrier is exactly the set reached
by actual downward bonds entirely inside the connected surviving tree. -/
theorem mem_descendantsIn_iff_restricted_parent
    (M : RawIncidence) (acyclic : M.ParentAcyclic) (forest : M.NoBondCycle)
    (carrier : Finset M.Atom)
    (connected : (M.bondSimpleGraph carrier).Preconnected)
    (root atom : M.AtomIn carrier) :
    atom.1 ∈ M.descendantsIn carrier root.1 ↔
      Relation.ReflTransGen (fun x y : M.AtomIn carrier => M.Parent x.1 y.1)
        root atom := by
  rw [M.toy_mem_descendantsIn_iff]
  simp only [atom.2, true_and]
  exact isDescendant_iff_restricted_parent M acyclic forest carrier connected root atom

/-- The corresponding ancestor carrier uses the same original directed
bonds with its endpoints reversed, without changing kinds or fixed flags. -/
theorem mem_ancestorsIn_iff_restricted_parent
    (M : RawIncidence) (acyclic : M.ParentAcyclic) (forest : M.NoBondCycle)
    (carrier : Finset M.Atom)
    (connected : (M.bondSimpleGraph carrier).Preconnected)
    (root atom : M.AtomIn carrier) :
    atom.1 ∈ M.ancestorsIn carrier root.1 ↔
      Relation.ReflTransGen (fun x y : M.AtomIn carrier => M.Parent x.1 y.1)
        atom root := by
  rw [M.mem_ancestorsIn]
  simp only [atom.2, true_and]
  change (atom.1 = root.1 ∨ Relation.TransGen M.Parent atom.1 root.1) ↔ _
  have global : (atom.1 = root.1 ∨ Relation.TransGen M.Parent atom.1 root.1) ↔
      M.IsDescendant root.1 atom.1 := by
    change _ ↔ Relation.ReflTransGen M.Parent atom.1 root.1
    rw [Relation.reflTransGen_iff_eq_or_transGen]
    exact or_congr eq_comm Iff.rfl
  exact global.trans
    (isDescendant_iff_restricted_parent M acyclic forest carrier connected atom root)

end Boltzmann.Molecule.ActualForestPathConvexity
