module

public import Boltzmann.Molecule.Cutting.TreeCount
public import Boltzmann.Molecule.RecollisionMultigraph

/-!
# Cycles of the bond multigraph

Locked source: arXiv:2408.07818v3 (Deng-Hani-Ma), printed page 29,
Definition 3.13 and Remark 3.14, verbatim:

> "Definition 3.13 (Recollision number). Given a subset `A ⊆ M`, we define its
> recollision number by `rho(A) = #bond(A) − |A| + #comp(A)`, where `#bond(A)`
> and `#comp(A)` are respectively the number of bonds between atoms in `A`, and
> the number of connected components of `A`.  We say a set `A` is recollisional
> (or equivalently cyclic) if `rho(A) > 0`."

> "Remark 3.14. Recollision number is an important notion and will be used
> frequently later.  It equals the circuit rank which is the number of
> (independent) cycles in `A`.  It is easy to see that `rho(A) ≥ 0` for any
> `A`."

`Boltzmann.Molecule.Recollision` defines `rho` and proves `rho(A) ≥ 0`, and
`Boltzmann.Molecule.RecollisionMultigraph` identifies `rho(A)` with the circuit
rank of the literal induced bond multigraph.  This file proves the qualitative
half of Remark 3.14, namely that `rho(A) > 0` holds exactly when `A` carries a
cycle, with a cycle read on the MULTIGRAPH, as the paper reads it throughout:
`#bond(A)` counts bond identities, so two parallel bonds count twice and the
two bonds of one elementary recollision already make `rho = 1`.

## The cycle notion

`RawIncidence.mgcBondCycle M A` is a closed walk of the bond multigraph
induced on the selected atom set `A`.  Its data are a positive `length`, an
atom `atom i` for every index, and a BOND IDENTITY `bond i` for every index,
subject to: every `atom i` lies in `A`, the walk closes
(`atom length = atom 0`), every step `i < length` has `bond i` joining
`atom i` and `atom (i + 1)`, and no step retraverses the bond of the previous
step (`bond i ≠ bond (i + 1)` whenever `i + 1 < length`).  Indices above
`length` carry no information.

Only IMMEDIATE retraversal is forbidden, which is what makes the notion
correct on a multigraph: a bond joining an atom to itself is a cycle of
length one, and it would be excluded by the cyclic reading
`bond (length - 1) ≠ bond 0` of non-retraversal.

## Main results

* `mgcCircuitRank_pos_iff_nonempty_closedWalk`: for any finite undirected
  multigraph, positive circuit rank is equivalent to the existence of such a
  closed walk.  Both directions are proved: a forest carries no such walk
  (`mgcNoWalk_of_isForest`, by a maximal-depth argument on the canonical
  rooted forest), and positive circuit rank produces one
  (`mgcExists_closedWalk_of_circuitRank_pos`, by running through an edge
  identity that the canonical rooted forest does not select and returning
  along strictly decreasing distance in the graph that discards that edge).
* `RawIncidence.mgcIsCyclic_iff_nonempty_bondCycle`:
  `M.IsCyclic hbond A ↔ Nonempty (mgcBondCycle M A)`.  This is the equivalence
  left open by `Boltzmann.Molecule.Cutting.TreeCount`, for an arbitrary
  selected atom set and with no connectivity or acyclicity hypothesis.

## Reconciliation with the simple-graph cycles of `TreeCount`

`TreeCount.NoBondCycle` is `M.bondGraph.IsAcyclic ∧ M.NoLoopBond ∧
M.NoParallelBonds`.  The three clauses match the three shapes a cycle of the
multigraph can take.

* Length one is a loop bond and length two is a pair of parallel bonds:
  `mgcIsCyclic_of_loopBond` and `mgcIsCyclic_of_parallelBonds` show each of
  them forces `rho > 0`, so `mgcNoLoopBond_of_not_isCyclic` and
  `mgcNoParallelBonds_of_not_isCyclic` give both multigraph clauses from
  `rho(univ) = 0` with NO connectivity hypothesis.
* `mgcThree_le_length`: with both multigraph clauses assumed, every cycle has
  length at least three, which is the length at which the simple bond graph
  can see it.
* `mgcNoBondCycle_iff_not_isCyclic`: for a nonempty ov-connected molecule,
  `M.NoBondCycle ↔ ¬ M.IsCyclic hbond Finset.univ`.  Connectivity enters only
  through `#comp(univ) = 1` (`mgcBondComponentNumber_univ`), which turns
  Definition 3.13 into `rho = #bond − |M| + 1` and lets
  `TreeCount.bondCount_add_one_eq_card_iff_isTree` be quoted.
  `mgcNot_isAcyclic_of_bondCycle` reads off the remaining case of the informal
  trichotomy: a cycle of a connected molecule with neither loop nor parallel
  bonds is a cycle of the simple bond graph.

## The two multigraph clauses cannot be dropped

`mgcParallelPair` is the bond multigraph of a two-atom molecule with two
parallel bonds, that is of one elementary recollision.  Its circuit rank is
one (`mgcParallelPair_circuitRank`) and it carries the length-two cycle
`mgcParallelPairWalk`, while its simple graph is a single edge and therefore
acyclic (`mgcParallelPair_isAcyclic`).  So the simple-graph clause of
`NoBondCycle` alone does not imply `rho = 0`, and `NoParallelBonds` is needed.
`mgcLoopVertex` does the same for `NoLoopBond`: one atom carrying one bond to
itself has circuit rank one and an edgeless, hence acyclic, simple graph.

## Not formalized here

The implication `rho(univ) = 0 → M.bondGraph.IsAcyclic` is proved only under
the connectivity hypothesis, since the proof quotes the counting theorem
`TreeCount.bondCount_add_one_eq_card_iff_isTree`, which assumes it.  Nothing
of the paper is left open: Definition 3.13 and Remark 3.14 are stated for an
arbitrary subset, and `mgcIsCyclic_iff_nonempty_bondCycle` is proved for an
arbitrary subset.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics

open FiniteUndirectedMultigraph

universe u v

variable {Vertex : Type u} {Edge : Type v} [Fintype Vertex] [Fintype Edge]

/-- A closed walk of a finite undirected multigraph.  Each step carries the
edge identity it traverses, and no step retraverses immediately the edge the
previous step used.

Only `vertex i` for `i` at most `length` and `edge i` for `i` below `length`
are constrained; the values at larger indices are irrelevant. -/
structure mgcClosedWalk (G : FiniteUndirectedMultigraph Vertex Edge) where
  length : ℕ
  length_pos : 0 < length
  vertex : ℕ → Vertex
  edge : ℕ → Edge
  closed : vertex length = vertex 0
  connects : ∀ i, i < length → G.Connects (edge i) (vertex i) (vertex (i + 1))
  noBacktrack : ∀ i, i + 1 < length → edge i ≠ edge (i + 1)

/-! ## A forest carries no closed walk -/

/-- The vertex that a forest attaches to an edge identity: the unique vertex
whose distance-decreasing choice is that edge. -/
noncomputable def mgcForestChild {G : FiniteUndirectedMultigraph Vertex Edge}
    (hforest : G.IsForest) (e : Edge) : Vertex :=
  Function.surjInv hforest.2 (Sum.inl e)

/-- The attached vertex of an edge identity selects that edge. -/
theorem mgcRootedForestMap_forestChild
    {G : FiniteUndirectedMultigraph Vertex Edge} (hforest : G.IsForest)
    (e : Edge) : G.rootedForestMap (mgcForestChild hforest e) = Sum.inl e :=
  Function.surjInv_eq hforest.2 (Sum.inl e)

/-- Distinct edge identities of a forest have distinct attached vertices. -/
theorem mgcForestChild_injective
    {G : FiniteUndirectedMultigraph Vertex Edge} (hforest : G.IsForest) :
    Function.Injective (mgcForestChild hforest) := by
  intro e f hef
  have h := congrArg G.rootedForestMap hef
  rw [mgcRootedForestMap_forestChild, mgcRootedForestMap_forestChild] at h
  exact Sum.inl.inj h

/-- The distance from a vertex to the chosen representative of its own
connected component. -/
noncomputable def mgcDepth (G : FiniteUndirectedMultigraph Vertex Edge)
    (v : Vertex) : ℕ :=
  G.simpleGraph.dist v (G.vertexComponentRepresentative v)

/-- In a forest every edge identity joins its attached vertex to a strictly
shallower one, so the two endpoints of an edge never have equal depth. -/
theorem mgcDepth_cases {G : FiniteUndirectedMultigraph Vertex Edge}
    (hforest : G.IsForest) {e : Edge} {x y : Vertex}
    (hxy : G.Connects e x y) :
    (x = mgcForestChild hforest e ∧ mgcDepth G y < mgcDepth G x) ∨
      (y = mgcForestChild hforest e ∧ mgcDepth G x < mgcDepth G y) := by
  set c := mgcForestChild hforest e with hc
  have hmap : G.rootedForestMap c = Sum.inl e := by
    rw [hc]
    exact mgcRootedForestMap_forestChild hforest e
  have hne : c ≠ G.vertexComponentRepresentative c := by
    intro hEq
    rw [G.rootedForestMap_of_representative _ hEq] at hmap
    cases hmap
  have hedge : (G.edgeDescent c hne).edge = e := by
    rw [G.rootedForestMap_of_nonrepresentative c hne] at hmap
    exact Sum.inl.inj hmap
  have hconn : G.Connects e c (G.edgeDescent c hne).neighbor := by
    rw [← hedge]
    exact (G.edgeDescent c hne).connects
  have hrep : G.vertexComponentRepresentative
      (G.edgeDescent c hne).neighbor = G.vertexComponentRepresentative c :=
    G.vertexComponentRepresentative_eq_of_same
      ((G.simpleGraph_reachable_iff _ _).mp
        (G.edgeDescent c hne).adjacent.symm.reachable)
  have hdepth : mgcDepth G (G.edgeDescent c hne).neighbor < mgcDepth G c := by
    unfold mgcDepth
    rw [hrep]
    exact (G.edgeDescent c hne).closer
  rcases hxy.order_eq_or_swap hconn with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · refine Or.inl ⟨hx, ?_⟩
    rw [hx, hy]
    exact hdepth
  · refine Or.inr ⟨hy, ?_⟩
    rw [hx, hy]
    exact hdepth


/-- **A forest carries no closed walk.**  The fuel `n` bounds the length of
the walk; the peeling step of the proof shortens a walk by two steps. -/
theorem mgcNoWalk_of_isForest {G : FiniteUndirectedMultigraph Vertex Edge}
    (hforest : G.IsForest) (n : ℕ) :
    ∀ w : mgcClosedWalk G, w.length ≤ n → False := by
  induction n with
  | zero =>
      intro w hle
      have := w.length_pos
      omega
  | succ n ih =>
      intro w hle
      have hstep : ∀ j, j < w.length →
          (w.vertex j = mgcForestChild hforest (w.edge j) ∧
              mgcDepth G (w.vertex (j + 1)) < mgcDepth G (w.vertex j)) ∨
            (w.vertex (j + 1) = mgcForestChild hforest (w.edge j) ∧
              mgcDepth G (w.vertex j) < mgcDepth G (w.vertex (j + 1))) :=
        fun j hj => mgcDepth_cases hforest (w.connects j hj)
      obtain ⟨i, hi, hmax⟩ :=
        Finset.exists_max_image (Finset.range (w.length + 1))
          (fun j => mgcDepth G (w.vertex j)) ⟨0, by simp⟩
      rw [Finset.mem_range] at hi
      have hmax' : ∀ j, j ≤ w.length →
          mgcDepth G (w.vertex j) ≤ mgcDepth G (w.vertex i) :=
        fun j hj => hmax j (Finset.mem_range.mpr (by omega))
      by_cases hint : 1 ≤ i ∧ i + 1 ≤ w.length
      · obtain ⟨hi1, hi2⟩ := hint
        have hprev : i - 1 + 1 = i := by omega
        have hd1 : mgcDepth G (w.vertex (i - 1)) ≤ mgcDepth G (w.vertex i) :=
          hmax' _ (by omega)
        have hd2 : mgcDepth G (w.vertex (i + 1)) ≤ mgcDepth G (w.vertex i) :=
          hmax' _ (by omega)
        have hA := hstep (i - 1) (by omega)
        rw [hprev] at hA
        have hchildPrev :
            w.vertex i = mgcForestChild hforest (w.edge (i - 1)) := by
          rcases hA with ⟨_, hlt⟩ | ⟨hcc, _⟩
          · exact absurd hlt (by omega)
          · exact hcc
        have hB := hstep i (by omega)
        have hchildHere : w.vertex i = mgcForestChild hforest (w.edge i) := by
          rcases hB with ⟨hcc, _⟩ | ⟨_, hlt⟩
          · exact hcc
          · exact absurd hlt (by omega)
        have hedgeEq : w.edge (i - 1) = w.edge i :=
          mgcForestChild_injective hforest (hchildPrev.symm.trans hchildHere)
        refine w.noBacktrack (i - 1) (by omega) ?_
        rw [hprev]
        exact hedgeEq
      · have hd0 : ∀ j, j ≤ w.length →
            mgcDepth G (w.vertex j) ≤ mgcDepth G (w.vertex 0) := by
          intro j hj
          have hj' := hmax' j hj
          have hi0 : i = 0 ∨ i = w.length := by omega
          rcases hi0 with hEq | hEq
          · rw [hEq] at hj'
            exact hj'
          · rw [hEq, w.closed] at hj'
            exact hj'
        rcases Nat.lt_or_ge w.length 2 with hsmall | hbig
        · have hone : (0 : ℕ) + 1 = w.length := by
            have := w.length_pos
            omega
          have hv : w.vertex (0 + 1) = w.vertex 0 := by
            rw [hone]
            exact w.closed
          have hA := hstep 0 (by omega)
          rcases hA with ⟨_, hlt⟩ | ⟨_, hlt⟩ <;> rw [hv] at hlt <;> omega
        · have hlast : w.length - 1 + 1 = w.length := by omega
          have hA := hstep 0 (by omega)
          have hchild0 : w.vertex 0 = mgcForestChild hforest (w.edge 0) ∧
              mgcDepth G (w.vertex (0 + 1)) < mgcDepth G (w.vertex 0) := by
            rcases hA with hcc | ⟨_, hlt⟩
            · exact hcc
            · exact absurd hlt (by
                have := hd0 (0 + 1) (by omega)
                omega)
          have hB := hstep (w.length - 1) (by omega)
          rw [hlast] at hB
          have hchildLast : w.vertex w.length =
              mgcForestChild hforest (w.edge (w.length - 1)) := by
            rcases hB with ⟨_, hlt⟩ | ⟨hcc, _⟩
            · rw [w.closed] at hlt
              exact absurd hlt (by
                have := hd0 (w.length - 1) (by omega)
                omega)
            · exact hcc
          have hedgeEq : w.edge 0 = w.edge (w.length - 1) := by
            refine mgcForestChild_injective hforest ?_
            rw [← hchild0.1, ← hchildLast, w.closed]
          rcases Nat.lt_or_ge w.length 3 with hthree | hthree
          · have h1 : w.length - 1 = 0 + 1 := by omega
            rw [h1] at hedgeEq
            exact w.noBacktrack 0 (by omega) hedgeEq
          · have hv1 : w.vertex (0 + 1) = w.vertex (w.length - 1) := by
              have hc0 := w.connects 0 (by omega)
              have hcl := w.connects (w.length - 1) (by omega)
              rw [hlast, w.closed, ← hedgeEq] at hcl
              rcases hc0.order_eq_or_swap (G.connects_symm hcl) with
                  ⟨_, hh⟩ | ⟨_, hh⟩
              · exact hh
              · exact absurd hchild0.2 (by rw [hh]; omega)
            have hlen2 : w.length - 2 + 1 = w.length - 1 := by omega
            refine ih ⟨w.length - 2, by omega, fun j => w.vertex (j + 1),
              fun j => w.edge (j + 1), ?_, ?_, ?_⟩ ?_
            · rw [hlen2]
              exact hv1.symm
            · intro j hj
              exact w.connects (j + 1) (by omega)
            · intro j hj
              exact w.noBacktrack (j + 1) (by omega)
            · show w.length - 2 ≤ n
              omega


/-! ## Positive circuit rank produces a closed walk -/

/-- The simple graph obtained by discarding one edge identity. -/
def mgcAvoidGraph (G : FiniteUndirectedMultigraph Vertex Edge) (avoid : Edge) :
    SimpleGraph Vertex :=
  SimpleGraph.fromRel fun x y => ∃ e : Edge, e ≠ avoid ∧ G.Connects e x y

/-- Adjacency in the graph that discards one edge identity. -/
theorem mgcAvoidGraph_adj (G : FiniteUndirectedMultigraph Vertex Edge)
    (avoid : Edge) (x y : Vertex) :
    (mgcAvoidGraph G avoid).Adj x y ↔
      x ≠ y ∧ ∃ e : Edge, e ≠ avoid ∧ G.Connects e x y := by
  rw [mgcAvoidGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, ⟨e, hea, hce⟩ | ⟨e, hea, hce⟩⟩
    · exact ⟨hne, e, hea, hce⟩
    · exact ⟨hne, e, hea, G.connects_symm hce⟩
  · rintro ⟨hne, e, hea, hce⟩
    exact ⟨hne, Or.inl ⟨e, hea, hce⟩⟩

/-- Every vertex reaches the representative of its own component without ever
using an edge identity that no vertex selects. -/
theorem mgcReachable_representative
    (G : FiniteUndirectedMultigraph Vertex Edge) {avoid : Edge}
    (havoid : ∀ v : Vertex, G.rootedForestMap v ≠ Sum.inl avoid) (n : ℕ) :
    ∀ v : Vertex,
      G.simpleGraph.dist v (G.vertexComponentRepresentative v) ≤ n →
        (mgcAvoidGraph G avoid).Reachable v
          (G.vertexComponentRepresentative v) := by
  induction n with
  | zero =>
      intro v hv
      by_cases hrep : v = G.vertexComponentRepresentative v
      · rw [← hrep]
      · exact absurd (G.edgeDescent v hrep).closer (by omega)
  | succ n ih =>
      intro v hv
      by_cases hrep : v = G.vertexComponentRepresentative v
      · rw [← hrep]
      · have hmapv :
            G.rootedForestMap v = Sum.inl (G.edgeDescent v hrep).edge :=
          G.rootedForestMap_of_nonrepresentative v hrep
        have hea : (G.edgeDescent v hrep).edge ≠ avoid := by
          intro hEq
          rw [hEq] at hmapv
          exact havoid v hmapv
        have hsame : G.vertexComponentRepresentative
            (G.edgeDescent v hrep).neighbor =
            G.vertexComponentRepresentative v :=
          G.vertexComponentRepresentative_eq_of_same
            ((G.simpleGraph_reachable_iff _ _).mp
              (G.edgeDescent v hrep).adjacent.symm.reachable)
        have hstep : (mgcAvoidGraph G avoid).Adj v
            (G.edgeDescent v hrep).neighbor :=
          (mgcAvoidGraph_adj G avoid _ _).mpr
            ⟨(G.edgeDescent v hrep).adjacent.ne, (G.edgeDescent v hrep).edge,
              hea, (G.edgeDescent v hrep).connects⟩
        have hrec := ih (G.edgeDescent v hrep).neighbor (by
          have hclose := (G.edgeDescent v hrep).closer
          rw [hsame]
          omega)
        rw [hsame] at hrec
        exact hstep.reachable.trans hrec

/-- A chain of edge identities that avoids one edge and approaches its target
along strictly decreasing distance. -/
structure mgcDescentPath (G : FiniteUndirectedMultigraph Vertex Edge)
    (avoid : Edge) (source target : Vertex) where
  length : ℕ
  vertex : ℕ → Vertex
  edge : ℕ → Edge
  head : vertex 0 = source
  last : vertex length = target
  edge_ne : ∀ i, i < length → edge i ≠ avoid
  connects : ∀ i, i < length → G.Connects (edge i) (vertex i) (vertex (i + 1))
  decreasing : ∀ i, i < length →
    (mgcAvoidGraph G avoid).dist (vertex (i + 1)) target <
      (mgcAvoidGraph G avoid).dist (vertex i) target

/-- The empty chain at one vertex. -/
def mgcDescentPathNil (G : FiniteUndirectedMultigraph Vertex Edge)
    (avoid : Edge) (source target : Vertex) (h : source = target) :
    mgcDescentPath G avoid source target where
  length := 0
  vertex := fun _ => target
  edge := fun _ => avoid
  head := h.symm
  last := rfl
  edge_ne := fun i hi => absurd hi (Nat.not_lt_zero i)
  connects := fun i hi => absurd hi (Nat.not_lt_zero i)
  decreasing := fun i hi => absurd hi (Nat.not_lt_zero i)

/-- A strictly approaching chain never retraverses an edge immediately. -/
theorem mgcDescentPath_noBacktrack
    {G : FiniteUndirectedMultigraph Vertex Edge} {avoid : Edge}
    {source target : Vertex} (P : mgcDescentPath G avoid source target)
    (i : ℕ) (hi : i + 1 < P.length) : P.edge i ≠ P.edge (i + 1) := by
  intro hEq
  have h1 := P.connects i (by omega)
  have h2 := P.connects (i + 1) hi
  rw [← hEq] at h2
  rcases h1.order_eq_or_swap h2 with ⟨ha, _⟩ | ⟨ha, _⟩
  · have hd := P.decreasing i (by omega)
    rw [ha] at hd
    omega
  · have hd1 := P.decreasing i (by omega)
    have hd2 := P.decreasing (i + 1) hi
    rw [ha] at hd1
    omega

/-- Reachability in the avoiding graph yields a strictly approaching chain. -/
theorem mgcExists_descentPath (G : FiniteUndirectedMultigraph Vertex Edge)
    (avoid : Edge) (n : ℕ) :
    ∀ source target : Vertex,
      (mgcAvoidGraph G avoid).Reachable source target →
        (mgcAvoidGraph G avoid).dist source target ≤ n →
          Nonempty (mgcDescentPath G avoid source target) := by
  induction n with
  | zero =>
      intro source target hreach hle
      exact ⟨mgcDescentPathNil G avoid source target
        (hreach.dist_eq_zero_iff.mp (by omega))⟩
  | succ n ih =>
      intro source target hreach hle
      by_cases hEq : source = target
      · exact ⟨mgcDescentPathNil G avoid source target hEq⟩
      · obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
        have hnil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hEq
        have hadj : (mgcAvoidGraph G avoid).Adj source p.snd := p.adj_snd hnil
        have hdist : (mgcAvoidGraph G avoid).dist p.snd target <
            (mgcAvoidGraph G avoid).dist source target := by
          have htail := SimpleGraph.dist_le p.tail
          have hlen := p.length_tail_add_one hnil
          rw [hp] at hlen
          omega
        obtain ⟨P⟩ := ih p.snd target ⟨p.tail⟩ (by omega)
        obtain ⟨e, hea, hce⟩ := ((mgcAvoidGraph_adj G avoid _ _).mp hadj).2
        refine ⟨⟨P.length + 1,
          fun i => match i with
            | 0 => source
            | Nat.succ j => P.vertex j,
          fun i => match i with
            | 0 => e
            | Nat.succ j => P.edge j,
          rfl, ?_, ?_, ?_, ?_⟩⟩
        · show P.vertex P.length = target
          exact P.last
        · intro i hi
          cases i with
          | zero => exact hea
          | succ j => exact P.edge_ne j (by omega)
        · intro i hi
          cases i with
          | zero =>
              show G.Connects e source (P.vertex 0)
              rw [P.head]
              exact hce
          | succ j => exact P.connects j (by omega)
        · intro i hi
          cases i with
          | zero =>
              show (mgcAvoidGraph G avoid).dist (P.vertex 0) target <
                (mgcAvoidGraph G avoid).dist source target
              rw [P.head]
              exact hdist
          | succ j => exact P.decreasing j (by omega)

/-- **Positive circuit rank produces a closed walk.**  The walk runs through
one edge identity that the canonical rooted forest fails to select, and then
back along strictly decreasing distance. -/
theorem mgcExists_closedWalk_of_circuitRank_pos
    (G : FiniteUndirectedMultigraph Vertex Edge) (hrank : 0 < G.circuitRank) :
    Nonempty (mgcClosedWalk G) := by
  have hnotforest : ¬ G.IsForest := by
    intro hf
    have hzero := G.circuitRank_eq_zero_iff_isForest.mpr hf
    omega
  have hnotsurj : ¬ Function.Surjective G.rootedForestMap := fun hs =>
    hnotforest ⟨G.rootedForestMap_injective, hs⟩
  obtain ⟨y, hy⟩ := not_forall.mp hnotsurj
  have hy' : ∀ v, G.rootedForestMap v ≠ y := not_exists.mp hy
  cases y with
  | inr c =>
      exfalso
      have hout : G.componentOf (G.componentRepresentative c) = c :=
        Quotient.out_eq c
      have hself : G.componentRepresentative c =
          G.vertexComponentRepresentative (G.componentRepresentative c) := by
        unfold FiniteUndirectedMultigraph.vertexComponentRepresentative
        rw [hout]
      refine hy' (G.componentRepresentative c) ?_
      rw [G.rootedForestMap_of_representative _ hself, hout]
  | inl e₀ =>
      have hex : ∀ z : Sym2 Vertex, ∃ a b : Vertex, z = Sym2.mk a b :=
        Sym2.ind fun a b => ⟨a, b, rfl⟩
      obtain ⟨u, v, huv⟩ := hex (G.endpoints e₀)
      have hconn : G.Connects e₀ u v := huv
      have hsame : G.vertexComponentRepresentative v =
          G.vertexComponentRepresentative u :=
        G.vertexComponentRepresentative_eq_of_same
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨e₀, hconn⟩))
      have hru := mgcReachable_representative G hy' _ v le_rfl
      have hrv := mgcReachable_representative G hy' _ u le_rfl
      rw [hsame] at hru
      obtain ⟨P⟩ := mgcExists_descentPath G e₀ _ v u (hru.trans hrv.symm) le_rfl
      refine ⟨⟨P.length + 1, by omega,
        fun i => match i with
          | 0 => u
          | Nat.succ j => P.vertex j,
        fun i => match i with
          | 0 => e₀
          | Nat.succ j => P.edge j, ?_, ?_, ?_⟩⟩
      · show P.vertex P.length = u
        exact P.last
      · intro i hi
        cases i with
        | zero =>
            show G.Connects e₀ u (P.vertex 0)
            rw [P.head]
            exact hconn
        | succ j => exact P.connects j (by omega)
      · intro i hi
        cases i with
        | zero =>
            show e₀ ≠ P.edge 0
            exact (P.edge_ne 0 (by omega)).symm
        | succ j => exact mgcDescentPath_noBacktrack P j (by omega)

/-- **The circuit-rank criterion for cycles of a finite multigraph.**  The
circuit rank is positive exactly when there is a closed walk that carries its
edge identities and never retraverses an edge immediately. -/
theorem mgcCircuitRank_pos_iff_nonempty_closedWalk
    (G : FiniteUndirectedMultigraph Vertex Edge) :
    0 < G.circuitRank ↔ Nonempty (mgcClosedWalk G) := by
  constructor
  · exact mgcExists_closedWalk_of_circuitRank_pos G
  · rintro ⟨w⟩
    have hne : G.circuitRank ≠ 0 := by
      intro h0
      exact mgcNoWalk_of_isForest
        (G.circuitRank_eq_zero_iff_isForest.mp h0) w.length w le_rfl
    have hnonneg := G.circuitRank_nonneg
    omega

end Boltzmann.Combinatorics

namespace Boltzmann.Molecule

open Boltzmann.Combinatorics

namespace RawIncidence

variable {M : RawIncidence}

/-! ## Cycles of the bond multigraph of a molecule -/

/-- A cycle of the bond multigraph induced on the selected atom set `A`: a
closed walk whose steps carry the BOND IDENTITY they traverse and which never
retraverses a bond immediately.

Parallel bonds are therefore not collapsed: the two bonds of an elementary
recollision are a cycle of length two, and a bond joining an atom to itself is
a cycle of length one.  Only `atom i` for `i` at most `length` and `bond i`
for `i` below `length` are constrained. -/
structure mgcBondCycle (M : RawIncidence) (A : Finset M.Atom) where
  length : ℕ
  length_pos : 0 < length
  atom : ℕ → M.Atom
  bond : ℕ → M.BondEdge
  atom_mem : ∀ i, atom i ∈ A
  closed : atom length = atom 0
  step : ∀ i, i < length → M.BondBetween (bond i).1 (atom i) (atom (i + 1))
  noBacktrack : ∀ i, i + 1 < length → bond i ≠ bond (i + 1)

/-- The atoms a bond joins are exactly its two oriented endpoint atoms. -/
theorem mgcBondBetween_iff (hbond : M.BondOrientationWellFormed)
    (bond : M.BondEdge) (a b : M.Atom) :
    M.BondBetween bond.1 a b ↔
      (hbond.parentAtom bond = a ∧ hbond.childAtom bond = b) ∨
        (hbond.parentAtom bond = b ∧ hbond.childAtom bond = a) := by
  constructor
  · rintro (hvia | hvia)
    · exact Or.inl ⟨(hbond.eq_parentAtom_of_parentVia hvia).symm,
        (hbond.eq_childAtom_of_parentVia hvia).symm⟩
    · exact Or.inr ⟨(hbond.eq_parentAtom_of_parentVia hvia).symm,
        (hbond.eq_childAtom_of_parentVia hvia).symm⟩
  · rintro (⟨hp, hc⟩ | ⟨hp, hc⟩)
    · subst hp
      subst hc
      exact Or.inl (hbond.parentVia_endpoints bond)
    · subst hp
      subst hc
      exact Or.inr (hbond.parentVia_endpoints bond)

/-- A cycle of the bond multigraph is a closed walk of the induced
multigraph of Definition 3.13. -/
theorem mgcClosedWalk_of_bondCycle (hbond : M.BondOrientationWellFormed)
    (A : Finset M.Atom) (c : mgcBondCycle M A) :
    Nonempty (mgcClosedWalk (M.inducedBondMultigraph hbond A)) := by
  classical
  have hmem : ∀ i, i < c.length → c.bond i ∈ M.bondsWithin hbond A := by
    intro i hi
    rw [M.mem_bondsWithin]
    rcases (mgcBondBetween_iff hbond (c.bond i) (c.atom i)
        (c.atom (i + 1))).mp (c.step i hi) with ⟨hp, hcc⟩ | ⟨hp, hcc⟩
    · exact ⟨by rw [hp]; exact c.atom_mem i,
        by rw [hcc]; exact c.atom_mem (i + 1)⟩
    · exact ⟨by rw [hp]; exact c.atom_mem (i + 1),
        by rw [hcc]; exact c.atom_mem i⟩
  refine ⟨⟨c.length, c.length_pos, fun i => ⟨c.atom i, c.atom_mem i⟩,
    fun i => if h : i < c.length then ⟨c.bond i, hmem i h⟩
      else ⟨c.bond 0, hmem 0 c.length_pos⟩, ?_, ?_, ?_⟩⟩
  · exact Subtype.ext c.closed
  · intro i hi
    rw [dite_eq_left hi, M.inducedBondMultigraph_connects_iff]
    exact (mgcBondBetween_iff hbond (c.bond i) (c.atom i)
      (c.atom (i + 1))).mp (c.step i hi)
  · intro i hi
    rw [dite_eq_left (show i < c.length by omega),
      dite_eq_left (show i + 1 < c.length by omega)]
    intro hEq
    exact c.noBacktrack i hi (congrArg Subtype.val hEq)

/-- A closed walk of the induced multigraph is a cycle of the bond
multigraph. -/
theorem mgcBondCycle_of_closedWalk (hbond : M.BondOrientationWellFormed)
    (A : Finset M.Atom)
    (w : mgcClosedWalk (M.inducedBondMultigraph hbond A)) :
    Nonempty (mgcBondCycle M A) := by
  refine ⟨⟨w.length, w.length_pos, fun i => (w.vertex i).1,
    fun i => (w.edge i).1, fun i => (w.vertex i).2, ?_, ?_, ?_⟩⟩
  · exact congrArg Subtype.val w.closed
  · intro i hi
    rw [mgcBondBetween_iff hbond]
    exact (M.inducedBondMultigraph_connects_iff hbond A _ _ _).mp
      (w.connects i hi)
  · intro i hi hEq
    exact w.noBacktrack i hi (Subtype.ext hEq)

/-- **Definition 3.13 against the closed-walk definition of a cycle.**  A
selected atom set has positive recollision number, that is it is cyclic in
the sense of the paper, exactly when the bond multigraph it induces carries a
closed walk with bond identities and no immediate retraversal. -/
theorem mgcIsCyclic_iff_nonempty_bondCycle
    (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom) :
    M.IsCyclic hbond A ↔ Nonempty (mgcBondCycle M A) := by
  rw [isCyclic_iff_isRecollisional, IsRecollisional,
    ← M.inducedBondMultigraph_circuitRank_eq_recollisionNumber hbond A,
    mgcCircuitRank_pos_iff_nonempty_closedWalk]
  constructor
  · rintro ⟨w⟩
    exact mgcBondCycle_of_closedWalk hbond A w
  · rintro ⟨c⟩
    exact mgcClosedWalk_of_bondCycle hbond A c

/-! ## The three shapes a cycle can take -/

/-- A bond joining an atom to itself is a cycle of length one. -/
theorem mgcIsCyclic_of_loopBond (hbond : M.BondOrientationWellFormed)
    {e : M.Edge} {a : M.Atom} (h : M.BondBetween e a a) :
    M.IsCyclic hbond Finset.univ :=
  (mgcIsCyclic_iff_nonempty_bondCycle hbond Finset.univ).mpr
    ⟨⟨1, Nat.one_pos, fun _ => a,
      fun _ => ⟨e, M.edgeForm_eq_bond_of_bondBetween h⟩,
      fun _ => Finset.mem_univ a, rfl, fun _ _ => h,
      fun i hi => absurd hi (by omega)⟩⟩

/-- Two distinct bonds joining the same pair of atoms, that is an elementary
recollision, are a cycle of length two. -/
theorem mgcIsCyclic_of_parallelBonds (hbond : M.BondOrientationWellFormed)
    {e f : M.Edge} {a b : M.Atom} (hef : e ≠ f)
    (he : M.BondBetween e a b) (hf : M.BondBetween f a b) :
    M.IsCyclic hbond Finset.univ := by
  refine (mgcIsCyclic_iff_nonempty_bondCycle hbond Finset.univ).mpr
    ⟨⟨2, by omega,
      fun i => match i with
        | 0 => a
        | 1 => b
        | _ => a,
      fun i => match i with
        | 0 => (⟨e, M.edgeForm_eq_bond_of_bondBetween he⟩ : M.BondEdge)
        | _ => ⟨f, M.edgeForm_eq_bond_of_bondBetween hf⟩,
      fun _ => Finset.mem_univ _, rfl, ?_, ?_⟩⟩
  · intro i hi
    cases i with
    | zero => exact he
    | succ j =>
        cases j with
        | zero => exact M.bondBetween_symm hf
        | succ k => exact absurd hi (by omega)
  · intro i hi hEq
    cases i with
    | zero => exact hef (congrArg Subtype.val hEq)
    | succ j => exact absurd hi (by omega)

/-- Without loop bonds and without parallel bonds every cycle of the bond
multigraph has length at least three, which is exactly the length at which the
simple bond graph of `TreeCount` can see it. -/
theorem mgcThree_le_length {A : Finset M.Atom} (hloop : M.NoLoopBond)
    (hpar : M.NoParallelBonds) (c : mgcBondCycle M A) : 3 ≤ c.length := by
  by_contra hlt
  have hpos := c.length_pos
  rcases (show c.length = 1 ∨ c.length = 2 by omega) with h1 | h2
  · have hstep := c.step 0 (by omega)
    have hv : c.atom (0 + 1) = c.atom 0 := by
      rw [show (0 : ℕ) + 1 = c.length from h1.symm]
      exact c.closed
    rw [hv] at hstep
    exact hloop (c.bond 0).1 (c.atom 0) hstep
  · have hs0 := c.step 0 (by omega)
    have hs1 := c.step 1 (by omega)
    have hv : c.atom (1 + 1) = c.atom 0 := by
      rw [show (1 : ℕ) + 1 = c.length from h2.symm]
      exact c.closed
    rw [hv] at hs1
    exact c.noBacktrack 0 (by omega)
      (Subtype.ext (hpar _ _ (c.atom 0) (c.atom (0 + 1)) hs0
        (M.bondBetween_symm hs1)))

/-! ## Reconciliation with the simple-graph cycles of `TreeCount` -/

/-- On the whole atom set the multigraph bond count is the paper's
`#bond`. -/
theorem mgcBondNumberWithin_univ (hbond : M.BondOrientationWellFormed) :
    M.bondNumberWithin hbond Finset.univ = M.stateBondCount Finset.univ := by
  classical
  have huniv : M.bondsWithin hbond Finset.univ = Finset.univ := by
    ext bond
    simp
  unfold bondNumberWithin
  rw [huniv, Finset.card_univ, ← M.treeCountCardBondEdge,
    Nat.card_eq_fintype_card]

/-- The bond graph of `TreeCount` maps into the induced bond graph on the
whole atom set. -/
def mgcUnivHom (M : RawIncidence) :
    SimpleGraph.Hom M.bondGraph (M.bondSimpleGraph Finset.univ) where
  toFun := fun a => ⟨a, Finset.mem_univ a⟩
  map_rel' := by
    intro a b hab
    rw [M.bondSimpleGraph_adj]
    refine ⟨?_, M.bondAdjacent_of_bondGraph_adj hab⟩
    intro hEq
    exact ((M.bondGraph_adj_iff a b).mp hab).1 (congrArg Subtype.val hEq)

/-- Atoms joined in the bond graph lie in one bond component of the whole
atom set. -/
theorem mgcSameBondComponent_of_reachable (M : RawIncidence) {a b : M.Atom}
    (h : M.bondGraph.Reachable a b) :
    M.SameBondComponentWithin Finset.univ ⟨a, Finset.mem_univ a⟩
      ⟨b, Finset.mem_univ b⟩ :=
  (M.bondSimpleGraph_reachable_iff Finset.univ _ _).mp (h.map (mgcUnivHom M))

/-- A nonempty connected molecule has exactly one bond component, so its
recollision number is `#bond - |M| + 1`. -/
theorem mgcBondComponentNumber_univ (hpath : M.LinePathWellFormed)
    (hne : Nonempty M.Atom) (hconn : M.IsOvConnected Finset.univ) :
    M.bondComponentNumber Finset.univ = 1 := by
  classical
  obtain ⟨a⟩ := hne
  unfold bondComponentNumber
  rw [Fintype.card_eq_one_iff]
  refine ⟨M.atomBondComponent Finset.univ ⟨a, Finset.mem_univ a⟩, ?_⟩
  intro y
  refine Quotient.inductionOn y ?_
  intro x
  refine (M.bondComponentMk_eq_iff Finset.univ x
    ⟨a, Finset.mem_univ a⟩).mpr ?_
  exact M.mgcSameBondComponent_of_reachable
    (M.reachable_of_ovConnected hpath
      (hconn x.1 (Finset.mem_univ x.1) a (Finset.mem_univ a)))

/-- A molecule whose whole atom set is acyclic in the sense of
Definition 3.13 has no bond joining an atom to itself.  No connectivity is
needed here. -/
theorem mgcNoLoopBond_of_not_isCyclic (hbond : M.BondOrientationWellFormed)
    (h : ¬ M.IsCyclic hbond Finset.univ) : M.NoLoopBond :=
  fun _ _ hb => h (mgcIsCyclic_of_loopBond hbond hb)

/-- A molecule whose whole atom set is acyclic in the sense of
Definition 3.13 has no two distinct bonds joining the same pair of atoms.  No
connectivity is needed here. -/
theorem mgcNoParallelBonds_of_not_isCyclic
    (hbond : M.BondOrientationWellFormed)
    (h : ¬ M.IsCyclic hbond Finset.univ) : M.NoParallelBonds := by
  intro e f a b he hf
  by_contra hef
  exact h (mgcIsCyclic_of_parallelBonds hbond hef he hf)

/-- **Reconciliation with `TreeCount`.**  For a nonempty connected molecule
the three clauses of `NoBondCycle` -- acyclicity of the simple bond graph, no
loop bond, no parallel bonds -- hold exactly when the whole atom set is not
cyclic in the sense of Definition 3.13.  All three clauses are needed: a loop
bond and a pair of parallel bonds each make the recollision number positive
while leaving the simple bond graph acyclic. -/
theorem mgcNoBondCycle_iff_not_isCyclic (hpath : M.LinePathWellFormed)
    (hbond : M.BondOrientationWellFormed) (hne : Nonempty M.Atom)
    (hconn : M.IsOvConnected Finset.univ) :
    M.NoBondCycle ↔ ¬ M.IsCyclic hbond Finset.univ := by
  have hrank : M.recollisionNumber hbond Finset.univ =
      (M.stateBondCount Finset.univ : ℤ) -
        ((Finset.univ : Finset M.Atom).card : ℤ) + 1 := by
    unfold recollisionNumber
    rw [mgcBondNumberWithin_univ hbond,
      mgcBondComponentNumber_univ hpath hne hconn]
    rw [Nat.cast_one]
  have hnn : (0 : ℤ) ≤ (M.stateBondCount Finset.univ : ℤ) -
      ((Finset.univ : Finset M.Atom).card : ℤ) + 1 := by
    rw [← hrank]
    exact M.recollisionNumber_nonneg hbond Finset.univ
  have htree : M.IsTreeMolecule ↔ M.NoBondCycle :=
    ⟨fun h => h.2.2, fun h => ⟨hne, hconn, h⟩⟩
  rw [← htree, ← M.bondCount_add_one_eq_card_iff_isTree hpath hconn,
    isCyclic_iff_isRecollisional, IsRecollisional, hrank]
  omega

/-- The remaining case of the informal trichotomy of `TreeCount`: a cycle of
the bond multigraph of a connected molecule with no loop bond and no parallel
bonds is a cycle of the SIMPLE bond graph. -/
theorem mgcNot_isAcyclic_of_bondCycle (hpath : M.LinePathWellFormed)
    (hbond : M.BondOrientationWellFormed) (hne : Nonempty M.Atom)
    (hconn : M.IsOvConnected Finset.univ) (hloop : M.NoLoopBond)
    (hpar : M.NoParallelBonds) (c : mgcBondCycle M Finset.univ) :
    ¬ M.bondGraph.IsAcyclic := by
  intro hacyclic
  exact (mgcNoBondCycle_iff_not_isCyclic hpath hbond hne hconn).mp
    ⟨hacyclic, hloop, hpar⟩
    ((mgcIsCyclic_iff_nonempty_bondCycle hbond Finset.univ).mpr ⟨c⟩)

end RawIncidence

end Boltzmann.Molecule

namespace Boltzmann.Combinatorics

open FiniteUndirectedMultigraph

universe w

/-! ## The two multigraph clauses cannot be dropped -/

/-- A simple graph on at most two vertices is acyclic: a cycle visits three
distinct vertices. -/
theorem mgcIsAcyclic_of_card_le_two {V : Type w} [Fintype V]
    (H : SimpleGraph V) (hcard : Fintype.card V ≤ 2) : H.IsAcyclic := by
  intro v c hc
  have hlen := hc.three_le_length
  have hnodup := hc.support_nodup.length_le_card
  rw [List.length_tail, SimpleGraph.Walk.length_support] at hnodup
  omega

/-- Two atoms joined by two distinct bonds: the bond multigraph of an
elementary recollision. -/
def mgcParallelPair : FiniteUndirectedMultigraph Bool Bool where
  endpoints := fun _ => Sym2.mk false true

/-- The elementary recollision is connected. -/
theorem mgcParallelPair_component_card :
    Fintype.card mgcParallelPair.Component = 1 := by
  rw [Fintype.card_eq_one_iff]
  refine ⟨mgcParallelPair.componentOf false, ?_⟩
  intro y
  refine Quotient.inductionOn y ?_
  intro x
  refine (mgcParallelPair.componentOf_eq_iff x false).mpr ?_
  cases x with
  | false => exact Relation.EqvGen.refl _
  | true => exact Relation.EqvGen.rel _ _ ⟨false, Sym2.eq_swap⟩

/-- The elementary recollision has circuit rank one. -/
theorem mgcParallelPair_circuitRank : mgcParallelPair.circuitRank = 1 := by
  unfold FiniteUndirectedMultigraph.circuitRank
  rw [mgcParallelPair_component_card, Fintype.card_bool]
  simp

/-- **The parallel-bond clause is needed.**  The simple graph of the
elementary recollision is a single edge, hence acyclic, while its circuit rank
is one.  So acyclicity of the simple bond graph alone does not imply a zero
recollision number. -/
theorem mgcParallelPair_isAcyclic :
    mgcParallelPair.simpleGraph.IsAcyclic :=
  mgcIsAcyclic_of_card_le_two _ (by rw [Fintype.card_bool])

/-- The closed walk of length two through the two parallel edges. -/
def mgcParallelPairWalk : mgcClosedWalk mgcParallelPair where
  length := 2
  length_pos := by omega
  vertex := fun i => match i with
    | 0 => false
    | 1 => true
    | _ => false
  edge := fun i => match i with
    | 0 => false
    | _ => true
  closed := rfl
  connects := by
    intro i hi
    cases i with
    | zero => exact rfl
    | succ j =>
        cases j with
        | zero => exact Sym2.eq_swap
        | succ k => exact absurd hi (by omega)
  noBacktrack := by
    intro i hi
    cases i with
    | zero => exact Bool.false_ne_true
    | succ j => exact absurd hi (by omega)

/-- One atom carrying one bond to itself: the bond multigraph of a loop
bond. -/
def mgcLoopVertex : FiniteUndirectedMultigraph Unit Unit where
  endpoints := fun _ => Sym2.mk () ()

/-- The loop bond molecule is connected. -/
theorem mgcLoopVertex_component_card :
    Fintype.card mgcLoopVertex.Component = 1 := by
  rw [Fintype.card_eq_one_iff]
  refine ⟨mgcLoopVertex.componentOf (), ?_⟩
  intro y
  refine Quotient.inductionOn y ?_
  intro x
  refine (mgcLoopVertex.componentOf_eq_iff x ()).mpr ?_
  exact Relation.EqvGen.refl _

/-- The loop bond has circuit rank one. -/
theorem mgcLoopVertex_circuitRank : mgcLoopVertex.circuitRank = 1 := by
  unfold FiniteUndirectedMultigraph.circuitRank
  rw [mgcLoopVertex_component_card, Fintype.card_unit]
  simp

/-- **The loop-bond clause is needed.**  A single loop has an edgeless simple
graph, hence acyclic, while its circuit rank is one. -/
theorem mgcLoopVertex_isAcyclic : mgcLoopVertex.simpleGraph.IsAcyclic :=
  mgcIsAcyclic_of_card_le_two _ (by rw [Fintype.card_unit]; omega)

/-- The closed walk of length one through the loop. -/
def mgcLoopVertexWalk : mgcClosedWalk mgcLoopVertex where
  length := 1
  length_pos := by omega
  vertex := fun _ => ()
  edge := fun _ => ()
  closed := rfl
  connects := fun _ _ => rfl
  noBacktrack := fun i hi => absurd hi (by omega)

end Boltzmann.Combinatorics
