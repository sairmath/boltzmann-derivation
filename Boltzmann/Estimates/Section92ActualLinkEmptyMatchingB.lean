module

public import Boltzmann.Estimates.Section92ActualLinkDeficitAbsorptionB
public import Boltzmann.Combinatorics.FiniteMultigraph

/-!
# The matching of the linked empty ends and the canonical unpaid ends

Locked arXiv:2408.07818v3: Definition 3.1(3) and Definition 3.20(1c) (printed
pp. 25–26, 31: "the initial link graph … is also a forest"), Definition
9.4(2b), (3f) (pp. 83–84), Proposition 10.1 (pp. 95–96) and the per-leaf (9.81)
(p. 90).

The initial links of the leaf target form a multigraph on its bottom ends.
Root every connected component (an initial-link tree) at a bottom end of a line
with atoms whenever the tree has one. Every other bottom end takes the first
link of a shortest path to its root; different bottom ends take different links
(the rooted-forest argument of `FiniteUndirectedMultigraph.rootedForestMap`,
with the chosen roots). Hence:

* every linked empty end that is not a root is matched to its own incident link
  (`matchedLinkB`, `matchedLinkB_injective`), and that link has an empty end, so
  it is not read by a link node (those read links between lines with atoms);
* the linked empty ends that are roots are exactly one per initial-link tree
  without any line with atoms (`canonicalUnpaidB`); they are the deficit of
  Definition 9.4(3f): `k` atom-free lines joined by `k − 1` links give `k` good
  empty ends and `k − 1` link factors.

## What is proved

* `prefRoot`, `exists_prefDescent`, `prefDescent_edge_injective`: rooted
  descents toward roots chosen in a preferred class, injective on non-roots.
* `not_isDiag_of_isForest_bottom`, `not_isDiag_of_member`: a source in `F` or
  `F^err` has no diagonal initial link (Definition 3.20(1c)), hence neither has
  the leaf target (`target_not_isDiag`).
* `matchedLinkB`, `mem_matchedLinkB`, `matchedLinkB_injective`: the matching.
* `canonicalUnpaidB`, `canonicalUnpaidB_good`, `canonicalUnpaidPartners`,
  `two_mul_canonicalUnpaid_le_linkedEmptyCount`,
  `two_mul_canonicalUnpaid_le_goodCount`, `two_mul_canonicalUnpaid_le_rho`:
  **the canonical deficit: twice the number of unpaid ends is at most the linked
  empty ends, the good count and `ρ`**, proved for every leaf of every per-leaf
  core of a source in `F` or `F^err`.
* `EmptyEndLedgerB.ofCanonicalUnpaid`: a ledger whose unpaid set is the
  canonical one, with its partner certificate
  (`UnpaidPartnersB`, `Section92ActualLinkDeficitAbsorptionB`).

## Nonclaims

No integral is bounded: that the terminal and the nodes produce the `ε^υ` of
every matched end (the empty–empty links at the terminal, the empty–partner
links at the partner's node or the terminal piece) is the analytic transfer of
the per-leaf route.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualLinkEmptyMatchingB

open Classical Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Combinatorics
open Boltzmann.Molecule.RawIncidence
open Proposition97Qualified
open Section92ActualLinkEmptyLedgerB Section92ActualLinkDeficitAbsorptionB
open MixedFixedRootComposition.Blocks
open scoped BigOperators

noncomputable section

/-! ## Rooted descents toward preferred roots -/

section Graph

variable {Vertex : Type*} {Edge : Type*} [Fintype Vertex] [Fintype Edge]
  (G : FiniteUndirectedMultigraph Vertex Edge) (Pref : Vertex → Prop)

/-- The root of a component: a preferred vertex of it when there is one, the
fixed representative otherwise. -/
def prefComponentRoot (c : G.Component) : Vertex :=
  if h : ∃ w, G.componentOf w = c ∧ Pref w then Classical.choose h
  else G.componentRepresentative c

/-- The root of the component of a vertex. -/
def prefRoot (v : Vertex) : Vertex :=
  prefComponentRoot G Pref (G.componentOf v)

theorem componentOf_prefComponentRoot (c : G.Component) :
    G.componentOf (prefComponentRoot G Pref c) = c := by
  unfold prefComponentRoot
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact Quotient.out_eq c

theorem prefRoot_same (v : Vertex) : G.SameComponent (prefRoot G Pref v) v :=
  (G.componentOf_eq_iff _ _).mp (componentOf_prefComponentRoot G Pref _)

theorem prefRoot_eq_of_same {v w : Vertex} (h : G.SameComponent v w) :
    prefRoot G Pref v = prefRoot G Pref w := by
  unfold prefRoot
  rw [(G.componentOf_eq_iff v w).mpr h]

/-- A component with a preferred vertex has a preferred root. -/
theorem pref_prefRoot {v w : Vertex} (h : G.SameComponent v w) (hw : Pref w) :
    Pref (prefRoot G Pref v) := by
  unfold prefRoot prefComponentRoot
  have ex : ∃ w', G.componentOf w' = G.componentOf v ∧ Pref w' :=
    ⟨w, (G.componentOf_eq_iff w v).mpr (Relation.EqvGen.symm _ _ h), hw⟩
  rw [dite_eq_left ex]
  exact (Classical.choose_spec ex).2

/-- One distance-decreasing step toward the preferred root. -/
structure PrefDescent (v : Vertex) where
  neighbor : Vertex
  adjacent : G.simpleGraph.Adj v neighbor
  closer :
    G.simpleGraph.dist neighbor (prefRoot G Pref v) < G.simpleGraph.dist v (prefRoot G Pref v)
  edge : Edge
  connects : G.Connects edge v neighbor

-- adapted from `FiniteUndirectedMultigraph.exists_edgeDescent` (the representative replaced by
-- the preferred root)
theorem exists_prefDescent (v : Vertex) (hv : v ≠ prefRoot G Pref v) :
    Nonempty (PrefDescent G Pref v) := by
  let root := prefRoot G Pref v
  have hreach : G.simpleGraph.Reachable v root :=
    (G.simpleGraph_reachable_iff v root).mpr (Relation.EqvGen.symm _ _ (prefRoot_same G Pref v))
  obtain ⟨path, hlength⟩ := hreach.exists_walk_length_eq_dist
  have hnonempty : ¬ path.Nil := SimpleGraph.Walk.not_nil_of_ne hv
  let neighbor := path.snd
  have hadj : G.simpleGraph.Adj v neighbor := path.adj_snd hnonempty
  have hcloser : G.simpleGraph.dist neighbor root < G.simpleGraph.dist v root := by
    have htail : G.simpleGraph.dist neighbor root ≤ path.tail.length :=
      SimpleGraph.dist_le path.tail
    have htailLength := path.length_tail_add_one hnonempty
    rw [hlength] at htailLength
    omega
  have hadjacent : G.Adjacent v neighbor := (G.simpleGraph_adj v neighbor).mp hadj |>.2
  rcases hadjacent with ⟨edge, hconnects⟩
  exact ⟨⟨neighbor, hadj, hcloser, edge, hconnects⟩⟩

/-- A deterministic step toward the preferred root. -/
def prefDescent (v : Vertex) (hv : v ≠ prefRoot G Pref v) : PrefDescent G Pref v :=
  Classical.choice (exists_prefDescent G Pref v hv)

-- adapted from the non-root case of `FiniteUndirectedMultigraph.rootedForestMap_injective`
/-- **Different non-roots take different edges.** -/
theorem prefDescent_edge_injective {v w : Vertex} (hv : v ≠ prefRoot G Pref v)
    (hw : w ≠ prefRoot G Pref w)
    (hedge : (prefDescent G Pref v hv).edge = (prefDescent G Pref w hw).edge) : v = w := by
  let descentFirst := prefDescent G Pref v hv
  let descentSecond := prefDescent G Pref w hw
  have hconnectsSecond : G.Connects descentFirst.edge w descentSecond.neighbor := by
    simpa [descentFirst, descentSecond, hedge] using descentSecond.connects
  rcases descentFirst.connects.order_eq_or_swap hconnectsSecond with hsame | hswap
  · exact hsame.1
  · have hadj : G.simpleGraph.Adj v w := by
      simpa only [descentFirst, hswap.2] using descentFirst.adjacent
    have hsameComponent : G.SameComponent v w :=
      (G.simpleGraph_reachable_iff v w).mp hadj.reachable
    have hroot : prefRoot G Pref v = prefRoot G Pref w := prefRoot_eq_of_same G Pref hsameComponent
    have hcloserFirst :
        G.simpleGraph.dist w (prefRoot G Pref v) < G.simpleGraph.dist v (prefRoot G Pref v) := by
      simpa only [descentFirst, hswap.2] using descentFirst.closer
    have hcloserSecond :
        G.simpleGraph.dist v (prefRoot G Pref w) < G.simpleGraph.dist w (prefRoot G Pref w) := by
      simpa only [descentSecond, hswap.1.symm] using descentSecond.closer
    rw [← hroot] at hcloserSecond
    omega

/-- **A forest has no loop**: a loop is never the descent edge of a non-root,
so the rooted-forest map misses it. -/
theorem not_loop_of_isForest (forest : G.IsForest) (edge : Edge) (v : Vertex) :
    G.endpoints edge ≠ Sym2.mk v v := by
  intro loop
  obtain ⟨x, hx⟩ := forest.2 (Sum.inl edge)
  by_cases hroot : x = G.vertexComponentRepresentative x
  · rw [G.rootedForestMap_of_representative x hroot] at hx
    cases hx
  · rw [G.rootedForestMap_of_nonrepresentative x hroot] at hx
    have hedge := Sum.inl.inj hx
    have connects := (G.edgeDescent x hroot).connects
    rw [hedge] at connects
    have pair : Sym2.mk x (G.edgeDescent x hroot).neighbor = Sym2.mk v v :=
      connects.symm.trans loop
    rcases Sym2.eq_iff.mp pair with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact (G.edgeDescent x hroot).adjacent.ne (h₁.trans h₂.symm)
    · exact (G.edgeDescent x hroot).adjacent.ne (h₁.trans h₂.symm)

end Graph

/-! ## No diagonal initial link -/

section Diagonal

/-- **A source whose bottom initial-link graph is a forest has no diagonal
initial link** (Definition 3.20(1c)). -/
theorem not_isDiag_of_isForest_bottom (data : MoleculeData) (h : data.WellFormed)
    (forest : data.BottomInitialLinkGraphIsForest h) (link : data.incidence.Link) :
    ¬ (data.links.linkEnds link).IsDiag := by
  intro diag
  have hLo : data.layers.bounds.ellLo = 1 := h.initialLinkWellFormed.ellLo_eq_one link
  have isEdge := data.isBottomInitialLinkEdge_of_ellLo_eq_one h hLo link
  let edge : data.BottomInitialLinkEdge h := ⟨link, isEdge⟩
  obtain ⟨first, second, joins, endpoints⟩ := data.bottomInitialLinkEndpoints_spec h edge
  obtain ⟨b, hb⟩ : ∃ b, data.links.linkEnds link = Sym2.mk b b := by
    induction hpair : data.links.linkEnds link using Sym2.inductionOn with
    | _ x y =>
        rw [hpair, Sym2.mk_isDiag_iff] at diag
        exact ⟨x, by rw [diag]⟩
  have lines : data.links.linkLines h.lineEndWellFormed link =
      Sym2.mk (data.incidence.lineOfEdge b.1) (data.incidence.lineOfEdge b.1) := by
    unfold InitialLinkData.linkLines
    rw [hb]
    rfl
  change data.links.linkLines h.lineEndWellFormed link = Sym2.mk first.1 second.1 at joins
  rw [lines] at joins
  have same : first = second := by
    rcases Sym2.eq_iff.mp joins with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Subtype.ext (h₁.symm.trans h₂)
    · exact Subtype.ext (h₂.symm.trans h₁)
  subst same
  exact not_loop_of_isForest (data.bottomInitialLinkMultigraph h) forest edge first endpoints

/-- A source in `F` or in bounded `F^err` has no diagonal initial link. -/
theorem not_isDiag_of_member {source : InitialGainMolecule}
    {parameters : MoleculeData.Definition320Parameters}
    (member : source.ExactIsFRepresentative parameters ∨
      source.ExactIsFErrorRepresentativeBounded parameters)
    (link : source.molecule.data.incidence.Link) :
    ¬ (source.molecule.data.links.linkEnds link).IsDiag := by
  have clauseC : source.molecule.data.ExactDefinition320ClauseC source.molecule.wellFormed := by
    rcases member with regular | error
    · exact regular.2.2.2.2.2.1
    · exact error.1.2.2.2.2.2.2.1
  exact not_isDiag_of_isForest_bottom _ _ clauseC.2 link

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **The leaf target has no diagonal initial link** when the source has none:
the deletion trace carries every link to a link with the image ends. -/
theorem target_not_isDiag (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (noDiagonal : ∀ link : source.molecule.data.incidence.Link,
      ¬ (source.molecule.data.links.linkEnds link).IsDiag)
    (link : (output.word.target leaf.1).incidence.Link) :
    ¬ ((output.word.target leaf.1).links.linkEnds link).IsDiag := by
  set trace := output.word.trace leaf.1
  obtain ⟨original, rfl⟩ := (q1218_actual_prefix_linkEquiv trace).surjective link
  rw [q1218_actual_prefix_linkEnds trace original,
    Sym2.isDiag_map (q1218_actual_prefix_bottomEndEquiv trace).injective]
  exact noDiagonal original

end Diagonal

/-! ## The matching of the linked empty ends -/

section Matching

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- The initial-link multigraph of the leaf target: its bottom ends and its link
identities. -/
def targetLinkGraphB (output : PerLeafCore constants input) (leaf : Leaf output.word) :
    FiniteUndirectedMultigraph (output.word.target leaf.1).incidence.BottomEnd
      (output.word.target leaf.1).incidence.Link :=
  ⟨(output.word.target leaf.1).links.linkEnds⟩

/-- A bottom end of a line with atoms (not an empty end): the preferred roots. -/
def AtomBearingB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (b : (output.word.target leaf.1).incidence.BottomEnd) : Prop :=
  (output.word.target leaf.1).incidence.edgeForm b.1 ≠ .emptyEnd

/-- The root of the initial-link tree of a bottom end, a line with atoms when the
tree has one. -/
def rootB (output : PerLeafCore constants input) (leaf : Leaf output.word) :
    (output.word.target leaf.1).incidence.BottomEnd →
      (output.word.target leaf.1).incidence.BottomEnd :=
  prefRoot (targetLinkGraphB output leaf) (AtomBearingB output leaf)

/-- A bottom end is linked: it is an end of an initial link of the leaf target. -/
def LinkedB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (b : (output.word.target leaf.1).incidence.BottomEnd) : Prop :=
  ∃ link, b ∈ (output.word.target leaf.1).links.linkEnds link

/-- **The matched link of a linked bottom end that is not a root**: the first
link of a shortest path to its root. -/
def matchedLinkB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (b : (output.word.target leaf.1).incidence.BottomEnd) (hb : b ≠ rootB output leaf b) :
    (output.word.target leaf.1).incidence.Link :=
  (prefDescent (targetLinkGraphB output leaf) (AtomBearingB output leaf) b hb).edge

/-- The matched link is incident to its bottom end. -/
theorem mem_matchedLinkB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (b : (output.word.target leaf.1).incidence.BottomEnd) (hb : b ≠ rootB output leaf b) :
    b ∈ (output.word.target leaf.1).links.linkEnds (matchedLinkB output leaf b hb) := by
  have connects := (prefDescent (targetLinkGraphB output leaf) (AtomBearingB output leaf) b
    hb).connects
  unfold FiniteUndirectedMultigraph.Connects at connects
  unfold matchedLinkB
  change b ∈ (targetLinkGraphB output leaf).endpoints _
  rw [connects]
  exact Sym2.mem_mk_left _ _

/-- **Different non-roots are matched to different links.** -/
theorem matchedLinkB_injective (output : PerLeafCore constants input) (leaf : Leaf output.word)
    {b b' : (output.word.target leaf.1).incidence.BottomEnd} (hb : b ≠ rootB output leaf b)
    (hb' : b' ≠ rootB output leaf b')
    (same : matchedLinkB output leaf b hb = matchedLinkB output leaf b' hb') : b = b' :=
  prefDescent_edge_injective _ _ hb hb' same

/-- **Every empty end of a tree with a line with atoms is matched**: its root is
a line with atoms. -/
theorem ne_rootB_of_atomBearing (output : PerLeafCore constants input) (leaf : Leaf output.word)
    {b w : (output.word.target leaf.1).incidence.BottomEnd}
    (empty : (output.word.target leaf.1).incidence.edgeForm b.1 = .emptyEnd)
    (same : (targetLinkGraphB output leaf).SameComponent b w) (atoms : AtomBearingB output leaf w) :
    b ≠ rootB output leaf b := by
  intro root
  have pref := pref_prefRoot (targetLinkGraphB output leaf) (AtomBearingB output leaf) same atoms
  change AtomBearingB output leaf (rootB output leaf b) at pref
  rw [← root] at pref
  exact pref empty

/-- A matched empty end's link has an empty end, so it is not read by a link
node (whose witnesses are port edges, on lines with atoms). -/
theorem matchedLinkB_has_empty_end (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (b : (output.word.target leaf.1).incidence.BottomEnd) (hb : b ≠ rootB output leaf b)
    (empty : (output.word.target leaf.1).incidence.edgeForm b.1 = .emptyEnd) :
    ∃ x ∈ (output.word.target leaf.1).links.linkEnds (matchedLinkB output leaf b hb),
      (output.word.target leaf.1).incidence.edgeForm x.1 = .emptyEnd :=
  ⟨b, mem_matchedLinkB output leaf b hb, empty⟩

end Matching

/-! ## The canonical unpaid ends -/

section Unpaid

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **The canonical unpaid ends**: the linked empty ends that are roots, one per
initial-link tree whose lines are all empty ends of the leaf target. -/
def canonicalUnpaidB (output : PerLeafCore constants input) (leaf : Leaf output.word) :
    Finset (output.word.target leaf.1).incidence.Edge :=
  ((Finset.univ : Finset (output.word.target leaf.1).incidence.BottomEnd).filter fun b =>
    (output.word.target leaf.1).incidence.edgeForm b.1 = .emptyEnd ∧ LinkedB output leaf b ∧
      b = rootB output leaf b).map (Function.Embedding.subtype _)

/-- The linked empty ends of the leaf target. -/
def linkedEmptyB (output : PerLeafCore constants input) (leaf : Leaf output.word) :
    Finset (output.word.target leaf.1).incidence.Edge :=
  ((Finset.univ : Finset (output.word.target leaf.1).incidence.BottomEnd).filter fun b =>
    (output.word.target leaf.1).incidence.edgeForm b.1 = .emptyEnd ∧
      LinkedB output leaf b).map (Function.Embedding.subtype _)

theorem mem_canonicalUnpaidB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (e : (output.word.target leaf.1).incidence.Edge) :
    e ∈ canonicalUnpaidB output leaf ↔ ∃ he : (output.word.target leaf.1).incidence.IsBottomEnd e,
      (output.word.target leaf.1).incidence.edgeForm e = .emptyEnd ∧
        LinkedB output leaf ⟨e, he⟩ ∧ (⟨e, he⟩ : (output.word.target leaf.1).incidence.BottomEnd) =
          rootB output leaf ⟨e, he⟩ := by
  unfold canonicalUnpaidB
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨b, prop, rfl⟩
    exact ⟨b.2, prop⟩
  · rintro ⟨he, prop⟩
    exact ⟨⟨e, he⟩, prop, rfl⟩

/-- **A linked empty end is a good empty end** (Definition 9.4(3f)). -/
theorem good_of_linked (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (b : (output.word.target leaf.1).incidence.BottomEnd)
    (empty : (output.word.target leaf.1).incidence.edgeForm b.1 = .emptyEnd)
    (linked : LinkedB output leaf b) :
    InitialGainGoodness.Component.IsGoodEmptyEnd (inheritedGain output.word leaf)
      (goodnessContext input output.word leaf) b.1 := by
  obtain ⟨link, member⟩ := linked
  left
  refine ⟨empty, (Sym2.Mem.other member).1, b.1, (Sym2.Mem.other member).1, link, b.2,
    (Sym2.Mem.other member).2, ?_, (output.word.target leaf.1).incidence.sameMaximalOvSegment_refl _,
    (output.word.target leaf.1).incidence.sameMaximalOvSegment_refl _⟩
  exact (Sym2.other_spec member).symm

theorem linkedEmptyB_subset_good (output : PerLeafCore constants input) (leaf : Leaf output.word) :
    linkedEmptyB output leaf ⊆ (output.word.target leaf.1).incidence.edgeFinset.filter fun edge =>
      InitialGainGoodness.Component.IsGoodEmptyEnd (inheritedGain output.word leaf)
        (goodnessContext input output.word leaf) edge := by
  intro e member
  unfold linkedEmptyB at member
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coe_subtype] at member
  obtain ⟨b, ⟨empty, linked⟩, rfl⟩ := member
  rw [Finset.mem_filter]
  exact ⟨by simp [RawIncidence.edgeFinset], good_of_linked output leaf b empty linked⟩

/-- The canonical unpaid ends are linked empty ends. -/
theorem canonicalUnpaidB_subset (output : PerLeafCore constants input) (leaf : Leaf output.word) :
    canonicalUnpaidB output leaf ⊆ linkedEmptyB output leaf := by
  intro e member
  obtain ⟨he, empty, linked, -⟩ := (mem_canonicalUnpaidB output leaf e).mp member
  unfold linkedEmptyB
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coe_subtype]
  exact ⟨⟨e, he⟩, ⟨empty, linked⟩, rfl⟩

/-- **A canonical unpaid end is a good empty end.** -/
theorem canonicalUnpaidB_good (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (e : (output.word.target leaf.1).incidence.Edge) (member : e ∈ canonicalUnpaidB output leaf) :
    (output.word.target leaf.1).incidence.edgeForm e = .emptyEnd ∧
      InitialGainGoodness.Component.IsGoodEmptyEnd (inheritedGain output.word leaf)
        (goodnessContext input output.word leaf) e := by
  obtain ⟨he, empty, linked, -⟩ := (mem_canonicalUnpaidB output leaf e).mp member
  exact ⟨empty, good_of_linked output leaf ⟨e, he⟩ empty linked⟩

/-- **Every linked empty end outside the canonical unpaid set is matched** to
its own incident link. -/
theorem matched_of_not_canonicalUnpaid (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (b : (output.word.target leaf.1).incidence.BottomEnd)
    (empty : (output.word.target leaf.1).incidence.edgeForm b.1 = .emptyEnd)
    (linked : LinkedB output leaf b) (notUnpaid : b.1 ∉ canonicalUnpaidB output leaf) :
    b ≠ rootB output leaf b := by
  intro root
  exact notUnpaid ((mem_canonicalUnpaidB output leaf b.1).mpr ⟨b.2, empty, linked, root⟩)

/-- The other end of a link at a canonical unpaid end: its partner. -/
def unpaidPartnerB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (e : (output.word.target leaf.1).incidence.Edge) :
    (output.word.target leaf.1).incidence.Edge :=
  if h : ∃ (he : (output.word.target leaf.1).incidence.IsBottomEnd e) (link :
      (output.word.target leaf.1).incidence.Link),
      (⟨e, he⟩ : (output.word.target leaf.1).incidence.BottomEnd) ∈
        (output.word.target leaf.1).links.linkEnds link then
    (Sym2.Mem.other (Classical.choose_spec (Classical.choose_spec h))).1
  else e

/-- **The canonical unpaid ends have a partner certificate**: the other end `w`
of a link at an unpaid root `r` is a different (no diagonal link) linked empty
end of the same atom-free tree, hence not a root; different roots lie in
different trees. -/
def canonicalUnpaidPartners (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (noDiagonal : ∀ link : (output.word.target leaf.1).incidence.Link,
      ¬ ((output.word.target leaf.1).links.linkEnds link).IsDiag)
    {select : ℕ → Bool} (ledger : EmptyEndLedgerB output leaf select)
    (unpaidEq : ledger.unpaid = canonicalUnpaidB output leaf) : UnpaidPartnersB ledger := by
  -- the data at an unpaid end
  have spec : ∀ e ∈ canonicalUnpaidB output leaf,
      ∃ (he : (output.word.target leaf.1).incidence.IsBottomEnd e)
        (w : (output.word.target leaf.1).incidence.BottomEnd),
        w.1 = unpaidPartnerB output leaf e ∧ w ≠ ⟨e, he⟩ ∧
        (targetLinkGraphB output leaf).SameComponent ⟨e, he⟩ w ∧ LinkedB output leaf w ∧
        (⟨e, he⟩ : (output.word.target leaf.1).incidence.BottomEnd) = rootB output leaf ⟨e, he⟩ ∧
        (output.word.target leaf.1).incidence.edgeForm e = .emptyEnd := by
    intro e member
    obtain ⟨he, empty, linked, root⟩ := (mem_canonicalUnpaidB output leaf e).mp member
    have h : ∃ (he : (output.word.target leaf.1).incidence.IsBottomEnd e) (link :
        (output.word.target leaf.1).incidence.Link),
        (⟨e, he⟩ : (output.word.target leaf.1).incidence.BottomEnd) ∈
          (output.word.target leaf.1).links.linkEnds link := ⟨he, linked⟩
    set link := Classical.choose (Classical.choose_spec h) with linkDef
    have mem : (⟨e, Classical.choose h⟩ : (output.word.target leaf.1).incidence.BottomEnd) ∈
        (output.word.target leaf.1).links.linkEnds link := Classical.choose_spec
          (Classical.choose_spec h)
    have heq : (⟨e, Classical.choose h⟩ : (output.word.target leaf.1).incidence.BottomEnd) =
        ⟨e, he⟩ := rfl
    rw [heq] at mem
    set w := Sym2.Mem.other mem with wDef
    have pair : (output.word.target leaf.1).links.linkEnds link = Sym2.mk ⟨e, he⟩ w :=
      (Sym2.other_spec mem).symm
    refine ⟨he, w, ?_, ?_, ?_, ⟨link, ?_⟩, root, empty⟩
    · unfold unpaidPartnerB
      rw [dite_eq_left h]
    · intro same
      apply noDiagonal link
      rw [pair, same]
      exact Sym2.mk_isDiag_iff.mpr rfl
    · exact Relation.EqvGen.rel _ _ ⟨link, pair⟩
    · rw [pair]
      exact Sym2.mem_mk_right _ _
  refine ⟨unpaidPartnerB output leaf, ?_, ?_, ?_⟩
  · intro e he e' he' same
    rw [Finset.mem_coe, unpaidEq] at he he'
    obtain ⟨hb, w, wEq, -, sameW, -, root, -⟩ := spec e he
    obtain ⟨hb', w', wEq', -, sameW', -, root', -⟩ := spec e' he'
    have ww : w = w' := Subtype.ext (wEq.trans (same.trans wEq'.symm))
    subst ww
    have component : (targetLinkGraphB output leaf).SameComponent ⟨e, hb⟩ ⟨e', hb'⟩ :=
      Relation.EqvGen.trans _ _ _ sameW (Relation.EqvGen.symm _ _ sameW')
    have roots := prefRoot_eq_of_same (targetLinkGraphB output leaf) (AtomBearingB output leaf)
      component
    change rootB output leaf ⟨e, hb⟩ = rootB output leaf ⟨e', hb'⟩ at roots
    rw [← root, ← root'] at roots
    exact congrArg Subtype.val roots
  · intro e he
    rw [unpaidEq] at he
    obtain ⟨hb, w, wEq, -, sameW, linkedW, root, empty⟩ := spec e he
    rw [← wEq]
    -- the partner is an empty end: the root of its tree is an empty end
    have wEmpty : (output.word.target leaf.1).incidence.edgeForm w.1 = .emptyEnd := by
      by_contra notEmpty
      exact ne_rootB_of_atomBearing output leaf empty sameW notEmpty root
    exact good_of_linked output leaf w wEmpty linkedW
  · intro e he
    rw [unpaidEq] at he ⊢
    obtain ⟨hb, w, wEq, wne, sameW, -, root, -⟩ := spec e he
    rw [← wEq]
    intro wUnpaid
    obtain ⟨hw, -, -, rootW⟩ := (mem_canonicalUnpaidB output leaf w.1).mp wUnpaid
    have roots := prefRoot_eq_of_same (targetLinkGraphB output leaf) (AtomBearingB output leaf)
      sameW
    change rootB output leaf ⟨e, hb⟩ = rootB output leaf w at roots
    have wroot : w = rootB output leaf w := by
      have : (⟨w.1, hw⟩ : (output.word.target leaf.1).incidence.BottomEnd) = w := rfl
      rw [this] at rootW
      exact rootW
    exact wne (wroot.trans (roots.symm.trans root.symm))

/-- **Twice the canonical deficit is at most the linked empty ends.** -/
theorem two_mul_canonicalUnpaid_le_linkedEmptyCount (output : PerLeafCore constants input)
    (leaf : Leaf output.word)
    (noDiagonal : ∀ link : (output.word.target leaf.1).incidence.Link,
      ¬ ((output.word.target leaf.1).links.linkEnds link).IsDiag) :
    2 * (canonicalUnpaidB output leaf).card ≤ (linkedEmptyB output leaf).card := by
  classical
  -- the partners of the unpaid ends are linked empty ends outside the unpaid set
  let ledger : EmptyEndLedgerB output leaf (fun _ => false) :=
    { relocated := ∅
      payer := fun _ => 0
      unpaid := canonicalUnpaidB output leaf
      disjoint := Finset.disjoint_empty_left _
      goodEmpty := fun e member => by
        rw [Finset.empty_union] at member
        exact canonicalUnpaidB_good output leaf e member
      beforeTerminal := fun e member => absurd member (Finset.notMem_empty e) }
  let partners := canonicalUnpaidPartners output leaf noDiagonal ledger rfl
  have disjoint : Disjoint (canonicalUnpaidB output leaf)
      ((canonicalUnpaidB output leaf).image partners.partner) := by
    rw [Finset.disjoint_right]
    intro f member
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp member
    exact partners.fresh e he
  have imageCard : ((canonicalUnpaidB output leaf).image partners.partner).card =
      (canonicalUnpaidB output leaf).card :=
    Finset.card_image_of_injOn partners.injOn
  have subset : canonicalUnpaidB output leaf ∪
      (canonicalUnpaidB output leaf).image partners.partner ⊆ linkedEmptyB output leaf := by
    intro f member
    rcases Finset.mem_union.mp member with unpaid | image
    · exact canonicalUnpaidB_subset output leaf unpaid
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp image
      -- the partner is a linked empty end
      obtain ⟨hb, empty, linked, root⟩ := (mem_canonicalUnpaidB output leaf e).mp he
      have h : ∃ (he : (output.word.target leaf.1).incidence.IsBottomEnd e) (link :
          (output.word.target leaf.1).incidence.Link),
          (⟨e, he⟩ : (output.word.target leaf.1).incidence.BottomEnd) ∈
            (output.word.target leaf.1).links.linkEnds link := ⟨hb, linked⟩
      set link := Classical.choose (Classical.choose_spec h) with linkDef
      have mem : (⟨e, Classical.choose h⟩ : (output.word.target leaf.1).incidence.BottomEnd) ∈
          (output.word.target leaf.1).links.linkEnds link := Classical.choose_spec
            (Classical.choose_spec h)
      set w := Sym2.Mem.other mem with wDef
      have pair : (output.word.target leaf.1).links.linkEnds link =
          Sym2.mk ⟨e, Classical.choose h⟩ w := (Sym2.other_spec mem).symm
      have partnerEq : partners.partner e = w.1 := by
        change unpaidPartnerB output leaf e = w.1
        unfold unpaidPartnerB
        rw [dite_eq_left h]
      have sameW : (targetLinkGraphB output leaf).SameComponent ⟨e, hb⟩ w :=
        Relation.EqvGen.rel _ _ ⟨link, pair⟩
      have wEmpty : (output.word.target leaf.1).incidence.edgeForm w.1 = .emptyEnd := by
        by_contra notEmpty
        exact ne_rootB_of_atomBearing output leaf empty sameW notEmpty root
      rw [partnerEq]
      unfold linkedEmptyB
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coe_subtype]
      refine ⟨w, ⟨wEmpty, link, ?_⟩, rfl⟩
      rw [pair]
      exact Sym2.mem_mk_right _ _
  have bound := Finset.card_le_card subset
  rw [Finset.card_union_of_disjoint disjoint, imageCard] at bound
  omega

/-- The linked empty ends are good empty ends. -/
theorem linkedEmptyCount_le_goodEmptyCount (output : PerLeafCore constants input)
    (leaf : Leaf output.word) :
    (linkedEmptyB output leaf).card ≤ goodEmptyCount input output.word leaf := by
  unfold goodEmptyCount
  exact Finset.card_le_card (linkedEmptyB_subset_good output leaf)

/-- **Twice the canonical deficit is at most the good count.** -/
theorem two_mul_canonicalUnpaid_le_goodCount (output : PerLeafCore constants input)
    (leaf : Leaf output.word)
    (noDiagonal : ∀ link : (output.word.target leaf.1).incidence.Link,
      ¬ ((output.word.target leaf.1).links.linkEnds link).IsDiag) :
    2 * (canonicalUnpaidB output leaf).card ≤ goodCount input output.word leaf := by
  have first := two_mul_canonicalUnpaid_le_linkedEmptyCount output leaf noDiagonal
  have second := linkedEmptyCount_le_goodEmptyCount output leaf
  unfold goodCount
  omega

/-- **Twice the canonical deficit is at most `ρ`.** -/
theorem two_mul_canonicalUnpaid_le_rho (output : PerLeafCore constants input)
    (leaf : Leaf output.word)
    (noDiagonal : ∀ link : (output.word.target leaf.1).incidence.Link,
      ¬ ((output.word.target leaf.1).links.linkEnds link).IsDiag) :
    2 * (canonicalUnpaidB output leaf).card ≤ source.definition71Rho :=
  ((two_mul_canonicalUnpaid_le_linkedEmptyCount output leaf noDiagonal).trans
    (linkedEmptyCount_le_goodEmptyCount output leaf)).trans (goodEmptyCount_le_rho output leaf)

/-- **The canonical deficit bounds for an actual source** in `F` or bounded
`F^err`: Definition 3.20(1c) excludes diagonal links, so twice the canonical
deficit of every leaf is at most the good count and at most `ρ`. -/
theorem canonicalUnpaid_bounds_of_member (output : PerLeafCore constants input)
    (leaf : Leaf output.word) {parameters : MoleculeData.Definition320Parameters}
    (member : source.ExactIsFRepresentative parameters ∨
      source.ExactIsFErrorRepresentativeBounded parameters) :
    2 * (canonicalUnpaidB output leaf).card ≤ goodCount input output.word leaf ∧
      2 * (canonicalUnpaidB output leaf).card ≤ source.definition71Rho := by
  have noDiagonal := target_not_isDiag output leaf (not_isDiag_of_member member)
  exact ⟨two_mul_canonicalUnpaid_le_goodCount output leaf noDiagonal,
    two_mul_canonicalUnpaid_le_rho output leaf noDiagonal⟩

end Unpaid

/-! ## The ledger with the canonical unpaid ends -/

section CanonicalLedger

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **A ledger whose unpaid set is the canonical one**, for any relocated ends
(good empty ends outside it, each with a payer before the terminal). -/
def EmptyEndLedgerB.ofCanonicalUnpaid (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (relocated : Finset (output.word.target leaf.1).incidence.Edge)
    (payer : (output.word.target leaf.1).incidence.Edge → ℕ)
    (disjoint : Disjoint relocated (canonicalUnpaidB output leaf))
    (goodRelocated : ∀ e ∈ relocated,
      (output.word.target leaf.1).incidence.edgeForm e = .emptyEnd ∧
        InitialGainGoodness.Component.IsGoodEmptyEnd (inheritedGain output.word leaf)
          (goodnessContext input output.word leaf) e)
    (beforeTerminal : ∀ e ∈ relocated,
      payer e < (refinePlanB select (outputMolecule output.word leaf)).length - 1) :
    EmptyEndLedgerB output leaf select where
  relocated := relocated
  payer := payer
  unpaid := canonicalUnpaidB output leaf
  disjoint := disjoint
  goodEmpty := fun e member => by
    rcases Finset.mem_union.mp member with r | u
    · exact goodRelocated e r
    · exact canonicalUnpaidB_good output leaf e u
  beforeTerminal := beforeTerminal

/-- **The deficit of the canonical ledger satisfies both side conditions of the
absorption** (`exists_whole_rate_numeric_absorption_deficit`), proved for every
leaf of an actual source in `F` or bounded `F^err`. -/
theorem ofCanonicalUnpaid_deficit_bounds (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (relocated : Finset (output.word.target leaf.1).incidence.Edge)
    (payer : (output.word.target leaf.1).incidence.Edge → ℕ)
    (disjoint : Disjoint relocated (canonicalUnpaidB output leaf))
    (goodRelocated : ∀ e ∈ relocated,
      (output.word.target leaf.1).incidence.edgeForm e = .emptyEnd ∧
        InitialGainGoodness.Component.IsGoodEmptyEnd (inheritedGain output.word leaf)
          (goodnessContext input output.word leaf) e)
    (beforeTerminal : ∀ e ∈ relocated,
      payer e < (refinePlanB select (outputMolecule output.word leaf)).length - 1)
    {parameters : MoleculeData.Definition320Parameters}
    (member : source.ExactIsFRepresentative parameters ∨
      source.ExactIsFErrorRepresentativeBounded parameters) :
    2 * (EmptyEndLedgerB.ofCanonicalUnpaid output leaf select relocated payer disjoint
        goodRelocated beforeTerminal).unpaid.card ≤ goodCount input output.word leaf ∧
      2 * (EmptyEndLedgerB.ofCanonicalUnpaid output leaf select relocated payer disjoint
        goodRelocated beforeTerminal).unpaid.card ≤ source.definition71Rho :=
  canonicalUnpaid_bounds_of_member output leaf member

end CanonicalLedger

end

end Boltzmann.Estimates.Section92ActualLinkEmptyMatchingB
