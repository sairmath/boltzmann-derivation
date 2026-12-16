module

public import Boltzmann.Combinatorics.PenroseExpansion
public import Boltzmann.Molecule.CumulantFormula
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# A coherent conditional Penrose support carrier around equation (5.79)

Printed equation (5.79) on page 55 uses a possible-edge carrier `E`, a
selected carrier `L2`, its endpoint support `p(L2)`, and the relation
`H1 union p(L2) = H0`.  The printed pair notation does not decide an
ordered-versus-unordered representation.  This module therefore exposes an
explicit conditional unordered boundary rather than silently selecting a
paper convention.

An `Equation579UnorderedEdgeRealization H1 E` is one equivalence from all
abstract edges in `E` to all non-diagonal unordered pairs in the literal
complement `[s] \ H1`.  The target is the edge set of the complete simple
graph on `PaperComplementLabel s H1`.  Consequently every certified output
of one `PenroseMapSpecification E Forest` inherits endpoints from the same
whole-`E` equivalence through `selected_subset`; endpoint assignments cannot
vary independently with the output.

For a certified output the module constructs the selected simple graph,
proves an exact equivalence between its edge set and the abstract selected
subtype, defines the finite natural-label support `p(L2)`, and identifies its
membership exactly with the transported support of that graph.  It then
constructs the canonical conditional candidate `H0 = H1 union p(L2)`, proves
the corresponding equality criterion for an arbitrary supplied `H0`, and
reindexes any commutative selected-edge product across the exact graph-edge
equivalence.

The unordered realization is an input, not a theorem about the paper's edge
notation.  This module does not construct it or prove that a source edge set
has the required cardinality.  It does not choose `E`, a Penrose map, an
output, a physical event, the paper's `L2`, the unsubscripted tensor carrier
`H` in (5.79), or a pre-existing paper `H0`.  The arbitrary-`H0` theorem is an
iff with the canonical candidate, not an existence assertion.

The derived graph is not proved to be a forest, acyclic, spanning on the
ambient complement, or free of isolated ambient vertices.  In particular,
this module neither resolves the source's singleton/no-isolated carrier
issue nor supplies a forest realization.  It does not identify a full
equation-(5.79) summand, construct the external or cross-interaction factors,
repair the non-strict contact boundary pointwise, establish an integral or
summability estimate, prove an initial cumulant bound or Proposition 5.18,
or derive a zero-time correlation rate.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Combinatorics Boltzmann.Molecule
open scoped BigOperators

noncomputable section

set_option autoImplicit false

/-- A coherent conditional unordered-endpoint interpretation of the whole
possible-edge set `E` on `[s] \ H1`.

The target is the edge set of the complete simple graph, hence exactly the
non-diagonal unordered pairs of complement labels. -/
structure Equation579UnorderedEdgeRealization
    {s : ℕ} (H1 : PaperLabelSubset s)
    {Edge : Type*} [DecidableEq Edge] (E : Finset Edge) where
  edgeEquiv :
    {edge : Edge // edge ∈ E} ≃
      (⊤ : SimpleGraph (PaperComplementLabel s H1.1)).edgeSet

namespace Equation579UnorderedEdgeRealization

variable {s : ℕ} {H1 : PaperLabelSubset s}
variable {Edge Forest : Type*} [DecidableEq Edge] [DecidableEq Forest]
variable {E : Finset Edge}

private def edgeEndpoints
    (realization : Equation579UnorderedEdgeRealization H1 E)
    (edge : {edge : Edge // edge ∈ E}) :
    Sym2 (PaperComplementLabel s H1.1) :=
  (realization.edgeEquiv edge).1

private theorem edgeEndpoints_not_isDiag
    (realization : Equation579UnorderedEdgeRealization H1 E)
    (edge : {edge : Edge // edge ∈ E}) :
    ¬ (realization.edgeEndpoints edge).IsDiag :=
  (⊤ : SimpleGraph (PaperComplementLabel s H1.1)).not_isDiag_of_mem_edgeSet
    (realization.edgeEquiv edge).2

private def selectedEdgeInE
    (specification : PenroseMapSpecification E Forest)
    (F : {output : Forest // output ∈ specification.range E})
    (edge : {edge : Edge // edge ∈ specification.selected F.1}) :
    {edge : Edge // edge ∈ E} :=
  ⟨edge.1, specification.selected_subset F.1 F.2 edge.2⟩

private def selectedEdgeEndpoints
    (realization : Equation579UnorderedEdgeRealization H1 E)
    (specification : PenroseMapSpecification E Forest)
    (F : {output : Forest // output ∈ specification.range E})
    (edge : {edge : Edge // edge ∈ specification.selected F.1}) :
    Sym2 (PaperComplementLabel s H1.1) :=
  realization.edgeEndpoints (selectedEdgeInE specification F edge)

private theorem selectedEdgeEndpoints_not_isDiag
    (realization : Equation579UnorderedEdgeRealization H1 E)
    (specification : PenroseMapSpecification E Forest)
    (F : {output : Forest // output ∈ specification.range E})
    (edge : {edge : Edge // edge ∈ specification.selected F.1}) :
    ¬ (realization.selectedEdgeEndpoints specification F edge).IsDiag :=
  realization.edgeEndpoints_not_isDiag
    (selectedEdgeInE specification F edge)

private def selectedEdgeEmbedding
    (realization : Equation579UnorderedEdgeRealization H1 E)
    (specification : PenroseMapSpecification E Forest)
    (F : {output : Forest // output ∈ specification.range E}) :
    {edge : Edge // edge ∈ specification.selected F.1} ↪
      Sym2 (PaperComplementLabel s H1.1) where
  toFun := realization.selectedEdgeEndpoints specification F
  inj' := by
    intro edge edge' heq
    have heqTarget :
        realization.edgeEquiv (selectedEdgeInE specification F edge) =
          realization.edgeEquiv (selectedEdgeInE specification F edge') :=
      Subtype.ext heq
    have heqE := realization.edgeEquiv.injective heqTarget
    have hval : edge.1 = edge'.1 :=
      congrArg
        (fun wholeEdge : {edge : Edge // edge ∈ E} ↦ wholeEdge.1)
        heqE
    exact Subtype.ext hval

private noncomputable def selectedConcreteEdges
    (realization : Equation579UnorderedEdgeRealization H1 E)
    (specification : PenroseMapSpecification E Forest)
    (F : {output : Forest // output ∈ specification.range E}) :
    Finset (Sym2 (PaperComplementLabel s H1.1)) :=
  (Finset.univ :
      Finset {edge : Edge // edge ∈ specification.selected F.1}).map
    (realization.selectedEdgeEmbedding specification F)

private theorem selectedConcreteEdges_not_isDiag
    (realization : Equation579UnorderedEdgeRealization H1 E)
    (specification : PenroseMapSpecification E Forest)
    (F : {output : Forest // output ∈ specification.range E})
    {edge : Sym2 (PaperComplementLabel s H1.1)}
    (hedge : edge ∈ realization.selectedConcreteEdges specification F) :
    ¬ edge.IsDiag := by
  classical
  obtain ⟨abstractEdge, habstractEdge, rfl⟩ := Finset.mem_map.mp hedge
  exact realization.selectedEdgeEndpoints_not_isDiag specification F abstractEdge

/-- The simple graph induced by the concrete images of one certified
output's selected abstract edges. -/
noncomputable def selectedGraph
    (realization : Equation579UnorderedEdgeRealization H1 E)
    (specification : PenroseMapSpecification E Forest)
    (F : {output : Forest // output ∈ specification.range E}) :
    SimpleGraph (PaperComplementLabel s H1.1) :=
  SimpleGraph.fromEdgeSet
    (realization.selectedConcreteEdges specification F :
      Set (Sym2 (PaperComplementLabel s H1.1)))

private theorem selectedGraph_edgeSet
    (realization : Equation579UnorderedEdgeRealization H1 E)
    (specification : PenroseMapSpecification E Forest)
    (F : {output : Forest // output ∈ specification.range E}) :
    (realization.selectedGraph specification F).edgeSet =
      (realization.selectedConcreteEdges specification F :
        Set (Sym2 (PaperComplementLabel s H1.1))) := by
  classical
  rw [selectedGraph, SimpleGraph.edgeSet_fromEdgeSet]
  ext edge
  constructor
  · intro hedge
    exact hedge.1
  · intro hedge
    exact ⟨hedge,
      realization.selectedConcreteEdges_not_isDiag specification F hedge⟩

/-- One certified output's abstract selected-edge subtype is exactly the edge
set of its derived selected graph.  The endpoints are inherited from the
single whole-`E` realization. -/
noncomputable def selectedEdgeEquiv
    (realization : Equation579UnorderedEdgeRealization H1 E)
    (specification : PenroseMapSpecification E Forest)
    (F : {output : Forest // output ∈ specification.range E}) :
    {edge : Edge // edge ∈ specification.selected F.1} ≃
      (realization.selectedGraph specification F).edgeSet := by
  classical
  let toConcrete :
      {edge : Edge // edge ∈ specification.selected F.1} →
        (realization.selectedGraph specification F).edgeSet :=
    fun edge ↦
      ⟨realization.selectedEdgeEndpoints specification F edge, by
        rw [realization.selectedGraph_edgeSet specification F]
        exact Finset.mem_map.mpr ⟨edge, Finset.mem_univ edge, rfl⟩⟩
  refine Equiv.ofBijective toConcrete ⟨?_, ?_⟩
  · intro edge edge' heq
    exact (realization.selectedEdgeEmbedding specification F).injective
      (congrArg
        (fun concreteEdge :
          (realization.selectedGraph specification F).edgeSet ↦
            concreteEdge.1)
        heq)
  · intro concreteEdge
    have hedgeSet :
        concreteEdge.1 ∈
          (realization.selectedConcreteEdges specification F :
            Set (Sym2 (PaperComplementLabel s H1.1))) := by
      rw [← realization.selectedGraph_edgeSet specification F]
      exact concreteEdge.2
    have hedge :
        concreteEdge.1 ∈ realization.selectedConcreteEdges specification F :=
      hedgeSet
    obtain ⟨abstractEdge, habstractEdge, heq⟩ := Finset.mem_map.mp hedge
    refine ⟨abstractEdge, Subtype.ext ?_⟩
    exact heq

/-- The finite natural-label endpoint support `p(L2)` of one certified
output. -/
noncomputable def particleSupport
    (realization : Equation579UnorderedEdgeRealization H1 E)
    (specification : PenroseMapSpecification E Forest)
    (F : {output : Forest // output ∈ specification.range E}) : Finset ℕ :=
  (Finset.univ :
      Finset {edge : Edge // edge ∈ specification.selected F.1}).biUnion
    fun edge ↦
      (realization.selectedEdgeEndpoints specification F edge).toFinset.image
        fun vertex : PaperComplementLabel s H1.1 ↦ vertex.1

private theorem mem_particleSupport_iff
    (realization : Equation579UnorderedEdgeRealization H1 E)
    (specification : PenroseMapSpecification E Forest)
    (F : {output : Forest // output ∈ specification.range E})
    (label : ℕ) :
    label ∈ realization.particleSupport specification F ↔
      ∃ edge : {edge : Edge // edge ∈ specification.selected F.1},
        ∃ vertex : PaperComplementLabel s H1.1,
          vertex ∈
              (realization.selectedEdgeEndpoints specification F edge).toFinset ∧
            vertex.1 = label := by
  classical
  simp [particleSupport]

private theorem mem_selectedGraph_support_iff
    (realization : Equation579UnorderedEdgeRealization H1 E)
    (specification : PenroseMapSpecification E Forest)
    (F : {output : Forest // output ∈ specification.range E})
    (vertex : PaperComplementLabel s H1.1) :
    vertex ∈ (realization.selectedGraph specification F).support ↔
      ∃ edge : {edge : Edge // edge ∈ specification.selected F.1},
        vertex ∈
          (realization.selectedEdgeEndpoints specification F edge).toFinset := by
  classical
  constructor
  · rintro ⟨other, hadj⟩
    have hedgeGraph :
        s(vertex, other) ∈
          (realization.selectedGraph specification F).edgeSet :=
      hadj
    have hedgeSet :
        s(vertex, other) ∈
          (realization.selectedConcreteEdges specification F :
            Set (Sym2 (PaperComplementLabel s H1.1))) := by
      rw [← realization.selectedGraph_edgeSet specification F]
      exact hedgeGraph
    have hedgeConcrete :
        s(vertex, other) ∈
          realization.selectedConcreteEdges specification F :=
      hedgeSet
    obtain ⟨abstractEdge, habstractEdge, heq⟩ :=
      Finset.mem_map.mp hedgeConcrete
    refine ⟨abstractEdge, ?_⟩
    rw [show realization.selectedEdgeEndpoints specification F abstractEdge =
      s(vertex, other) from heq]
    simp
  · rintro ⟨abstractEdge, hvertex⟩
    have hedgeConcrete :
        realization.selectedEdgeEndpoints specification F abstractEdge ∈
          realization.selectedConcreteEdges specification F :=
      Finset.mem_map.mpr
        ⟨abstractEdge, Finset.mem_univ abstractEdge, rfl⟩
    have hedgeSet :
        realization.selectedEdgeEndpoints specification F abstractEdge ∈
          (realization.selectedConcreteEdges specification F :
            Set (Sym2 (PaperComplementLabel s H1.1))) :=
      hedgeConcrete
    have hedgeGraph :
        realization.selectedEdgeEndpoints specification F abstractEdge ∈
          (realization.selectedGraph specification F).edgeSet := by
      rw [realization.selectedGraph_edgeSet specification F]
      exact hedgeSet
    rw [Sym2.mem_toFinset] at hvertex
    obtain ⟨other, heq⟩ := Sym2.mem_iff_exists.mp hvertex
    refine ⟨other, ?_⟩
    rw [heq] at hedgeGraph
    exact hedgeGraph

/-- A natural label is in the endpoint-union support `p(L2)` exactly when it
is the value of a complement vertex in the support of the derived selected
graph. -/
theorem mem_particleSupport_iff_exists_mem_selectedGraph_support
    (realization : Equation579UnorderedEdgeRealization H1 E)
    (specification : PenroseMapSpecification E Forest)
    (F : {output : Forest // output ∈ specification.range E})
    (label : ℕ) :
    label ∈ realization.particleSupport specification F ↔
      ∃ vertex : PaperComplementLabel s H1.1,
        vertex.1 = label ∧
          vertex ∈ (realization.selectedGraph specification F).support := by
  rw [realization.mem_particleSupport_iff specification F]
  constructor
  · rintro ⟨edge, vertex, hvertex, hvalue⟩
    refine ⟨vertex, hvalue, ?_⟩
    exact
      (realization.mem_selectedGraph_support_iff specification F vertex).mpr
        ⟨edge, hvertex⟩
  · rintro ⟨vertex, hvalue, hvertex⟩
    obtain ⟨edge, hedge⟩ :=
      (realization.mem_selectedGraph_support_iff specification F vertex).mp
        hvertex
    exact ⟨edge, vertex, hedge, hvalue⟩

private theorem particleSupport_subset_paperParticleLabelSet
    (realization : Equation579UnorderedEdgeRealization H1 E)
    (specification : PenroseMapSpecification E Forest)
    (F : {output : Forest // output ∈ specification.range E}) :
    realization.particleSupport specification F ⊆ paperParticleLabelSet s := by
  intro label hlabel
  obtain ⟨edge, vertex, hvertex, rfl⟩ :=
    (realization.mem_particleSupport_iff specification F label).mp hlabel
  exact vertex.2.1

/-- `H1` is disjoint from the transported endpoint support because all
whole-`E` endpoints lie in `[s] \ H1`. -/
theorem disjoint_H1_particleSupport
    (realization : Equation579UnorderedEdgeRealization H1 E)
    (specification : PenroseMapSpecification E Forest)
    (F : {output : Forest // output ∈ specification.range E}) :
    Disjoint H1.1 (realization.particleSupport specification F) := by
  rw [Finset.disjoint_left]
  intro label hlabelH1 hlabelSupport
  obtain ⟨edge, vertex, hvertex, hvalue⟩ :=
    (realization.mem_particleSupport_iff specification F label).mp hlabelSupport
  exact vertex.2.2 (hvalue.symm ▸ hlabelH1)

/-- The canonical conditional candidate `H0 = H1 union p(L2)` associated to
one certified output and one whole-`E` realization. -/
noncomputable def h0Candidate
    (realization : Equation579UnorderedEdgeRealization H1 E)
    (specification : PenroseMapSpecification E Forest)
    (F : {output : Forest // output ∈ specification.range E}) :
    PaperLabelSubset s := by
  classical
  refine ⟨H1.1 ∪ realization.particleSupport specification F,
    Finset.mem_powerset.mpr ?_⟩
  exact Finset.union_subset (Finset.mem_powerset.mp H1.2)
    (realization.particleSupport_subset_paperParticleLabelSet specification F)

/-- The canonical candidate has the literal carrier value
`H1 union p(L2)`. -/
theorem h0Candidate_val
    (realization : Equation579UnorderedEdgeRealization H1 E)
    (specification : PenroseMapSpecification E Forest)
    (F : {output : Forest // output ∈ specification.range E}) :
    (realization.h0Candidate specification F).1 =
      H1.1 ∪ realization.particleSupport specification F :=
  rfl

/-- An arbitrary supplied `H0` satisfies the carrier relation exactly when
it equals the canonical conditional candidate.  This does not assert that
such an `H0` was selected by the source. -/
theorem val_eq_union_particleSupport_iff_eq_h0Candidate
    (realization : Equation579UnorderedEdgeRealization H1 E)
    (specification : PenroseMapSpecification E Forest)
    (F : {output : Forest // output ∈ specification.range E})
    (H0 : PaperLabelSubset s) :
    H0.1 = H1.1 ∪ realization.particleSupport specification F ↔
      H0 = realization.h0Candidate specification F := by
  constructor
  · intro hH0
    exact Subtype.ext hH0
  · intro hH0
    rw [hH0]
    rfl

/-- Any commutative product over the abstract selected set can be reindexed
exactly over the selected graph edge set.  The local finite structure on the
graph edge set is transported by the same public equivalence. -/
theorem prod_selected_eq_prod_selectedGraph_edges
    {R : Type*} [CommMonoid R]
    (realization : Equation579UnorderedEdgeRealization H1 E)
    (specification : PenroseMapSpecification E Forest)
    (F : {output : Forest // output ∈ specification.range E})
    (factor : Edge → R) :
    letI : Fintype (realization.selectedGraph specification F).edgeSet :=
      Fintype.ofEquiv
        {edge : Edge // edge ∈ specification.selected F.1}
        (realization.selectedEdgeEquiv specification F)
    (∏ edge ∈ specification.selected F.1, factor edge) =
      ∏ edge : (realization.selectedGraph specification F).edgeSet,
        factor
          ((realization.selectedEdgeEquiv specification F).symm edge).1 := by
  letI : Fintype (realization.selectedGraph specification F).edgeSet :=
    Fintype.ofEquiv
      {edge : Edge // edge ∈ specification.selected F.1}
      (realization.selectedEdgeEquiv specification F)
  calc
    (∏ edge ∈ specification.selected F.1, factor edge) =
        ∏ edge : {edge : Edge // edge ∈ specification.selected F.1},
          factor edge.1 :=
      (Finset.prod_coe_sort (specification.selected F.1) factor).symm
    _ = ∏ edge : (realization.selectedGraph specification F).edgeSet,
          factor
            ((realization.selectedEdgeEquiv specification F).symm edge).1 := by
      exact Fintype.prod_equiv
        (realization.selectedEdgeEquiv specification F) _ _ (by simp)

end Equation579UnorderedEdgeRealization

end

end Boltzmann.Estimates
