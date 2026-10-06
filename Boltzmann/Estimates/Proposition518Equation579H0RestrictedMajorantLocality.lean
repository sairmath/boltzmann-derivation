module

public import Boltzmann.Estimates.Proposition518Equation579H0RestrictedWeightedMajorant

/-!
# Locality of the canonical-`H0` selected and weighted majorants

## Source map

Equation (5.77) on printed page 55 contains the selected non-strict close
product on the graph `L2` over the literal complement `M = [s] \ H1`.
Immediately before (5.78)--(5.79), the paper writes
`H1 union p(L2) = H0`, where `p(L2)` is the selected graph's non-isolated
vertex support.  The first line of (5.82) on printed page 56 retains the same
selected factor.

The Lean construction represents the possible complement edges explicitly as
non-diagonal unordered pairs and derives a selected simple graph from each
certified output.  For a branch satisfying the exact canonical filter
`h0Candidate = H0`, the public selected-graph support API proves that every
endpoint of every selected edge belongs to `H0`.  This module attaches those
proofs to the unordered pair, evaluates its physical distance directly on a
`LabelConfiguration d H0.1`, and proves exact equality after
`restrictPaperConfiguration H0`.

The equality transports the close event and its complete finite selected
product.  Consequently the selected product factors through restriction to
`H0`.  Combining this with the already-local corrected coefficient and the
zero branches proves the same factor-through property for the complete
`equation579H0RestrictedSelectedMajorant`.

The same distance equality also rewrites, pointwise, the selected product of
equation-(5.72) `initialLinkDistanceFactor`s for an arbitrary equality-boundary
family.  It therefore proves locality of the complete
`equation579H0RestrictedWeightedSelectedMajorant`.  This second locality
argument is an exact equality and does not consume the predecessor's
almost-everywhere contact-boundary comparison.

This carrier transport belongs to Lean's explicit unordered realization.  It
is not attributed to an unordered-edge representation supplied by the paper.
Empty selected carriers are retained: both products are one and every
endpoint premise is vacuous.

## Nonclaims

The proof uses the explicit premise `h0Candidate = H0`; it does not identify
`H` with `H0`, `H0` with `H1`, or `p(L2)` with `H0`.  It proves endpoint
containment, not support surjectivity or the paper's no-isolated condition.

No locality theorem is asserted for allowed edges, the full signed Penrose
multiplier, or the original ambient coefficient and filtered sum.  Locality
of the weighted selected product does not identify it with a molecule factor.
No pointwise replacement of the far factor across the contact boundary is
made.  The module does not construct molecule data, `L1`, an endpoint forest,
or the complete `L1 union L2`; prove full signed (5.79), the complete displayed
(5.82), Proposition 5.18, the zero-time bound, or Theorem 1.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Combinatorics Boltzmann.Molecule
open scoped BigOperators

noncomputable section

set_option autoImplicit false
set_option warningAsError true

private abbrev Equation579SelectedLocalityOutput
    {s : ℕ} (H1 : PaperLabelSubset s) :=
  {output : Equation579UnorderedPenroseForest H1 //
    output ∈ (equation579UnorderedPenroseSpecification H1).range
      (equation579UnorderedPenrosePossibleEdges H1)}

private abbrev Equation579SelectedLocalityEdge
    {s : ℕ} (H1 : PaperLabelSubset s)
    (F : Equation579SelectedLocalityOutput H1) :=
  {edge : Equation579UnorderedPenroseEdge H1 //
    edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1}

/-- Every endpoint of a selected edge belongs to the supplied `H0` when that
output's exact canonical carrier is `H0`.  The proof passes through the public
selected-graph support and `particleSupport` characterizations. -/
theorem equation579UnorderedPenroseSelectedEdge_vertex_mem_H0_of_h0Candidate_eq
    {s : ℕ} (H0 H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (hH0 : (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
      (equation579UnorderedPenroseSpecification H1) F = H0)
    (edge : {edge : Equation579UnorderedPenroseEdge H1 //
      edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1})
    (vertex : PaperComplementLabel s H1.1) (hvertex : vertex ∈ edge.1.1) :
    vertex.1 ∈ H0.1 := by
  let realization := equation579UnorderedPenroseEdgeRealization H1
  let specification := equation579UnorderedPenroseSpecification H1
  let graph := realization.selectedGraph specification F
  let graphEdge := realization.selectedEdgeEquiv specification F edge
  have hgraphEdgeValue : graphEdge.1 = edge.1.1 := by
    rfl
  have hgraphEdge : edge.1.1 ∈ graph.edgeSet := by
    rw [← hgraphEdgeValue]
    exact graphEdge.2
  have hvertexSupport : vertex ∈ graph.support := by
    have hadj : graph.Adj vertex (Sym2.Mem.other' hvertex) := by
      rw [← Sym2.other_spec' hvertex, SimpleGraph.mem_edgeSet] at hgraphEdge
      exact hgraphEdge
    exact hadj.mem_support_left
  have hparticle : vertex.1 ∈ realization.particleSupport specification F := by
    exact
      (Equation579UnorderedEdgeRealization.mem_particleSupport_iff_exists_mem_selectedGraph_support
        realization specification F vertex.1).2
        ⟨vertex, rfl, hvertexSupport⟩
  have hcand : vertex.1 ∈ (realization.h0Candidate specification F).1 := by
    rw [Equation579UnorderedEdgeRealization.h0Candidate_val]
    exact Finset.mem_union_right _ hparticle
  rw [hH0] at hcand
  exact hcand

/-- A selected unordered edge with explicit proofs that both endpoint labels
belong to the supplied canonical `H0`. -/
noncomputable def equation579H0SelectedEdge
    {s : ℕ} (H0 H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (hH0 : (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
      (equation579UnorderedPenroseSpecification H1) F = H0)
    (edge : {edge : Equation579UnorderedPenroseEdge H1 //
      edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1}) :
    Sym2 {label : ℕ // label ∈ H0.1} :=
  edge.1.1.pmap
    (fun vertex hvertex ↦ ⟨vertex.1, hvertex⟩)
    (fun vertex hvertex ↦
      equation579UnorderedPenroseSelectedEdge_vertex_mem_H0_of_h0Candidate_eq
        H0 H1 F hH0 edge vertex hvertex)

/-- The selected-edge physical distance evaluated directly on a configuration
whose exact carrier is `H0`. -/
noncomputable def equation579H0SelectedEdgeDistance
    {d s : ℕ} (H0 H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (hH0 : (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
      (equation579UnorderedPenroseSpecification H1) F = H0)
    (zH0 : LabelConfiguration d H0.1)
    (edge : {edge : Equation579UnorderedPenroseEdge H1 //
      edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1}) :
    ℝ :=
  Sym2.lift
    ⟨fun first second ↦
        dist (Boltzmann.position (zH0 first))
          (Boltzmann.position (zH0 second)),
      fun first second ↦
        dist_comm (Boltzmann.position (zH0 first))
          (Boltzmann.position (zH0 second))⟩
    (equation579H0SelectedEdge H0 H1 F hH0 edge)

/-- The ambient selected-edge distance is exactly the restricted-`H0`
distance on the transported unordered pair. -/
theorem equation579UnorderedPenroseEdgeDistance_eq_h0SelectedEdgeDistance
    {d s : ℕ} (H0 H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (hH0 : (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
      (equation579UnorderedPenroseSpecification H1) F = H0)
    (z : PaperConfiguration d s)
    (edge : {edge : Equation579UnorderedPenroseEdge H1 //
      edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1}) :
    equation579UnorderedPenroseEdgeDistance z edge.1 =
      equation579H0SelectedEdgeDistance H0 H1 F hH0
        (restrictPaperConfiguration H0 z) edge := by
  rcases edge with ⟨⟨pair, hpair⟩, hselected⟩
  revert hselected
  revert hpair
  refine Sym2.inductionOn pair ?_
  intro first second hpair hselected
  rfl

private def equation579H0SelectedCloseEvent
    {d s : ℕ} (H0 H1 : PaperLabelSubset s)
    (F : Equation579SelectedLocalityOutput H1)
    (hH0 : (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
      (equation579UnorderedPenroseSpecification H1) F = H0)
    (zH0 : LabelConfiguration d H0.1) (epsilon : ℝ)
    (edge : Equation579SelectedLocalityEdge H1 F) : Prop :=
  equation579H0SelectedEdgeDistance H0 H1 F hH0 zH0 edge ≤ epsilon

private theorem equation579UnorderedPenroseCloseEvent_iff_h0SelectedCloseEvent
    {d s : ℕ} (H0 H1 : PaperLabelSubset s)
    (F : Equation579SelectedLocalityOutput H1)
    (hH0 : (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
      (equation579UnorderedPenroseSpecification H1) F = H0)
    (z : PaperConfiguration d s) (epsilon : ℝ)
    (edge : Equation579SelectedLocalityEdge H1 F) :
    equation579UnorderedPenroseCloseEvent z epsilon edge.1 ↔
      equation579H0SelectedCloseEvent H0 H1 F hH0
        (restrictPaperConfiguration H0 z) epsilon edge := by
  unfold equation579UnorderedPenroseCloseEvent equation579H0SelectedCloseEvent
  rw [equation579UnorderedPenroseEdgeDistance_eq_h0SelectedEdgeDistance
    H0 H1 F hH0 z edge]

/-- The selected-close product written intrinsically on the explicit
`H0`-configuration carrier. -/
noncomputable def equation579H0SelectedCloseProduct
    {d s : ℕ} (H0 H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (hH0 : (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
      (equation579UnorderedPenroseSpecification H1) F = H0)
    (zH0 : LabelConfiguration d H0.1) (epsilon : ℝ) : ℝ :=
  ∏ edge : {edge : Equation579UnorderedPenroseEdge H1 //
      edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1},
    penroseEventIndicator
      (equation579H0SelectedCloseEvent H0 H1 F hH0 zH0 epsilon edge)

/-- Exact finite-product rewrite from the ambient selected-close product to
the intrinsic `H0` product. -/
theorem equation579UnorderedPenroseSelectedCloseProduct_eq_h0SelectedCloseProduct
    {d s : ℕ} (H0 H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (hH0 : (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
      (equation579UnorderedPenroseSpecification H1) F = H0)
    (z : PaperConfiguration d s) (epsilon : ℝ) :
    (∏ edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1,
      penroseEventIndicator
        (equation579UnorderedPenroseCloseEvent z epsilon edge)) =
      equation579H0SelectedCloseProduct H0 H1 F hH0
        (restrictPaperConfiguration H0 z) epsilon := by
  classical
  unfold equation579H0SelectedCloseProduct
  calc
    (∏ edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1,
        penroseEventIndicator
          (equation579UnorderedPenroseCloseEvent z epsilon edge)) =
        ∏ edge : {edge : Equation579UnorderedPenroseEdge H1 //
            edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1},
          penroseEventIndicator
            (equation579UnorderedPenroseCloseEvent z epsilon edge.1) :=
      (Finset.prod_coe_sort
        ((equation579UnorderedPenroseSpecification H1).selected F.1)
        (fun edge ↦ penroseEventIndicator
          (equation579UnorderedPenroseCloseEvent z epsilon edge))).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro edge _
      rw [equation579UnorderedPenroseCloseEvent_iff_h0SelectedCloseEvent
        H0 H1 F hH0 z epsilon edge]

/-- The selected-close product depends only on the restriction to the
canonical `H0`. -/
theorem equation579UnorderedPenroseSelectedCloseProduct_factorsThrough_H0
    {d s : ℕ} (H0 H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (hH0 : (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
      (equation579UnorderedPenroseSpecification H1) F = H0)
    (epsilon : ℝ) :
    Function.FactorsThrough
      (fun z : PaperConfiguration d s ↦
        ∏ edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1,
          penroseEventIndicator
            (equation579UnorderedPenroseCloseEvent z epsilon edge))
      (restrictPaperConfiguration H0) := by
  intro z z' hrestrict
  dsimp only
  rw [equation579UnorderedPenroseSelectedCloseProduct_eq_h0SelectedCloseProduct
      H0 H1 F hH0 z epsilon,
    equation579UnorderedPenroseSelectedCloseProduct_eq_h0SelectedCloseProduct
      H0 H1 F hH0 z' epsilon,
    hrestrict]

/-- The complete corrected selected majorant factors through restriction to
`H0`; zero filter branches and empty selected products are retained exactly. -/
theorem equation579H0RestrictedSelectedMajorant_factorsThrough
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H H0 : PaperLabelSubset s) (hH : H.1 ⊆ H0.1) :
    Function.FactorsThrough
      (equation579H0RestrictedSelectedMajorant data H H0 hH)
      (restrictPaperConfiguration H0) := by
  classical
  intro z z' hrestrict
  unfold equation579H0RestrictedSelectedMajorant
  apply Finset.sum_congr rfl
  intro H1 _
  apply Finset.sum_congr rfl
  intro F _
  by_cases hH0 :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0
  · simp only [hH0, ite_true]
    rw [equation579UnorderedPenroseSelectedCloseProduct_eq_h0SelectedCloseProduct
        H0 H1 F hH0 z parameters.epsilon,
      equation579UnorderedPenroseSelectedCloseProduct_eq_h0SelectedCloseProduct
        H0 H1 F hH0 z' parameters.epsilon]
    unfold equation579H0RestrictedAmbientSeriesCoefficient
    rw [hrestrict]
  · simp [hH0]

/-- The weighted selected-edge product evaluated only on the explicit `H0`
configuration, with the caller's equality convention on the exact selected
subtype. -/
noncomputable def equation579H0WeightedSelectedProduct
    {d s : ℕ} (H0 H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (hH0 : (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
      (equation579UnorderedPenroseSpecification H1) F = H0)
    (boundary : {edge : Equation579UnorderedPenroseEdge H1 //
      edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1} →
        InitialLinkBoundaryConvention)
    (zH0 : LabelConfiguration d H0.1) (epsilon : ℝ) : ℝ :=
  ∏ edge : {edge : Equation579UnorderedPenroseEdge H1 //
      edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1},
    initialLinkDistanceFactor (boundary edge) d epsilon
      (equation579H0SelectedEdgeDistance H0 H1 F hH0 zH0 edge)

/-- Exact pointwise rewrite of the ambient weighted selected-edge product
after restriction to `H0`.  This equality uses no contact-null-set theorem. -/
theorem equation579UnorderedPenroseWeightedSelectedProduct_eq_h0WeightedSelectedProduct
    {d s : ℕ} (H0 H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (hH0 : (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
      (equation579UnorderedPenroseSpecification H1) F = H0)
    (boundary : {edge : Equation579UnorderedPenroseEdge H1 //
      edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1} →
        InitialLinkBoundaryConvention)
    (z : PaperConfiguration d s) (epsilon : ℝ) :
    (∏ edge : {edge : Equation579UnorderedPenroseEdge H1 //
        edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1},
      initialLinkDistanceFactor (boundary edge) d epsilon
        (equation579UnorderedPenroseEdgeDistance z edge.1)) =
      equation579H0WeightedSelectedProduct H0 H1 F hH0 boundary
        (restrictPaperConfiguration H0 z) epsilon := by
  classical
  unfold equation579H0WeightedSelectedProduct
  apply Finset.prod_congr rfl
  intro edge _
  rw [equation579UnorderedPenroseEdgeDistance_eq_h0SelectedEdgeDistance
    H0 H1 F hH0 z edge]

/-- The complete weighted selected-edge majorant factors pointwise through
restriction to `H0` for every dependent equality-boundary family. -/
theorem equation579H0RestrictedWeightedSelectedMajorant_factorsThrough
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H H0 : PaperLabelSubset s) (hH : H.1 ⊆ H0.1)
    (boundary : (H1 : PaperLabelSubset s) →
      (F : {output : Equation579UnorderedPenroseForest H1 //
        output ∈ (equation579UnorderedPenroseSpecification H1).range
          (equation579UnorderedPenrosePossibleEdges H1)}) →
      {edge : Equation579UnorderedPenroseEdge H1 //
        edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1} →
          InitialLinkBoundaryConvention) :
    Function.FactorsThrough
      (equation579H0RestrictedWeightedSelectedMajorant
        data H H0 hH boundary)
      (restrictPaperConfiguration H0) := by
  classical
  intro z z' hrestrict
  unfold equation579H0RestrictedWeightedSelectedMajorant
  apply Finset.sum_congr rfl
  intro H1 _
  apply Finset.sum_congr rfl
  intro F _
  by_cases hH0 :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0
  · simp only [hH0, ite_true]
    rw [equation579UnorderedPenroseWeightedSelectedProduct_eq_h0WeightedSelectedProduct
        H0 H1 F hH0 (boundary H1 F) z parameters.epsilon,
      equation579UnorderedPenroseWeightedSelectedProduct_eq_h0WeightedSelectedProduct
        H0 H1 F hH0 (boundary H1 F) z' parameters.epsilon]
    unfold equation579H0RestrictedAmbientSeriesCoefficient
    rw [hrestrict]
  · simp [hH0]

end

end Boltzmann.Estimates
