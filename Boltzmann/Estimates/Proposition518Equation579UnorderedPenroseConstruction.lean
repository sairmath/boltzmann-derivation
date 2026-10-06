module

public import Boltzmann.Combinatorics.RootedTruncatedPenroseBridge
public import Boltzmann.Estimates.Proposition518Equation579PenroseSupportCarrier
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# An explicit unordered Penrose construction around equation (5.79)

Page 55 takes `M = [s] \ H1`, lets `E` consist of all distinct pairs in
`M`, and invokes a spanning-forest map satisfying (5.20).  This module makes
one explicit Lean interpretation boundary: pairs are non-diagonal unordered
pairs, represented by the edge set of the complete simple graph on the
literal `PaperComplementLabel` carrier.

Every complement vertex is used as a root.  The internal rooted-selection
threshold is two larger than the complete vertex carrier, so truncation is
inactive.  The already verified rooted Penrose construction therefore gives
a concrete `PenroseMapSpecification`, the exact fiber identity (5.20), an
edge-identity-preserving forest output, and exact preservation of every
input connected component.  The module also identifies the support-carrier
selected graph with the simple graph underlying that forest and proves it is
acyclic.

The unordered interpretation is explicit implementation data, not a proof
that the paper's `(p,p')` notation selected this convention.  The edge order
comes from a finite equivalence with `Fin`; it is a nonconstructive fixed
choice, not a label-defined canonical order from the source.  Likewise the
super-cardinal threshold is an internal device for disabling truncation, not
a paper parameter.  The selection-range type is not identified with the type
of all forests.

This module does not choose the paper's `L2`, identify the unsubscripted
tensor carrier `H` in (5.79) with `H0` or `H1`, or construct a final forest
without isolated vertices on `H0`.  It does not repair the contact boundary
pointwise, instantiate the selected or allowed factors by a physical event,
sum over outputs or `H1`, identify an initial cumulant, prove Proposition
5.18, or derive a zero-time correlation rate.  In particular the printed
singleton/no-isolated issue remains open.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Combinatorics Boltzmann.Molecule

noncomputable section

set_option autoImplicit false

private theorem FiniteUndirectedMultigraph.simpleGraph_isAcyclic_of_ranked
    {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    (certificate : graph.RankedForestCertificate) :
    graph.simpleGraph.IsAcyclic := by
  classical
  intro start cycle hcycle
  have hsupport : cycle.support.toFinset.Nonempty := by
    refine ⟨start, ?_⟩
    simp
  obtain ⟨highest, hhighest, hmax⟩ :=
    cycle.support.toFinset.exists_max_image certificate.rank hsupport
  have hhighestSupport : highest ∈ cycle.support := by
    simpa using hhighest
  let rotated := cycle.rotate highest hhighestSupport
  have hrotatedCycle : rotated.IsCycle := hcycle.rotate hhighestSupport
  have hrotatedNonempty : ¬ rotated.Nil := hrotatedCycle.not_nil
  have hfirstAdj : graph.simpleGraph.Adj highest rotated.snd :=
    rotated.adj_snd hrotatedNonempty
  have hlastAdj : graph.simpleGraph.Adj rotated.penultimate highest :=
    rotated.adj_penultimate hrotatedNonempty
  obtain ⟨_, firstEdge, hfirstEdge⟩ :=
    (graph.simpleGraph_adj highest rotated.snd).mp hfirstAdj
  obtain ⟨_, lastEdge, hlastEdge⟩ :=
    (graph.simpleGraph_adj rotated.penultimate highest).mp hlastAdj
  have hsndSupport : rotated.snd ∈ cycle.support := by
    rw [← cycle.mem_support_rotate_iff highest hhighestSupport]
    exact List.mem_of_mem_tail
      (rotated.snd_mem_tail_support hrotatedNonempty)
  have hpenultimateSupport : rotated.penultimate ∈ cycle.support := by
    rw [← cycle.mem_support_rotate_iff highest hhighestSupport]
    exact List.mem_of_mem_dropLast
      (rotated.penultimate_mem_dropLast_support hrotatedNonempty)
  have hsndMax : certificate.rank rotated.snd ≤ certificate.rank highest :=
    hmax rotated.snd (by simpa using hsndSupport)
  have hpenultimateMax :
      certificate.rank rotated.penultimate ≤ certificate.rank highest :=
    hmax rotated.penultimate (by simpa using hpenultimateSupport)
  have hfirstChild : certificate.edgeChild firstEdge = highest := by
    rcases hfirstEdge.order_eq_or_swap (certificate.connects firstEdge) with
      hsame | hswap
    · have hlt := certificate.rank_decreases firstEdge
      rw [← hsame.1, ← hsame.2] at hlt
      exact False.elim ((not_lt_of_ge hsndMax) hlt)
    · exact hswap.1.symm
  have hlastChild : certificate.edgeChild lastEdge = highest := by
    rcases hlastEdge.order_eq_or_swap (certificate.connects lastEdge) with
      hsame | hswap
    · exact hsame.2.symm
    · have hlt := certificate.rank_decreases lastEdge
      rw [← hswap.2, ← hswap.1] at hlt
      exact False.elim ((not_lt_of_ge hpenultimateMax) hlt)
  have hedges : firstEdge = lastEdge :=
    certificate.edgeChild_injective (hfirstChild.trans hlastChild.symm)
  have hendpoints :
      s(highest, rotated.snd) = s(rotated.penultimate, highest) :=
    hfirstEdge.symm.trans (hedges ▸ hlastEdge)
  rcases Sym2.eq_iff.mp hendpoints with hsame | hswap
  · exact hlastAdj.ne hsame.1.symm
  · exact hrotatedCycle.snd_ne_penultimate hswap.2

/-- The literal complement carrier `M = [s] \ H1` on page 55. -/
abbrev Equation579UnorderedPenroseVertex {s : ℕ} (H1 : PaperLabelSubset s) :=
  PaperComplementLabel s H1.1

/-- The explicit unordered, non-diagonal complete edge carrier on `M`. -/
abbrev Equation579UnorderedPenroseEdge {s : ℕ} (H1 : PaperLabelSubset s) :=
  (⊤ : SimpleGraph (Equation579UnorderedPenroseVertex H1)).edgeSet

private noncomputable instance equation579UnorderedPenroseVertexFintype
    {s : ℕ} (H1 : PaperLabelSubset s) :
  Fintype (Equation579UnorderedPenroseVertex H1) :=
  Fintype.ofFinset
    ((paperParticleLabelSet s).filter fun label ↦ label ∉ H1.1)
      (fun label ↦ by
        simp only [Finset.mem_filter]
        change
          (label ∈ paperParticleLabelSet s ∧ label ∉ H1.1) ↔
            (label ∈ paperParticleLabelSet s ∧ label ∉ H1.1)
        rfl)

private noncomputable instance equation579UnorderedPenroseEdgeFintype
    {s : ℕ} (H1 : PaperLabelSubset s) :
    Fintype (Equation579UnorderedPenroseEdge H1) :=
  Fintype.ofFinite _

private noncomputable instance equation579UnorderedPenroseEdgeLinearOrder
    {s : ℕ} (H1 : PaperLabelSubset s) :
    LinearOrder (Equation579UnorderedPenroseEdge H1) :=
  (Fintype.equivFin (Equation579UnorderedPenroseEdge H1)).linearOrder

/-- Rooted selection data with every complement vertex used as its own root. -/
def equation579UnorderedPenroseData
    {s : ℕ} (H1 : PaperLabelSubset s) :
    RootedTruncatedPenroseData
      (Equation579UnorderedPenroseVertex H1)
      (Equation579UnorderedPenroseEdge H1)
      (Equation579UnorderedPenroseVertex H1) where
  clusterGraph := {
    endpoints := fun edge ↦ edge.1
  }
  rootCluster := id

/-- The internal super-cardinal threshold that disables truncation. -/
def equation579UnorderedPenroseLambda {s : ℕ} (H1 : PaperLabelSubset s) : ℕ :=
  Fintype.card (Equation579UnorderedPenroseVertex H1) + 2

private theorem equation579UnorderedPenroseLambda_two_le
    {s : ℕ} (H1 : PaperLabelSubset s) :
    2 ≤ equation579UnorderedPenroseLambda H1 := by
  simp [equation579UnorderedPenroseLambda]

private theorem equation579UnorderedPenroseCertificate
    {s : ℕ} (H1 : PaperLabelSubset s) :
    RootedTruncatedPenroseData.RootedTruncatedPenroseCertificate
      (equation579UnorderedPenroseData H1)
      (equation579UnorderedPenroseLambda H1) where
  two_le_Lambda := equation579UnorderedPenroseLambda_two_le H1

/-- The whole complete unordered edge carrier, represented as a finset. -/
def equation579UnorderedPenrosePossibleEdges
    {s : ℕ} (H1 : PaperLabelSubset s) :
    Finset (Equation579UnorderedPenroseEdge H1) := Finset.univ

/-- The identity whole-edge realization consumed by the support-carrier API. -/
def equation579UnorderedPenroseEdgeRealization
    {s : ℕ} (H1 : PaperLabelSubset s) :
    Equation579UnorderedEdgeRealization H1
      (equation579UnorderedPenrosePossibleEdges H1) where
  edgeEquiv := {
    toFun := fun edge ↦ edge.1
    invFun := fun edge ↦ ⟨edge, Finset.mem_univ _⟩
    left_inv := fun _edge ↦ Subtype.ext rfl
    right_inv := fun _ ↦ rfl
  }

/-- The literal output range of the explicit rooted Penrose selection. -/
abbrev Equation579UnorderedPenroseForest {s : ℕ} (H1 : PaperLabelSubset s) :=
  (equation579UnorderedPenroseData H1).SelectionForest
    (equation579UnorderedPenroseLambda H1)
    (equation579UnorderedPenrosePossibleEdges H1)

/-- The explicit Penrose specification, including the exact fiber law (5.20). -/
def equation579UnorderedPenroseSpecification
    {s : ℕ} (H1 : PaperLabelSubset s) :
    PenroseMapSpecification
      (equation579UnorderedPenrosePossibleEdges H1)
      (Equation579UnorderedPenroseForest H1) :=
  (equation579UnorderedPenroseCertificate H1).toPenroseMapSpecification

/-- Equation (5.20) for the explicit unordered construction, with no
abstract `PenroseMapSpecification` premise left to the caller. -/
theorem equation579UnorderedPenrose_equation520
    {s : ℕ} (H1 : PaperLabelSubset s)
    (G : Finset (Equation579UnorderedPenroseEdge H1))
    (F : Equation579UnorderedPenroseForest H1)
    (hF : F ∈ (equation579UnorderedPenroseSpecification H1).range
      (equation579UnorderedPenrosePossibleEdges H1)) :
    (equation579UnorderedPenroseSpecification H1).pi G = F ↔
      (equation579UnorderedPenroseSpecification H1).selected F ⊆ G ∧
        Disjoint
          ((equation579UnorderedPenroseSpecification H1).forbidden F) G := by
  exact (equation579UnorderedPenroseSpecification H1).equation520 G
    (Finset.mem_powerset.mpr (Finset.subset_univ G)) F hF

private theorem equation579UnorderedPenrose_no_oversized
    {s : ℕ} (H1 : PaperLabelSubset s)
    (G : Finset (Equation579UnorderedPenroseEdge H1))
    (root : Equation579UnorderedPenroseVertex H1) :
    ¬ (equation579UnorderedPenroseData H1).IsOversizedLeader
      (equation579UnorderedPenroseLambda H1) G root := by
  intro hover
  have hcard :
      ((equation579UnorderedPenroseData H1).rootComponentVertices G root).card ≤
        Fintype.card (Equation579UnorderedPenroseVertex H1) := by
    simpa using Finset.card_le_univ
      ((equation579UnorderedPenroseData H1).rootComponentVertices G root)
  have hnot :
      ¬ equation579UnorderedPenroseLambda H1 ≤
        ((equation579UnorderedPenroseData H1).rootComponentVertices G root).card := by
    unfold equation579UnorderedPenroseLambda
    omega
  exact hnot hover.2

/-- The untruncated selection preserves every rooted connected component. -/
theorem equation579UnorderedPenrose_rootComponent_selection_eq
    {s : ℕ} (H1 : PaperLabelSubset s)
    (G : Finset (Equation579UnorderedPenroseEdge H1))
    (root : Equation579UnorderedPenroseVertex H1) :
    (equation579UnorderedPenroseData H1).rootComponentVertices
        ((equation579UnorderedPenroseData H1).selection
          (equation579UnorderedPenroseLambda H1) G) root =
      (equation579UnorderedPenroseData H1).rootComponentVertices G root := by
  apply (equation579UnorderedPenroseData H1)
    |>.rootComponent_selection_eq_of_no_oversized
      (equation579UnorderedPenroseLambda H1) G
  intro candidate
  exact equation579UnorderedPenrose_no_oversized H1 G candidate

/-- The selected forest preserves reachability between every pair of
complement vertices; this is the precise spanning property used here. -/
theorem equation579UnorderedPenrose_reachable_selection_iff
    {s : ℕ} (H1 : PaperLabelSubset s)
    (G : Finset (Equation579UnorderedPenroseEdge H1))
    (first second : Equation579UnorderedPenroseVertex H1) :
    ((equation579UnorderedPenroseData H1).graphAt
        ((equation579UnorderedPenroseData H1).selection
          (equation579UnorderedPenroseLambda H1) G)).simpleGraph.Reachable
        first second ↔
      ((equation579UnorderedPenroseData H1).graphAt G).simpleGraph.Reachable
        first second := by
  rw [FiniteUndirectedMultigraph.simpleGraph_reachable_iff,
    FiniteUndirectedMultigraph.simpleGraph_reachable_iff]
  constructor
  · intro hsame
    have hmem : second ∈
        (equation579UnorderedPenroseData H1).rootComponentVertices
          ((equation579UnorderedPenroseData H1).selection
            (equation579UnorderedPenroseLambda H1) G) first :=
      ((equation579UnorderedPenroseData H1).mem_rootComponentVertices_iff
        _ _ _).mpr hsame
    rw [equation579UnorderedPenrose_rootComponent_selection_eq H1 G first]
      at hmem
    exact ((equation579UnorderedPenroseData H1).mem_rootComponentVertices_iff
      G first second).mp hmem
  · intro hsame
    have hmem : second ∈
        (equation579UnorderedPenroseData H1).rootComponentVertices G first :=
      ((equation579UnorderedPenroseData H1).mem_rootComponentVertices_iff
        G first second).mpr hsame
    rw [← equation579UnorderedPenrose_rootComponent_selection_eq H1 G first]
      at hmem
    exact ((equation579UnorderedPenroseData H1).mem_rootComponentVertices_iff
      _ _ _).mp hmem

private theorem equation579UnorderedPenrose_output_forest
    {s : ℕ} (H1 : PaperLabelSubset s)
    (F : Equation579UnorderedPenroseForest H1) :
    ((equation579UnorderedPenroseData H1).graphAt F.1).IsForest :=
  (equation579UnorderedPenroseCertificate H1).output_forest F

/-- Every certified specification output is an edge-identity-preserving forest. -/
theorem equation579UnorderedPenrose_specification_output_forest
    {s : ℕ} (H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)}) :
    ((equation579UnorderedPenroseData H1).graphAt
      ((equation579UnorderedPenroseSpecification H1).selected F.1)).IsForest := by
  change ((equation579UnorderedPenroseData H1).graphAt F.1.1).IsForest
  exact (equation579UnorderedPenroseCertificate H1).output_forest F.1

/-- The public support-carrier graph is exactly the output multigraph's
underlying simple graph. -/
theorem equation579UnorderedPenrose_selectedGraph_eq_graphAt_simpleGraph
    {s : ℕ} (H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)}) :
    (equation579UnorderedPenroseEdgeRealization H1).selectedGraph
        (equation579UnorderedPenroseSpecification H1) F =
      ((equation579UnorderedPenroseData H1).graphAt
        ((equation579UnorderedPenroseSpecification H1).selected F.1)).simpleGraph := by
  ext first second
  rw [FiniteUndirectedMultigraph.simpleGraph_adj]
  constructor
  · intro hadjacent
    have hedgeGraph :
        s(first, second) ∈
          ((equation579UnorderedPenroseEdgeRealization H1).selectedGraph
            (equation579UnorderedPenroseSpecification H1) F).edgeSet :=
      hadjacent
    let edge :=
      ((equation579UnorderedPenroseEdgeRealization H1).selectedEdgeEquiv
        (equation579UnorderedPenroseSpecification H1) F).symm
        ⟨s(first, second), hedgeGraph⟩
    refine ⟨hadjacent.ne, ⟨⟨edge.1, edge.2⟩, ?_⟩⟩
    have heq := congrArg Subtype.val
      (((equation579UnorderedPenroseEdgeRealization H1).selectedEdgeEquiv
        (equation579UnorderedPenroseSpecification H1) F).apply_symm_apply
          ⟨s(first, second), hedgeGraph⟩)
    change edge.1.1 = s(first, second) at heq
    exact heq
  · rintro ⟨hneq, ⟨edge, hedge⟩⟩
    let hedgeGraph :=
      ((equation579UnorderedPenroseEdgeRealization H1).selectedEdgeEquiv
        (equation579UnorderedPenroseSpecification H1) F) edge
    let recovered :=
      ((equation579UnorderedPenroseEdgeRealization H1).selectedEdgeEquiv
        (equation579UnorderedPenroseSpecification H1) F).symm hedgeGraph
    have hrecoveredValue : recovered.1.1 = hedgeGraph.1 := by
      have heq := congrArg Subtype.val
        (((equation579UnorderedPenroseEdgeRealization H1).selectedEdgeEquiv
          (equation579UnorderedPenroseSpecification H1) F).apply_symm_apply
            hedgeGraph)
      change recovered.1.1 = hedgeGraph.1 at heq
      exact heq
    have hrecovered : recovered = edge := by
      dsimp [recovered, hedgeGraph]
      exact
        ((equation579UnorderedPenroseEdgeRealization H1).selectedEdgeEquiv
          (equation579UnorderedPenroseSpecification H1) F).symm_apply_apply edge
    have hvalue : hedgeGraph.1 = edge.1.1 := by
      rw [hrecovered] at hrecoveredValue
      exact hrecoveredValue.symm
    have heq : hedgeGraph.1 = s(first, second) := by
      exact hvalue.trans hedge
    have hedgeSet :
        s(first, second) ∈
          ((equation579UnorderedPenroseEdgeRealization H1).selectedGraph
            (equation579UnorderedPenroseSpecification H1) F).edgeSet := by
      rw [← heq]
      exact hedgeGraph.2
    exact hedgeSet

/-- Every public support-carrier selected graph of the explicit specification
is acyclic in Mathlib's walk-cycle sense. -/
theorem equation579UnorderedPenrose_selectedGraph_isAcyclic
    {s : ℕ} (H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)}) :
    ((equation579UnorderedPenroseEdgeRealization H1).selectedGraph
      (equation579UnorderedPenroseSpecification H1) F).IsAcyclic := by
  rw [equation579UnorderedPenrose_selectedGraph_eq_graphAt_simpleGraph H1 F]
  rcases Finset.mem_image.mp F.1.2 with ⟨G, _, hselection⟩
  change ((equation579UnorderedPenroseData H1).graphAt F.1.1).simpleGraph.IsAcyclic
  rw [← hselection]
  exact FiniteUndirectedMultigraph.simpleGraph_isAcyclic_of_ranked _
    ((equation579UnorderedPenroseData H1).selectionRankedForestCertificate
      (equation579UnorderedPenroseLambda H1) G)

end

end Boltzmann.Estimates
