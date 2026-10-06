module

public import Boltzmann.Estimates.Proposition518Equation579MoleculeRemainingEndpointForest
public import Boltzmann.Molecule.Definition320

/-!
# Restrict the Definition-3.20 bottom forest to the remainder links

Definition 3.20(1c) makes the complete bottom initial-link multigraph of a
source molecule a forest.  The explicit molecule/Penrose bridge used near
printed page 56 leaves a literal subtype of those initial-link identities
after removing the selected Penrose subcarrier.  This module proves that the
source forest condition restricts to that actual remainder multigraph once a
caller supplies the still-missing injection of its incident line support into
the literal retained carrier `H1`.

The construction preserves every link identity, its exact unordered
`linkLines` endpoints, endpoint sharing, and parallel-edge multiplicity.  It
does not pass through a simple-graph quotient.  Internally, the rooted-map
forest condition supplies a ranked orientation of the complete bottom graph;
the orientation is restricted to remainder links and transported along the
incident-line injection.  The first public declaration packages the result as
the existing endpoint-forest realization.  The second feeds it directly into
the inherited almost-everywhere initial-link-factor bound used in the final
step surrounding (5.82).

This is a conditional concrete substitute for the paper's instruction to
choose an auxiliary `L1`; it is not a verbatim construction of that paper
forest.  The bottom-forest premise is exactly the second component of
`MoleculeData.Definition320ClauseC` and is not inferred from bare molecule
well-formedness.  The incident-line injection is also supplied: neither the
selected-edge bridge nor a normalized labeling identifies remainder lines
with members of `H1`.

Empty and singleton retained carriers are not excluded.  An injection into an
empty carrier can exist only when the remainder incident support is empty.  In
the singleton case, the supplied forest and injection force any admissible
remainder graph to have no edge rather than constructing a one-vertex
no-isolated forest.  Thus this module proves no support surjectivity,
`p(L1) = H1`, no-isolated condition, `L1 union L2`, or identification with the
paper's `H0`.  It constructs neither the selected bridge nor the line
injection, molecule, boundary convention, or Definition-3.20 representative.
It proves no allowed-far/sign/tensor/cumulant identity, output or retained-set
sum, full (5.79), printed (5.81), full printed (5.82), Proposition 5.18,
zero-time estimate, or Theorem 1.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Combinatorics Boltzmann.Molecule MeasureTheory
open scoped BigOperators

noncomputable section

set_option autoImplicit false

namespace FiniteUndirectedMultigraph

variable {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]

private noncomputable def forestEdgeChild
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    (hforest : graph.IsForest) (edge : Edge) : Vertex :=
  Classical.choose (hforest.2 (Sum.inl edge))

private theorem rootedForestMap_forestEdgeChild
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    (hforest : graph.IsForest) (edge : Edge) :
    graph.rootedForestMap (forestEdgeChild graph hforest edge) =
      Sum.inl edge :=
  Classical.choose_spec (hforest.2 (Sum.inl edge))

private theorem forestEdgeChild_ne_representative
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    (hforest : graph.IsForest) (edge : Edge) :
    forestEdgeChild graph hforest edge ≠
      graph.vertexComponentRepresentative
        (forestEdgeChild graph hforest edge) := by
  intro hroot
  have hmap := rootedForestMap_forestEdgeChild graph hforest edge
  rw [graph.rootedForestMap_of_representative _ hroot] at hmap
  cases hmap

private noncomputable def forestEdgeParent
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    (hforest : graph.IsForest) (edge : Edge) : Vertex :=
  (graph.edgeDescent (forestEdgeChild graph hforest edge)
    (forestEdgeChild_ne_representative graph hforest edge)).neighbor

private theorem forestEdgeDescent_edge_eq
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    (hforest : graph.IsForest) (edge : Edge) :
    (graph.edgeDescent (forestEdgeChild graph hforest edge)
      (forestEdgeChild_ne_representative graph hforest edge)).edge = edge := by
  have hdescent := graph.rootedForestMap_of_nonrepresentative
    (forestEdgeChild graph hforest edge)
      (forestEdgeChild_ne_representative graph hforest edge)
  have hchosen := rootedForestMap_forestEdgeChild graph hforest edge
  exact Sum.inl.inj (hdescent.symm.trans hchosen)

private noncomputable def rankedCertificateOfForest
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    (hforest : graph.IsForest) : graph.RankedForestCertificate where
  rank vertex := graph.simpleGraph.dist vertex
    (graph.vertexComponentRepresentative vertex)
  edgeParent := forestEdgeParent graph hforest
  edgeChild := forestEdgeChild graph hforest
  connects edge := by
    have hconnects := graph.connects_symm
      (graph.edgeDescent (forestEdgeChild graph hforest edge)
        (forestEdgeChild_ne_representative graph hforest edge)).connects
    simpa [forestEdgeParent,
      forestEdgeDescent_edge_eq graph hforest edge] using hconnects
  rank_decreases edge := by
    let child := forestEdgeChild graph hforest edge
    let descent := graph.edgeDescent child
      (forestEdgeChild_ne_representative graph hforest edge)
    have hsame : graph.SameComponent child descent.neighbor :=
      (graph.simpleGraph_reachable_iff child descent.neighbor).mp
        descent.adjacent.reachable
    have hrepresentative :
        graph.vertexComponentRepresentative child =
          graph.vertexComponentRepresentative descent.neighbor :=
      graph.vertexComponentRepresentative_eq_of_same hsame
    simpa [forestEdgeParent, child, descent, hrepresentative] using
      descent.closer
  edgeChild_injective := by
    intro first second heq
    have hmap := congrArg graph.rootedForestMap heq
    rw [rootedForestMap_forestEdgeChild graph hforest first,
      rootedForestMap_forestEdgeChild graph hforest second] at hmap
    exact Sum.inl.inj hmap

end FiniteUndirectedMultigraph

private noncomputable def extendRankAlongEmbedding
    {Source Target : Type*} (embedding : Source ↪ Target)
    (rank : Source → ℕ) (target : Target) : ℕ := by
  classical
  exact if htarget : ∃ source, embedding source = target then
      rank (Classical.choose htarget)
    else 0

private theorem extendRankAlongEmbedding_apply
    {Source Target : Type*} (embedding : Source ↪ Target)
    (rank : Source → ℕ) (source : Source) :
    extendRankAlongEmbedding embedding rank (embedding source) = rank source := by
  let hexists : ∃ source', embedding source' = embedding source :=
    ⟨source, rfl⟩
  rw [extendRankAlongEmbedding, dite_eq_left hexists]
  apply congrArg rank
  exact embedding.injective (Classical.choose_spec hexists)

private noncomputable def remainingIncidentBottomLine
    {d s : ℕ} {H1 : PaperLabelSubset s}
    {F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)}}
    {data : MoleculeData} {wellFormed : data.WellFormed}
    {labels : NormalizedLineLabeling data.incidence}
    (bridge : Equation579UnorderedPenroseMoleculeInitialLinkSubcarrierBridge
      (d := d) H1 F data wellFormed labels)
    (line : Equation579MoleculeRemainingIncidentLine bridge) :
    data.BottomLayerLine := by
  refine ⟨line.1, ?_⟩
  have hsupport :
      ∃ link : {link : data.incidence.Link //
        link ∈ data.incidence.linkFinset \ bridge.selectedLinks},
        line.1 ∈ data.links.linkLines wellFormed.lineEndWellFormed link.1 := by
    simpa [equation579MoleculeRemainingIncidentLineFinset] using line.2
  rcases hsupport with ⟨link, hline⟩
  exact data.line_mem_bottomLayer_of_initialLinkIncident_of_ellLo_eq_one
    wellFormed (wellFormed.ellLo_eq_one_of_link link.1) link.1 line.1 hline

private noncomputable def remainingBottomInitialLinkEdge
    {d s : ℕ} {H1 : PaperLabelSubset s}
    {F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)}}
    {data : MoleculeData} {wellFormed : data.WellFormed}
    {labels : NormalizedLineLabeling data.incidence}
    (bridge : Equation579UnorderedPenroseMoleculeInitialLinkSubcarrierBridge
      (d := d) H1 F data wellFormed labels)
    (link : {link : data.incidence.Link //
      link ∈ data.incidence.linkFinset \ bridge.selectedLinks}) :
    data.BottomInitialLinkEdge wellFormed :=
  ⟨link.1, data.isBottomInitialLinkEdge_of_ellLo_eq_one wellFormed
    (wellFormed.ellLo_eq_one_of_link link.1) link.1⟩

private noncomputable def remainingParentIncidentLine
    {d s : ℕ} {H1 : PaperLabelSubset s}
    {F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)}}
    {data : MoleculeData} {wellFormed : data.WellFormed}
    {labels : NormalizedLineLabeling data.incidence}
    (bridge : Equation579UnorderedPenroseMoleculeInitialLinkSubcarrierBridge
      (d := d) H1 F data wellFormed labels)
    (certificate :
      (data.bottomInitialLinkMultigraph wellFormed).RankedForestCertificate)
    (link : {link : data.incidence.Link //
      link ∈ data.incidence.linkFinset \ bridge.selectedLinks}) :
    Equation579MoleculeRemainingIncidentLine bridge := by
  let edge := remainingBottomInitialLinkEdge bridge link
  let parent := certificate.edgeParent edge
  let child := certificate.edgeChild edge
  have hjoins : data.BottomInitialLinkJoins wellFormed link.1 parent child :=
    (data.bottomInitialLinkEndpoints_eq_iff wellFormed edge parent child).mp
      (certificate.connects edge)
  refine ⟨parent.1, ?_⟩
  simp only [equation579MoleculeRemainingIncidentLineFinset,
    Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨link, ?_⟩
  rw [hjoins]
  simp

private noncomputable def remainingChildIncidentLine
    {d s : ℕ} {H1 : PaperLabelSubset s}
    {F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)}}
    {data : MoleculeData} {wellFormed : data.WellFormed}
    {labels : NormalizedLineLabeling data.incidence}
    (bridge : Equation579UnorderedPenroseMoleculeInitialLinkSubcarrierBridge
      (d := d) H1 F data wellFormed labels)
    (certificate :
      (data.bottomInitialLinkMultigraph wellFormed).RankedForestCertificate)
    (link : {link : data.incidence.Link //
      link ∈ data.incidence.linkFinset \ bridge.selectedLinks}) :
    Equation579MoleculeRemainingIncidentLine bridge := by
  let edge := remainingBottomInitialLinkEdge bridge link
  let parent := certificate.edgeParent edge
  let child := certificate.edgeChild edge
  have hjoins : data.BottomInitialLinkJoins wellFormed link.1 parent child :=
    (data.bottomInitialLinkEndpoints_eq_iff wellFormed edge parent child).mp
      (certificate.connects edge)
  refine ⟨child.1, ?_⟩
  simp only [equation579MoleculeRemainingIncidentLineFinset,
    Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨link, ?_⟩
  rw [hjoins]
  simp

@[simp] private theorem remainingParentIncidentLine_val
    {d s : ℕ} {H1 : PaperLabelSubset s}
    {F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)}}
    {data : MoleculeData} {wellFormed : data.WellFormed}
    {labels : NormalizedLineLabeling data.incidence}
    (bridge : Equation579UnorderedPenroseMoleculeInitialLinkSubcarrierBridge
      (d := d) H1 F data wellFormed labels)
    (certificate :
      (data.bottomInitialLinkMultigraph wellFormed).RankedForestCertificate)
    (link : {link : data.incidence.Link //
      link ∈ data.incidence.linkFinset \ bridge.selectedLinks}) :
    (remainingParentIncidentLine bridge certificate link).1 =
      certificate.edgeParent (remainingBottomInitialLinkEdge bridge link) :=
  rfl

@[simp] private theorem remainingChildIncidentLine_val
    {d s : ℕ} {H1 : PaperLabelSubset s}
    {F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)}}
    {data : MoleculeData} {wellFormed : data.WellFormed}
    {labels : NormalizedLineLabeling data.incidence}
    (bridge : Equation579UnorderedPenroseMoleculeInitialLinkSubcarrierBridge
      (d := d) H1 F data wellFormed labels)
    (certificate :
      (data.bottomInitialLinkMultigraph wellFormed).RankedForestCertificate)
    (link : {link : data.incidence.Link //
      link ∈ data.incidence.linkFinset \ bridge.selectedLinks}) :
    (remainingChildIncidentLine bridge certificate link).1 =
      certificate.edgeChild (remainingBottomInitialLinkEdge bridge link) :=
  rfl

private theorem remainingLinkEndpoints_eq_parentChild
    {d s : ℕ} {H1 : PaperLabelSubset s}
    {F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)}}
    {data : MoleculeData} {wellFormed : data.WellFormed}
    {labels : NormalizedLineLabeling data.incidence}
    (bridge : Equation579UnorderedPenroseMoleculeInitialLinkSubcarrierBridge
      (d := d) H1 F data wellFormed labels)
    (certificate :
      (data.bottomInitialLinkMultigraph wellFormed).RankedForestCertificate)
    (link : {link : data.incidence.Link //
      link ∈ data.incidence.linkFinset \ bridge.selectedLinks}) :
    equation579MoleculeRemainingLinkLineEndpoints bridge link =
      Sym2.mk (remainingParentIncidentLine bridge certificate link)
        (remainingChildIncidentLine bridge certificate link) := by
  let edge := remainingBottomInitialLinkEdge bridge link
  let parent := certificate.edgeParent edge
  let child := certificate.edgeChild edge
  have hjoins : data.BottomInitialLinkJoins wellFormed link.1 parent child :=
    (data.bottomInitialLinkEndpoints_eq_iff wellFormed edge parent child).mp
      (certificate.connects edge)
  apply Sym2.map.injective (fun first second h ↦ Subtype.ext h)
  rw [equation579MoleculeRemainingLinkLineEndpoints_map_subtypeVal]
  change data.links.linkLines wellFormed.lineEndWellFormed link.1 =
    Sym2.mk parent.1 child.1 at hjoins
  simpa [remainingParentIncidentLine, remainingChildIncidentLine, edge,
    parent, child] using hjoins

/-- The Definition-3.20 bottom initial-link forest, together with an explicit
embedding of the actual remainder incident support into `H1`, constructs the
literal remainder endpoint-forest realization. -/
noncomputable def
    equation579MoleculeRemainingEndpointForestRealization_of_bottomInitialLinkForest
    {d s : ℕ} {H1 : PaperLabelSubset s}
    {F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)}}
    {data : MoleculeData} {wellFormed : data.WellFormed}
    {labels : NormalizedLineLabeling data.incidence}
    (bridge : Equation579UnorderedPenroseMoleculeInitialLinkSubcarrierBridge
      (d := d) H1 F data wellFormed labels)
    (lineEmbedding : Equation579MoleculeRemainingIncidentLine bridge ↪
      {label : ℕ // label ∈ H1.1})
    (hbottom : data.BottomInitialLinkGraphIsForest wellFormed) :
    Equation579MoleculeRemainingEndpointForestRealization bridge := by
  let fullGraph := data.bottomInitialLinkMultigraph wellFormed
  let fullCertificate :=
    Boltzmann.Estimates.FiniteUndirectedMultigraph.rankedCertificateOfForest
      fullGraph hbottom
  let actualGraph :=
    equation579MoleculeRemainingInitialLinkGraph bridge lineEmbedding
  let actualCertificate : actualGraph.RankedForestCertificate := {
    rank := extendRankAlongEmbedding lineEmbedding fun line ↦
      fullCertificate.rank (remainingIncidentBottomLine bridge line)
    edgeParent := fun link ↦
      lineEmbedding (remainingParentIncidentLine bridge fullCertificate link)
    edgeChild := fun link ↦
      lineEmbedding (remainingChildIncidentLine bridge fullCertificate link)
    connects := by
      intro link
      unfold FiniteUndirectedMultigraph.Connects
      change Sym2.map lineEmbedding
          (equation579MoleculeRemainingLinkLineEndpoints bridge link) = _
      rw [remainingLinkEndpoints_eq_parentChild bridge fullCertificate link]
      simp
    rank_decreases := by
      intro link
      rw [extendRankAlongEmbedding_apply, extendRankAlongEmbedding_apply]
      have hparent :
          remainingIncidentBottomLine bridge
              (remainingParentIncidentLine bridge fullCertificate link) =
            fullCertificate.edgeParent
              (remainingBottomInitialLinkEdge bridge link) := by
        apply Subtype.ext
        exact remainingParentIncidentLine_val bridge fullCertificate link
      have hchild :
          remainingIncidentBottomLine bridge
              (remainingChildIncidentLine bridge fullCertificate link) =
            fullCertificate.edgeChild
              (remainingBottomInitialLinkEdge bridge link) := by
        apply Subtype.ext
        exact remainingChildIncidentLine_val bridge fullCertificate link
      rw [hparent, hchild]
      exact fullCertificate.rank_decreases
        (remainingBottomInitialLinkEdge bridge link)
    edgeChild_injective := by
      intro first second heq
      have hincident := lineEmbedding.injective heq
      have hchildren :
          fullCertificate.edgeChild
              (remainingBottomInitialLinkEdge bridge first) =
            fullCertificate.edgeChild
              (remainingBottomInitialLinkEdge bridge second) := by
        apply Subtype.ext
        have hvals := congrArg Subtype.val hincident
        simpa only [remainingChildIncidentLine_val] using hvals
      have hedges := fullCertificate.edgeChild_injective hchildren
      have hlinks : first.1 = second.1 :=
        congrArg (fun edge : data.BottomInitialLinkEdge wellFormed ↦ edge.1)
          hedges
      exact Subtype.ext hlinks }
  exact ⟨lineEmbedding,
    actualGraph.isForest_of_rankedCertificate actualCertificate⟩

/-- The same Definition-3.20 forest reduction directly supplies the inherited
almost-everywhere lower bound by the complete molecule initial-link factor. -/
theorem
    rpow_mul_selectedCloseProduct_ae_le_initialLinkFactor_of_bottomInitialLinkForest
    {d s : ℕ} {H1 : PaperLabelSubset s}
    {F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)}}
    {data : MoleculeData} {wellFormed : data.WellFormed}
    {labels : NormalizedLineLabeling data.incidence}
    (bridge : Equation579UnorderedPenroseMoleculeInitialLinkSubcarrierBridge
      (d := d) H1 F data wellFormed labels)
    (boundary : data.incidence.Link → InitialLinkBoundaryConvention)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilonOne : epsilon ≤ 1)
    (lineEmbedding : Equation579MoleculeRemainingIncidentLine bridge ↪
      {label : ℕ // label ∈ H1.1})
    (hbottom : data.BottomInitialLinkGraphIsForest wellFormed) :
    ∀ᵐ z : PaperConfiguration d s ∂volume,
      epsilon ^ (initialLinkUpsilon d * (H1.1.card : ℝ)) *
          (∏ edge ∈
            (equation579UnorderedPenroseSpecification H1).selected F.1,
            penroseEventIndicator
              (equation579UnorderedPenroseCloseEvent z epsilon edge)) ≤
        initialLinkFactor wellFormed labels boundary epsilon
          (bridge.configurationMap z) := by
  exact rpow_mul_selectedCloseProduct_ae_le_initialLinkFactor_of_endpointForest
    bridge boundary hepsilon hepsilonOne
      (equation579MoleculeRemainingEndpointForestRealization_of_bottomInitialLinkForest
        bridge lineEmbedding hbottom)

end

end Boltzmann.Estimates
