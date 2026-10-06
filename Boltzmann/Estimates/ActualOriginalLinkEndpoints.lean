module

public import Boltzmann.Combinatorics.FiniteMultigraphForestEmbedding
public import Boltzmann.Molecule.Definition320
public import Boltzmann.Estimates.ActualInitialLinkSingleMajorant

/-!
# Actual original initial-link endpoints at the retained source weight

The original Definition 3.20 bottom initial-link forest supplies distinct
endpoints of every literal original link. This uses its existing ranked
multigraph certificate, including the original link identity; loops are not
silently discarded and no new non-diagonal hypothesis is assumed.

The second theorem decodes C2549's near-closed majorant at the SAME original
all-edge state. It also holds for diagonal pairs without the forest premise.
No earlier-component order, independent external center, native product law,
physical F-representative realization or good-count estimate is asserted.
Verification evidence and scope are recorded in the accompanying source map.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualOriginalLinkEndpoints

open Boltzmann.Kinetic Boltzmann.Molecule Boltzmann.Combinatorics
open ActualInitialLinkSectorTrace ActualInitialLinkSingleMajorant

noncomputable section

/-- The actual original forest produces a genuine bottom-end pair for each
original link, distinct both as edges and in the unchanged normalized labels. -/
theorem exists_distinct_normalized_original_link_endpoints
    {data : MoleculeData} (wf : data.WellFormed)
    (forest : data.BottomInitialLinkGraphIsForest wf)
    (labels : NormalizedLineLabeling data.incidence) (link : data.incidence.Link) :
    ∃ first second : data.incidence.BottomEnd,
      data.links.linkEnds link = Sym2.mk first second ∧ first ≠ second ∧
        labels (data.incidence.lineOfEdge first.1) ≠
          labels (data.incidence.lineOfEdge second.1) := by
  let edge : data.BottomInitialLinkEdge wf :=
    ⟨link, data.isBottomInitialLinkEdge_of_ellLo_eq_one wf
      (wf.initialLinkWellFormed.ellLo_eq_one link) link⟩
  let graph := data.bottomInitialLinkMultigraph wf
  let certificate := graph.rankedForestCertificateOfForest forest
  let first := wf.lineEndWellFormed.bottomEndOf (certificate.edgeParent edge).1
  let second := wf.lineEndWellFormed.bottomEndOf (certificate.edgeChild edge).1
  have linePair : data.links.linkLines wf.lineEndWellFormed link =
      Sym2.mk (certificate.edgeParent edge).1 (certificate.edgeChild edge).1 :=
    (data.bottomInitialLinkEndpoints_eq_iff wf edge
      (certificate.edgeParent edge) (certificate.edgeChild edge)).mp
        (certificate.connects edge)
  have endpoints : data.links.linkEnds link = Sym2.mk first second := by
    apply wf.lineEndWellFormed.bottomEndPairEquivLinePair.injective
    change data.links.linkLines wf.lineEndWellFormed link =
      wf.lineEndWellFormed.bottomEndPairEquivLinePair (Sym2.mk first second)
    rw [wf.lineEndWellFormed.bottomEndPairEquivLinePair_apply_mk]
    simpa only [first, second, wf.lineEndWellFormed.lineOfEdge_bottomEndOf] using linePair
  have linesDistinct : (certificate.edgeParent edge).1 ≠
      (certificate.edgeChild edge).1 := by
    intro same
    have verticesSame : certificate.edgeParent edge = certificate.edgeChild edge :=
      Subtype.ext same
    have decreases := certificate.rank_decreases edge
    rw [verticesSame] at decreases
    exact (lt_irrefl _ decreases)
  have labelsDistinct : labels (data.incidence.lineOfEdge first.1) ≠
      labels (data.incidence.lineOfEdge second.1) := by
    intro same
    apply linesDistinct
    simpa only [first, second, wf.lineEndWellFormed.lineOfEdge_bottomEndOf] using
      labels.injective same
  refine ⟨first, second, endpoints, ?_, labelsDistinct⟩
  intro same
  exact labelsDistinct (congrArg (fun bottom : data.incidence.BottomEnd =>
    labels (data.incidence.lineOfEdge bottom.1)) same)

private theorem original_distance_eq_endpoint_norm
    {d : ℕ} {data : MoleculeData} (wf : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (link : data.incidence.Link) (first second : data.incidence.BottomEnd)
    (endpoints : data.links.linkEnds link = Sym2.mk first second) :
    initialLinkDistance wf labels
        (definition73NormalizedBottomEndConfiguration wf.lineEndWellFormed labels state.1)
        link = ‖(state.1 first.1).1 - (state.1 second.1).1‖ := by
  rw [initialLinkDistance_eq_of_linkEnds_eq_mk wf labels _ link first second endpoints]
  simp only [definition73NormalizedBottomEndConfiguration_apply,
    wf.lineEndWellFormed.bottomEndOf_lineOfEdge, Boltzmann.position, dist_eq_norm]

/-- C2549's actual retained whole-link weight is bounded by this literal
original endpoint weight. The equality-boundary convention and diagonal case
are preserved; no endpoint is replaced by an independent external center. -/
theorem originalInitialLinkWeight_le_endpoint_near_closed
    {d : ℕ} (ctx : MainEstimateCommonContext d) (data : MoleculeData)
    (wf : data.WellFormed) (labels : NormalizedLineLabeling data.incidence)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels ctx.parameters.epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (link : data.incidence.Link) (first second : data.incidence.BottomEnd)
    (endpoints : data.links.linkEnds link = Sym2.mk first second) :
    originalInitialLinkWeight ctx data wf labels initialLinks state ≤
      ENNReal.ofReal
        (if ‖(state.1 first.1).1 - (state.1 second.1).1‖ ≤ ctx.parameters.epsilon
          then 1 else initialLinkFarFactor d ctx.parameters.epsilon) := by
  have bound := originalInitialLinkWeight_le_single_near_closed
    ctx data wf labels initialLinks state link
  rw [original_distance_eq_endpoint_norm wf labels state link first second endpoints] at bound
  exact bound

end

end Boltzmann.Estimates.ActualOriginalLinkEndpoints
