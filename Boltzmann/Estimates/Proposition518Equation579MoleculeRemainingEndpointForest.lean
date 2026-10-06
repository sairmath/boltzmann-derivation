module

public import Boltzmann.Estimates.Proposition518Equation579MoleculeRemainingForestCarrier

/-!
# The actual molecule remainder links as an endpoint forest

Equation (5.77) on printed page 55 produces a Penrose forest `L2` on
`[s] \ H1`.  In the final line following (5.82) on printed page 56, the paper
chooses a separate forest `L1` with vertex carrier `H1`, puts
`L = L1 union L2`, and uses `|L1| <= |H1|`.  The preceding forest-carrier
checkpoint made the corresponding molecule estimate conditional on an
arbitrary edge carrier equivalent to the links outside the selected `L2`
subcarrier.

This module removes that arbitrary carrier.  Its edge type is definitionally
the literal subtype of actual molecule links outside the selected subcarrier.
Its finite vertex support contains exactly the molecule lines occurring in
the `linkLines` endpoint pairs of those links.  `Sym2.attachWith` restricts
each actual endpoint pair to that support, and an explicit theorem proves that
mapping by `Subtype.val` recovers the original molecule endpoint pair.  A
caller supplies only an injective map of the incident-line support into the
paper carrier `H1`; the resulting finite multigraph has the actual remainder
links as edge identities and the embedded actual endpoint pairs as endpoints.
Thus literal link identities, endpoint incidence, and any parallel-edge
multiplicity are retained rather than collapsed through a simple graph.

The realization structure additionally asks that this constructed multigraph
is a forest.  That property is not derived from `MoleculeData.WellFormed`:
initial-link well-formedness does not prohibit a cycle, and a diagonal
`linkLines` pair produces a loop which cannot satisfy this forest predicate.
The support map is only an embedding, not a surjection onto `H1`; no equality
between the incident support and `H1`, no assertion `p(L1) = H1`, and no
no-isolated-vertex statement follows.  Empty carriers remain supported.  If
`H1` is empty or a singleton, the forest realization forces the remainder
edge carrier to be empty, but this does not resolve the paper's singleton or
full-support issue.

This remains a conditional representation boundary.  It does not construct
the support embedding or forest proof, identify the constructed graph with a
paper-selected `L1`, construct `L1 union L2` or `H0`, or relate its endpoint
labels to physical distances beyond the independently supplied selected-link
bridge.  It does not construct a molecule, normalized labeling,
configuration map, boundary convention, or selected subcarrier.  No sign,
allowed-far product, retained tensor, external, cross, ambient, or full
equation-(5.79) factor is assembled.  No sum over outputs, integral,
summability, local-mass estimate, cumulant identity, Proposition 5.18 bound,
zero-time conclusion, or epsilon threshold is proved.  The final
almost-everywhere statement retains the exact-contact boundary issue of the
weighted initial-link factor.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Combinatorics Boltzmann.Molecule MeasureTheory
open scoped BigOperators

noncomputable section

set_option autoImplicit false

/-- The molecule lines occurring in an endpoint pair of a literal link
outside the selected Penrose subcarrier. -/
def equation579MoleculeRemainingIncidentLineFinset
    {d s : ℕ} {H1 : PaperLabelSubset s}
    {F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)}}
    {data : MoleculeData} {wellFormed : data.WellFormed}
    {labels : NormalizedLineLabeling data.incidence}
    (bridge : Equation579UnorderedPenroseMoleculeInitialLinkSubcarrierBridge
      (d := d) H1 F data wellFormed labels) :
    Finset data.incidence.Line :=
  Finset.univ.filter fun line ↦
    ∃ link : {link : data.incidence.Link //
      link ∈ data.incidence.linkFinset \ bridge.selectedLinks},
      line ∈ data.links.linkLines wellFormed.lineEndWellFormed link.1

private theorem mem_equation579MoleculeRemainingIncidentLineFinset_iff
    {d s : ℕ} {H1 : PaperLabelSubset s}
    {F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)}}
    {data : MoleculeData} {wellFormed : data.WellFormed}
    {labels : NormalizedLineLabeling data.incidence}
    (bridge : Equation579UnorderedPenroseMoleculeInitialLinkSubcarrierBridge
      (d := d) H1 F data wellFormed labels)
    (line : data.incidence.Line) :
    line ∈ equation579MoleculeRemainingIncidentLineFinset bridge ↔
      ∃ link : {link : data.incidence.Link //
        link ∈ data.incidence.linkFinset \ bridge.selectedLinks},
        line ∈ data.links.linkLines wellFormed.lineEndWellFormed link.1 := by
  simp [equation579MoleculeRemainingIncidentLineFinset]

/-- The exact finite subtype of molecule lines incident to remainder links. -/
abbrev Equation579MoleculeRemainingIncidentLine
    {d s : ℕ} {H1 : PaperLabelSubset s}
    {F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)}}
    {data : MoleculeData} {wellFormed : data.WellFormed}
    {labels : NormalizedLineLabeling data.incidence}
    (bridge : Equation579UnorderedPenroseMoleculeInitialLinkSubcarrierBridge
      (d := d) H1 F data wellFormed labels) :=
  {line : data.incidence.Line //
    line ∈ equation579MoleculeRemainingIncidentLineFinset bridge}

/-- The literal line endpoints of one remainder link, restricted to their
exact incident-line support. -/
def equation579MoleculeRemainingLinkLineEndpoints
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
    Sym2 (Equation579MoleculeRemainingIncidentLine bridge) :=
  (data.links.linkLines wellFormed.lineEndWellFormed link.1).attachWith (by
    intro line hline
    exact (mem_equation579MoleculeRemainingIncidentLineFinset_iff
      bridge line).2 ⟨link, hline⟩)

/-- Forgetting the support proofs recovers the exact molecule `linkLines`
endpoint pair.  This is the explicit endpoint representation bridge. -/
@[simp]
theorem equation579MoleculeRemainingLinkLineEndpoints_map_subtypeVal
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
    Sym2.map
        (fun line : Equation579MoleculeRemainingIncidentLine bridge ↦ line.1)
        (equation579MoleculeRemainingLinkLineEndpoints bridge link) =
      data.links.linkLines wellFormed.lineEndWellFormed link.1 := by
  exact Sym2.attachWith_map_subtypeVal _

/-- The actual remainder-link multigraph after embedding only its incident
line support into `H1`.  Its edge type is definitionally the literal molecule
remainder-link subtype. -/
def equation579MoleculeRemainingInitialLinkGraph
    {d s : ℕ} {H1 : PaperLabelSubset s}
    {F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)}}
    {data : MoleculeData} {wellFormed : data.WellFormed}
    {labels : NormalizedLineLabeling data.incidence}
    (bridge : Equation579UnorderedPenroseMoleculeInitialLinkSubcarrierBridge
      (d := d) H1 F data wellFormed labels)
    (lineEmbedding : Equation579MoleculeRemainingIncidentLine bridge ↪
      {label : ℕ // label ∈ H1.1}) :
    FiniteUndirectedMultigraph
      {label : ℕ // label ∈ H1.1}
      {link : data.incidence.Link //
        link ∈ data.incidence.linkFinset \ bridge.selectedLinks} where
  endpoints link := Sym2.map lineEmbedding
    (equation579MoleculeRemainingLinkLineEndpoints bridge link)

/-- Exact data replacing an abstract `L1` edge carrier: an injective placement
of the actual remainder-incident line support into `H1`, together with
foresthood of the resulting literal remainder-link multigraph. -/
structure Equation579MoleculeRemainingEndpointForestRealization
    {d s : ℕ} {H1 : PaperLabelSubset s}
    {F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)}}
    {data : MoleculeData} {wellFormed : data.WellFormed}
    {labels : NormalizedLineLabeling data.incidence}
    (bridge : Equation579UnorderedPenroseMoleculeInitialLinkSubcarrierBridge
      (d := d) H1 F data wellFormed labels) where
  lineEmbedding : Equation579MoleculeRemainingIncidentLine bridge ↪
    {label : ℕ // label ∈ H1.1}
  isForest :
    (equation579MoleculeRemainingInitialLinkGraph
      bridge lineEmbedding).IsForest

/-- Foresthood of the actual endpoint multigraph gives the remaining-link
cardinality bound without an arbitrary edge type or carrier equivalence. -/
theorem remainingInitialLinks_card_le_H1_of_endpointForest
    {d s : ℕ} {H1 : PaperLabelSubset s}
    {F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)}}
    {data : MoleculeData} {wellFormed : data.WellFormed}
    {labels : NormalizedLineLabeling data.incidence}
    (bridge : Equation579UnorderedPenroseMoleculeInitialLinkSubcarrierBridge
      (d := d) H1 F data wellFormed labels)
    (realization :
      Equation579MoleculeRemainingEndpointForestRealization bridge) :
    (data.incidence.linkFinset \ bridge.selectedLinks).card ≤ H1.1.card := by
  exact remainingInitialLinks_card_le_H1_of_forestRealization bridge
    (equation579MoleculeRemainingInitialLinkGraph
      bridge realization.lineEmbedding)
    realization.isForest (Equiv.refl _)

/-- The actual endpoint-forest realization directly supplies the inherited
almost-everywhere molecule-factor estimate. -/
theorem rpow_mul_selectedCloseProduct_ae_le_initialLinkFactor_of_endpointForest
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
    (realization :
      Equation579MoleculeRemainingEndpointForestRealization bridge) :
    ∀ᵐ z : PaperConfiguration d s ∂volume,
      epsilon ^ (initialLinkUpsilon d * (H1.1.card : ℝ)) *
          (∏ edge ∈
            (equation579UnorderedPenroseSpecification H1).selected F.1,
            penroseEventIndicator
              (equation579UnorderedPenroseCloseEvent z epsilon edge)) ≤
        initialLinkFactor wellFormed labels boundary epsilon
          (bridge.configurationMap z) := by
  exact rpow_mul_selectedCloseProduct_ae_le_initialLinkFactor_of_forestRealization
    bridge boundary hepsilon hepsilonOne
    (equation579MoleculeRemainingInitialLinkGraph
      bridge realization.lineEmbedding)
    realization.isForest (Equiv.refl _)

end

end Boltzmann.Estimates
