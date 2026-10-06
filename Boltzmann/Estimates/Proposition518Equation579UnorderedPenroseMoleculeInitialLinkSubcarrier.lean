module

public import Boltzmann.Estimates.Proposition518Equation579UnorderedPenroseWeightedSelectedFactor
public import Boltzmann.Molecule.InitialLinkFactorBounds

/-!
# A selected Penrose subcarrier inside a complete molecule link factor

Equation (5.72) on printed page 54 defines the weighted initial-link factor.
Equation (5.77) on printed page 55 supplies the selected close product for a
fixed Penrose output `L2`.  In the last step of (5.82) on printed page 56, the
paper adjoins a further forest `L1` on `H1`, uses `L = L1 union L2`, and pays
the scalar factor `epsilon ^ (upsilon * |H1|)` before bounding by the complete
weighted factor on `L`.

This module isolates that scalar and finite-carrier mechanism behind an
explicit conditional representation bridge.  A caller supplies a
well-formed `MoleculeData`, a finite subcarrier of its complete initial-link
identities, an exact equivalence from the certified concrete selected Penrose
edges to that subcarrier, a map from paper configurations to the molecule's
normalized configuration space, and pointwise preservation of every selected
edge distance.  The first theorem then factors the actual complete
`Molecule.initialLinkFactor` exactly into the remaining-link product times the
transported weighted selected-edge product.

For `0 < epsilon <= 1`, every remaining initial-link contribution is at least
`epsilon ^ upsilon`.  If the number of remaining links is at most `|H1|`, the
second theorem combines this lower bound with the selected-close bridge to
obtain the exact paper exponent times the concrete selected close product as
an almost-everywhere lower bound for the actual complete molecule factor.
The boundary convention is supplied on every molecule link and transported
to selected edges by the exact carrier equivalence.  The almost-everywhere
qualifier remains essential because the two non-strict branches in (5.72)
overlap at exact contact.

This checkpoint does not construct the representation bridge, the molecule,
its well-formedness or normalized labeling, the configuration map, the local
distance equalities, or the remaining-cardinality bound.  In particular it
does not identify the selected subcarrier with the paper's `L2`, identify the
remaining links with a source `L1`, construct `L1 union L2`, choose `H0`, or
prove the forest, support, no-isolated, or singleton assertions used by the
paper.  The configuration map is not asserted measurable, injective,
surjective, or measure preserving, and no endpoint or line-label carrier
equivalence is inferred from the distance premise.

No allowed-far Penrose product, sign, retained tensor, external, cross, or
ambient factor from (5.79) is assembled.  The theorem does not sum over
outputs or retained subsets, establish the individual cumulant identity,
prove the full signed equation (5.79), construct the erroneous printed
estimate (5.81), or prove Proposition 5.18.  It supplies no integral,
summability, `B0`, epsilon-threshold, zero-time correlation, or Theorem 1
conclusion.  Empty selected and remaining carriers are retained whenever the
explicit premises admit them; no dimension or positive-particle-number
condition is inserted.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Combinatorics Boltzmann.Molecule MeasureTheory
open scoped BigOperators

noncomputable section

set_option autoImplicit false

/-- Explicit representation data embedding the certified selected Penrose
carrier as a finite subcarrier of the complete initial-link identities of a
supplied well-formed molecule.

`selectedEdgeEquiv` preserves identities and multiplicities.  The separate
`distance_eq` field is the physical compatibility between that carrier and
the supplied configuration map; it is not derived from an unrecorded label
identification. -/
structure Equation579UnorderedPenroseMoleculeInitialLinkSubcarrierBridge
    {d s : ℕ} (H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence) where
  selectedLinks : Finset data.incidence.Link
  selectedEdgeEquiv :
    {edge : Equation579UnorderedPenroseEdge H1 //
      edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1} ≃
        {link : data.incidence.Link // link ∈ selectedLinks}
  configurationMap :
    PaperConfiguration d s →
      Boltzmann.Configuration d data.incidence.lineCount
  distance_eq : ∀ (z : PaperConfiguration d s)
      (edge : {edge : Equation579UnorderedPenroseEdge H1 //
        edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1}),
    initialLinkDistance wellFormed labels (configurationMap z)
        (selectedEdgeEquiv edge).1 =
      equation579UnorderedPenroseEdgeDistance z edge.1

namespace Equation579UnorderedPenroseMoleculeInitialLinkSubcarrierBridge

variable {d s : ℕ} {H1 : PaperLabelSubset s}
variable {F : {output : Equation579UnorderedPenroseForest H1 //
  output ∈ (equation579UnorderedPenroseSpecification H1).range
    (equation579UnorderedPenrosePossibleEdges H1)}}
variable {data : MoleculeData} {wellFormed : data.WellFormed}
variable {labels : NormalizedLineLabeling data.incidence}

private theorem selectedLinks_subset_linkFinset
    (bridge : Equation579UnorderedPenroseMoleculeInitialLinkSubcarrierBridge
      (d := d) H1 F data wellFormed labels) :
    bridge.selectedLinks ⊆ data.incidence.linkFinset := by
  intro link _
  exact data.incidence.mem_linkFinset link

private theorem weightedSelectedFactor_eq_selectedLinkProduct
    (bridge : Equation579UnorderedPenroseMoleculeInitialLinkSubcarrierBridge
      (d := d) H1 F data wellFormed labels)
    (boundary : data.incidence.Link → InitialLinkBoundaryConvention)
    (epsilon : ℝ) (z : PaperConfiguration d s) :
    (∏ edge :
        {edge : Equation579UnorderedPenroseEdge H1 //
          edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1},
      initialLinkDistanceFactor
        (boundary (bridge.selectedEdgeEquiv edge).1) d epsilon
        (equation579UnorderedPenroseEdgeDistance z edge.1)) =
      ∏ link ∈ bridge.selectedLinks,
        initialLinkSingleFactor wellFormed labels (boundary link) epsilon
          (bridge.configurationMap z) link := by
  classical
  rw [← Finset.prod_coe_sort bridge.selectedLinks]
  exact Fintype.prod_equiv bridge.selectedEdgeEquiv
    (fun edge :
        {edge : Equation579UnorderedPenroseEdge H1 //
          edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1} ↦
      initialLinkDistanceFactor
        (boundary (bridge.selectedEdgeEquiv edge).1) d epsilon
        (equation579UnorderedPenroseEdgeDistance z edge.1))
    (fun link : {link : data.incidence.Link // link ∈ bridge.selectedLinks} ↦
      initialLinkSingleFactor wellFormed labels (boundary link.1) epsilon
        (bridge.configurationMap z) link.1)
    (fun edge ↦ by
      unfold initialLinkSingleFactor
      rw [bridge.distance_eq z edge])

/-- The actual complete molecule factor is exactly the remaining-link product
times the weighted selected-edge product transported through the explicit
subcarrier equivalence and distance bridge. -/
theorem initialLinkFactor_eq_remaining_mul_weightedSelectedFactor
    (bridge : Equation579UnorderedPenroseMoleculeInitialLinkSubcarrierBridge
      (d := d) H1 F data wellFormed labels)
    (boundary : data.incidence.Link → InitialLinkBoundaryConvention)
    (epsilon : ℝ) (z : PaperConfiguration d s) :
    initialLinkFactor wellFormed labels boundary epsilon
        (bridge.configurationMap z) =
      (∏ link ∈ data.incidence.linkFinset \ bridge.selectedLinks,
        initialLinkSingleFactor wellFormed labels (boundary link) epsilon
          (bridge.configurationMap z) link) *
      ∏ edge :
          {edge : Equation579UnorderedPenroseEdge H1 //
            edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1},
        initialLinkDistanceFactor
          (boundary (bridge.selectedEdgeEquiv edge).1) d epsilon
          (equation579UnorderedPenroseEdgeDistance z edge.1) := by
  classical
  rw [bridge.weightedSelectedFactor_eq_selectedLinkProduct
    boundary epsilon z]
  exact (Finset.prod_sdiff (bridge.selectedLinks_subset_linkFinset)
    (f := fun link ↦
      initialLinkSingleFactor wellFormed labels (boundary link) epsilon
        (bridge.configurationMap z) link)).symm

private theorem initialLinkFarFactor_pow_remainingCard_le_remainingProduct
    (bridge : Equation579UnorderedPenroseMoleculeInitialLinkSubcarrierBridge
      (d := d) H1 F data wellFormed labels)
    (boundary : data.incidence.Link → InitialLinkBoundaryConvention)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilonOne : epsilon ≤ 1)
    (z : PaperConfiguration d s) :
    (initialLinkFarFactor d epsilon) ^
        (data.incidence.linkFinset \ bridge.selectedLinks).card ≤
      ∏ link ∈ data.incidence.linkFinset \ bridge.selectedLinks,
        initialLinkSingleFactor wellFormed labels (boundary link) epsilon
          (bridge.configurationMap z) link := by
  classical
  rw [← Finset.prod_const]
  apply Finset.prod_le_prod₀
  · intro link _
    exact (initialLinkFarFactor_pos hepsilon).le
  · intro link _
    exact initialLinkFarFactor_le_of_printed_relation hepsilon.le hepsilonOne
      (initialLinkSingleFactor_satisfies_printed_relation
        wellFormed labels (boundary link) epsilon
          (bridge.configurationMap z) link)

/-- If the complement of the selected implementation subcarrier has at most
`|H1|` links, then the paper's scalar exponent times the selected close
product is almost everywhere bounded by the actual complete molecule
initial-link factor. -/
theorem rpow_mul_selectedCloseProduct_ae_le_initialLinkFactor
    (bridge : Equation579UnorderedPenroseMoleculeInitialLinkSubcarrierBridge
      (d := d) H1 F data wellFormed labels)
    (boundary : data.incidence.Link → InitialLinkBoundaryConvention)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilonOne : epsilon ≤ 1)
    (hremaining :
      (data.incidence.linkFinset \ bridge.selectedLinks).card ≤ H1.1.card) :
    ∀ᵐ z : PaperConfiguration d s ∂volume,
      epsilon ^ (initialLinkUpsilon d * (H1.1.card : ℝ)) *
          (∏ edge ∈
            (equation579UnorderedPenroseSpecification H1).selected F.1,
            penroseEventIndicator
              (equation579UnorderedPenroseCloseEvent z epsilon edge)) ≤
        initialLinkFactor wellFormed labels boundary epsilon
          (bridge.configurationMap z) := by
  let remainder := data.incidence.linkFinset \ bridge.selectedLinks
  have hcard : (remainder.card : ℝ) ≤ (H1.1.card : ℝ) := by
    exact_mod_cast hremaining
  have hexponent :
      initialLinkUpsilon d * (remainder.card : ℝ) ≤
        initialLinkUpsilon d * (H1.1.card : ℝ) :=
    mul_le_mul_of_nonneg_left hcard (initialLinkUpsilon_pos d).le
  have hpower :
      epsilon ^ (initialLinkUpsilon d * (H1.1.card : ℝ)) ≤
        (initialLinkFarFactor d epsilon) ^ remainder.card := by
    calc
      epsilon ^ (initialLinkUpsilon d * (H1.1.card : ℝ)) ≤
          epsilon ^ (initialLinkUpsilon d * (remainder.card : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge hepsilon hepsilonOne hexponent
      _ = (initialLinkFarFactor d epsilon) ^ remainder.card := by
        rw [Real.rpow_mul_natCast hepsilon.le]
        rfl
  have hselected :=
    equation579UnorderedPenroseSelectedCloseProduct_ae_le_weightedSelectedFactor
      (d := d) H1 F
      (fun edge ↦ boundary (bridge.selectedEdgeEquiv edge).1) hepsilon
  filter_upwards [hselected] with z hz
  have hremainingProduct :
      epsilon ^ (initialLinkUpsilon d * (H1.1.card : ℝ)) ≤
        ∏ link ∈ remainder,
          initialLinkSingleFactor wellFormed labels (boundary link) epsilon
            (bridge.configurationMap z) link :=
    hpower.trans
      (bridge.initialLinkFarFactor_pow_remainingCard_le_remainingProduct
        boundary hepsilon hepsilonOne z)
  have hcloseNonnegative :
      0 ≤ ∏ edge ∈
          (equation579UnorderedPenroseSpecification H1).selected F.1,
        penroseEventIndicator
          (equation579UnorderedPenroseCloseEvent z epsilon edge) := by
    apply Finset.prod_nonneg
    intro edge _
    unfold penroseEventIndicator
    split <;> positivity
  have hremainingNonnegative :
      0 ≤ ∏ link ∈ remainder,
        initialLinkSingleFactor wellFormed labels (boundary link) epsilon
          (bridge.configurationMap z) link := by
    apply Finset.prod_nonneg
    intro link _
    exact (initialLinkDistanceFactor_pos (boundary link) hepsilon).le
  calc
    epsilon ^ (initialLinkUpsilon d * (H1.1.card : ℝ)) *
          (∏ edge ∈
            (equation579UnorderedPenroseSpecification H1).selected F.1,
            penroseEventIndicator
              (equation579UnorderedPenroseCloseEvent z epsilon edge)) ≤
        (∏ link ∈ remainder,
          initialLinkSingleFactor wellFormed labels (boundary link) epsilon
            (bridge.configurationMap z) link) *
          ∏ edge :
              {edge : Equation579UnorderedPenroseEdge H1 //
                edge ∈
                  (equation579UnorderedPenroseSpecification H1).selected F.1},
            initialLinkDistanceFactor
              (boundary (bridge.selectedEdgeEquiv edge).1) d epsilon
              (equation579UnorderedPenroseEdgeDistance z edge.1) :=
      mul_le_mul hremainingProduct hz hcloseNonnegative hremainingNonnegative
    _ = initialLinkFactor wellFormed labels boundary epsilon
          (bridge.configurationMap z) := by
      rw [bridge.initialLinkFactor_eq_remaining_mul_weightedSelectedFactor
        boundary epsilon z]

end Equation579UnorderedPenroseMoleculeInitialLinkSubcarrierBridge

end

end Boltzmann.Estimates
