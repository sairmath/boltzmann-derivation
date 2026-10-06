module

public import Boltzmann.Estimates.Proposition518Equation579MoleculeRemainingEndpointForest

/-!
# A weighted selected factor inside the complete molecule initial-link factor

## Source map

Equation (5.72) on printed page 54 defines the weighted factor for every
initial link.  In the final scalar-and-`1_L2` step on printed page 56 toward
the complete bound (5.82), the paper pays
`epsilon ^ (upsilon * |H1|)` for a forest on `H1` before absorbing the
selected `L2` factor into the complete initial-link factor on the combined
molecule.

For one fixed retained carrier `H1`, one fixed certified Penrose output `F`,
and one explicitly supplied molecule representation bridge, this module
proves the corresponding pointwise weighted-factor inequality.  The exact
factorization theorem identifies the complete `Molecule.initialLinkFactor`
with the product on links outside the selected implementation subcarrier
times the transported weighted product on the exact selected-edge subtype.
For `0 < epsilon <= 1`, the printed initial-link relation bounds every
remaining factor below by `epsilon ^ upsilon`.  The raw bound saying that
there are at most `|H1|` remaining links then supplies the paper exponent.

The same `epsilon` occurs in the scalar, every selected weighted factor, and
the complete molecule factor.  The boundary convention is fixed on every
molecule link and pulled back to each selected edge through the bridge's
exact equivalence.  Consequently this comparison is pointwise.  It does not
replace a non-strict selected-close indicator at exact contact; the separate
close-to-weighted passage remains almost everywhere.  A second theorem uses
the existing endpoint-forest realization solely to derive and eliminate the
raw remaining-cardinality premise, without changing the pointwise conclusion.

## Nonclaims

This module fixes one `H1`, `F`, molecule, well-formedness proof, normalized
labeling, bridge, boundary family, and configuration.  It does not construct
a dependent family of any of these data over the canonical `H1,F` finite sum,
does not assemble or bound that sum, and proves no restricted-coverage
epsilon estimate.  The endpoint-forest wrapper does not construct the
paper's `L1`, identify all paper forests, construct `L1 union L2`, or prove
the complete displayed bound (5.82).

No allowed-far Penrose product, signed multiplier, retained tensor, external,
cross, or ambient factor from (5.79) is assembled.  No cumulant identity,
Proposition 5.18 estimate, integral or summability statement, zero-time
correlation bound, or Theorem 1 conclusion is proved.  Empty selected and
remaining carriers are retained whenever the explicit premises permit them.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Combinatorics Boltzmann.Molecule
open scoped BigOperators

noncomputable section

set_option autoImplicit false
set_option warningAsError true

namespace Equation579UnorderedPenroseMoleculeInitialLinkSubcarrierBridge

variable {d s : ℕ} {H1 : PaperLabelSubset s}
variable {F : {output : Equation579UnorderedPenroseForest H1 //
  output ∈ (equation579UnorderedPenroseSpecification H1).range
    (equation579UnorderedPenrosePossibleEdges H1)}}
variable {data : MoleculeData} {wellFormed : data.WellFormed}
variable {labels : NormalizedLineLabeling data.incidence}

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

/-- For one fixed certified Penrose output and explicit molecule bridge, the
paper scalar times the transported weighted selected-edge product is
pointwise bounded by the actual complete molecule initial-link factor. -/
theorem rpow_mul_weightedSelectedFactor_le_initialLinkFactor
    (bridge : Equation579UnorderedPenroseMoleculeInitialLinkSubcarrierBridge
      (d := d) H1 F data wellFormed labels)
    (boundary : data.incidence.Link → InitialLinkBoundaryConvention)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilonOne : epsilon ≤ 1)
    (hremaining :
      (data.incidence.linkFinset \ bridge.selectedLinks).card ≤ H1.1.card)
    (z : PaperConfiguration d s) :
    epsilon ^ (initialLinkUpsilon d * (H1.1.card : ℝ)) *
        (∏ edge :
            {edge : Equation579UnorderedPenroseEdge H1 //
              edge ∈
                (equation579UnorderedPenroseSpecification H1).selected F.1},
          initialLinkDistanceFactor
            (boundary (bridge.selectedEdgeEquiv edge).1) d epsilon
            (equation579UnorderedPenroseEdgeDistance z edge.1)) ≤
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
  have hremainingProduct :
      epsilon ^ (initialLinkUpsilon d * (H1.1.card : ℝ)) ≤
        ∏ link ∈ remainder,
          initialLinkSingleFactor wellFormed labels (boundary link) epsilon
            (bridge.configurationMap z) link :=
    hpower.trans
      (bridge.initialLinkFarFactor_pow_remainingCard_le_remainingProduct
        boundary hepsilon hepsilonOne z)
  have hweightedNonnegative :
      0 ≤ ∏ edge :
          {edge : Equation579UnorderedPenroseEdge H1 //
            edge ∈
              (equation579UnorderedPenroseSpecification H1).selected F.1},
        initialLinkDistanceFactor
          (boundary (bridge.selectedEdgeEquiv edge).1) d epsilon
          (equation579UnorderedPenroseEdgeDistance z edge.1) := by
    apply Finset.prod_nonneg
    intro edge _
    exact (initialLinkDistanceFactor_pos
      (boundary (bridge.selectedEdgeEquiv edge).1) hepsilon).le
  calc
    epsilon ^ (initialLinkUpsilon d * (H1.1.card : ℝ)) *
          (∏ edge :
              {edge : Equation579UnorderedPenroseEdge H1 //
                edge ∈
                  (equation579UnorderedPenroseSpecification H1).selected F.1},
            initialLinkDistanceFactor
              (boundary (bridge.selectedEdgeEquiv edge).1) d epsilon
              (equation579UnorderedPenroseEdgeDistance z edge.1)) ≤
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
      mul_le_mul_of_nonneg_right hremainingProduct hweightedNonnegative
    _ = initialLinkFactor wellFormed labels boundary epsilon
          (bridge.configurationMap z) := by
      rw [bridge.initialLinkFactor_eq_remaining_mul_weightedSelectedFactor
        boundary epsilon z]

end Equation579UnorderedPenroseMoleculeInitialLinkSubcarrierBridge

/-- The exact endpoint-forest realization removes the raw remaining-link
cardinality premise from the pointwise weighted-factor bound. -/
theorem rpow_mul_weightedSelectedFactor_le_initialLinkFactor_of_endpointForest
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
      Equation579MoleculeRemainingEndpointForestRealization bridge)
    (z : PaperConfiguration d s) :
    epsilon ^ (initialLinkUpsilon d * (H1.1.card : ℝ)) *
        (∏ edge :
            {edge : Equation579UnorderedPenroseEdge H1 //
              edge ∈
                (equation579UnorderedPenroseSpecification H1).selected F.1},
          initialLinkDistanceFactor
            (boundary (bridge.selectedEdgeEquiv edge).1) d epsilon
            (equation579UnorderedPenroseEdgeDistance z edge.1)) ≤
      initialLinkFactor wellFormed labels boundary epsilon
        (bridge.configurationMap z) := by
  exact bridge.rpow_mul_weightedSelectedFactor_le_initialLinkFactor
    boundary hepsilon hepsilonOne
      (remainingInitialLinks_card_le_H1_of_endpointForest bridge realization) z

#print axioms
  Equation579UnorderedPenroseMoleculeInitialLinkSubcarrierBridge.rpow_mul_weightedSelectedFactor_le_initialLinkFactor
#print axioms
  rpow_mul_weightedSelectedFactor_le_initialLinkFactor_of_endpointForest

end

end Boltzmann.Estimates
