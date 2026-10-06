module

public import Boltzmann.Combinatorics.FiniteMultigraph
public import Boltzmann.Estimates.Proposition518Equation579UnorderedPenroseMoleculeInitialLinkSubcarrier

/-!
# A forest realization of the remaining molecule initial links

Equation (5.77) on printed page 55 produces a Penrose forest `L2` on the
complement of `H1`.  Equation (5.79) subsequently indexes terms by
`H1 union p(L2) = H0`.  In the final line following (5.82) on printed page 56,
the paper chooses a separate forest `L1` with vertex carrier `H1`, sets
`L = L1 union L2`, and uses the edge-cardinality estimate
`|L1| <= |H1|` to pay the scalar factor `epsilon ^ (upsilon * |H1|)`.

This module isolates the exact finite-carrier part of that step.  The caller
supplies a finite undirected multigraph `L1` on the literal subtype of labels
in `H1`, a proof that it is a forest, and an equivalence from the links outside
the selected molecule subcarrier to the literal edge identities of `L1`.
The forest's rooted-forest equivalence injects its edge identities into its
vertex carrier, so the first theorem derives the remaining-link cardinality
bound automatically.  The second theorem feeds that result into the existing
selected-subcarrier estimate, replacing its raw `hremaining` premise by this
explicit conditional forest-carrier/cardinality realization.  The supplied
equivalence is only a bijection of finite carriers: it records no equality of
`L1` endpoints with molecule-link endpoints and transports no labels,
distances, boundary choices, or product factors.

This is a realization boundary, not a construction of the paper objects.  It
does not construct `L1`, the edge equivalence, `L2`, `L1 union L2`, `H0`, the
molecule, its well-formedness or normalized labeling, the selected subcarrier,
the configuration map, the distance equalities, or a boundary convention.
Foresthood alone does not assert that every vertex of `H1` is non-isolated;
in particular no equality `p(L1) = H1`, support union
`p(L1 union L2) = H0`, no-isolated statement, or singleton resolution is
claimed.  When `H1` is a singleton, foresthood forces the `L1` edge carrier
to be empty and the supplied equivalence consequently forces the remaining
molecule-link carrier to be empty; this does not construct a full
`L1 union L2` having support `H0`.  The supplied remaining-carrier equivalence
is not inferred from the concrete Penrose selected graph, which represents
`L2` rather than `L1`.

The almost-everywhere conclusion retains the exact-contact boundary issue of
the weighted initial-link factors.  No sign, allowed-far product, retained
tensor, external, cross, or ambient factor from (5.79) is assembled.  Nothing
is summed over Penrose outputs or retained subsets, and no integral,
measurability of the supplied configuration map, local-mass estimate,
summability, cumulant identity, Proposition 5.18 bound, zero-time correlation
bound, or epsilon threshold is proved.  Empty vertex, edge, selected, and
remaining carriers remain admissible exactly when the explicit premises
permit them; no dimension or positive-cardinality assumption is inserted.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Combinatorics Boltzmann.Molecule MeasureTheory
open scoped BigOperators

noncomputable section

set_option autoImplicit false

/-- An explicit forest-carrier equivalence for the links outside the selected
`L2` subcarrier gives the exact `|L1| <= |H1|` bound required by the final
scalar-to-molecule estimate.  It carries no endpoint or distance data. -/
theorem remainingInitialLinks_card_le_H1_of_forestRealization
    {d s : ℕ} {H1 : PaperLabelSubset s}
    {F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)}}
    {data : MoleculeData} {wellFormed : data.WellFormed}
    {labels : NormalizedLineLabeling data.incidence}
    (bridge : Equation579UnorderedPenroseMoleculeInitialLinkSubcarrierBridge
      (d := d) H1 F data wellFormed labels)
    {L1Edge : Type*} [Fintype L1Edge]
    (L1 : FiniteUndirectedMultigraph
      {label : ℕ // label ∈ H1.1} L1Edge)
    (hL1 : L1.IsForest)
    (forestCarrierEquiv :
      {link : data.incidence.Link //
        link ∈ data.incidence.linkFinset \ bridge.selectedLinks} ≃ L1Edge) :
    (data.incidence.linkFinset \ bridge.selectedLinks).card ≤ H1.1.card := by
  let forestEquiv :
      {label : ℕ // label ∈ H1.1} ≃ L1Edge ⊕ L1.Component :=
    Equiv.ofBijective L1.rootedForestMap hL1
  have hinjective : Function.Injective
      (fun edge : L1Edge ↦ forestEquiv.symm (Sum.inl edge)) := by
    intro first second heq
    exact Sum.inl.inj (forestEquiv.symm.injective heq)
  have hcard : Fintype.card L1Edge ≤
      Fintype.card {label : ℕ // label ∈ H1.1} :=
    Fintype.card_le_of_injective _ hinjective
  calc
    (data.incidence.linkFinset \ bridge.selectedLinks).card =
        Fintype.card
          {link : data.incidence.Link //
            link ∈ data.incidence.linkFinset \ bridge.selectedLinks} := by
      exact (Fintype.card_coe _).symm
    _ = Fintype.card L1Edge := Fintype.card_congr forestCarrierEquiv
    _ ≤ Fintype.card {label : ℕ // label ∈ H1.1} := hcard
    _ = H1.1.card := by simp

/-- Replacing the raw remaining-cardinality premise by an explicit forest
realization yields the existing almost-everywhere molecule-factor bound. -/
theorem rpow_mul_selectedCloseProduct_ae_le_initialLinkFactor_of_forestRealization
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
    {L1Edge : Type*} [Fintype L1Edge]
    (L1 : FiniteUndirectedMultigraph
      {label : ℕ // label ∈ H1.1} L1Edge)
    (hL1 : L1.IsForest)
    (forestCarrierEquiv :
      {link : data.incidence.Link //
        link ∈ data.incidence.linkFinset \ bridge.selectedLinks} ≃ L1Edge) :
    ∀ᵐ z : PaperConfiguration d s ∂volume,
      epsilon ^ (initialLinkUpsilon d * (H1.1.card : ℝ)) *
          (∏ edge ∈
            (equation579UnorderedPenroseSpecification H1).selected F.1,
            penroseEventIndicator
              (equation579UnorderedPenroseCloseEvent z epsilon edge)) ≤
        initialLinkFactor wellFormed labels boundary epsilon
          (bridge.configurationMap z) := by
  exact bridge.rpow_mul_selectedCloseProduct_ae_le_initialLinkFactor
    boundary hepsilon hepsilonOne
      (remainingInitialLinks_card_le_H1_of_forestRealization
        bridge L1 hL1 forestCarrierEquiv)

end

end Boltzmann.Estimates
