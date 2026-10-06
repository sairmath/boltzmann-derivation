module

public import Boltzmann.Estimates.Proposition518Equation579FixedPenroseTensorCarrier
public import Boltzmann.Estimates.Proposition518Equation579UnorderedPenroseWeightedSelectedFactor

/-!
# Concrete weighted two-carrier magnitude consumer around equation (5.79)

Proposition 3.25, equation (3.16) on printed page 34, represents the
layer-zero one-particle tensor by the initial density.  Equation (5.72) on
printed page 54 supplies the weighted initial-link scalar, and equations
(5.76)--(5.79) on printed page 55 display the external, tensor, and Penrose
factors for one retained subset and one selected output.

The existing two-carrier magnitude series keeps an arbitrary tensor carrier
`H` independent of its retained Penrose carrier `H1`.  Its sharp majorant
retains the selected non-strict close product and the complete external and
ambient coverage series.  This module specializes that carrier to the
already constructed concrete unordered edge set, specification, certified
output, and physical close event.  It then consumes the equation-(5.72)
weighted-selected theorem to replace the selected close product almost
everywhere by the weighted product on exactly the same selected-edge subtype.

The parameter epsilon on both sides is `parameters.epsilon` from the supplied
`Proposition325Parameters`.  The initial density comes from
`data : Proposition325Dependencies d parameters`; that dependent index keeps
the two inputs in one compatible parameter slice.  The equation-(3.16)
realization remains the explicit premise `h316`.  The caller also supplies
one deterministic contact convention for each concrete selected edge and
proves the same parameter epsilon positive.  Empty tensor and selected
carriers, dimension zero, and particle number zero remain included; no
`epsilon < 1`, nonoverlap,
measurability, integration, or additional dimension premise is inserted.

The conclusion is almost everywhere, not pointwise.  Contact-boundary
transport is used at exactly its proved strength.  The weighted right-hand
product is not a `Molecule.initialLinkFactor`: no molecule datum, raw
initial-link carrier, normalized labeling, selected-edge equivalence, or
paper-to-molecule configuration transport is constructed.  The tensor
carrier `H` is not identified with `H1` or with a paper `H0`, and no `H0`
union relation is assumed or produced.  The inherited position projection of
the full `PaperConfiguration` does not resolve the paper's page-54 `x` versus
page-55 `z` notation.  Neither the initial-density tensor nor the weighted
selected product is bounded by `1` or discarded.

This is a nonnegative magnitude majorant.  The inherited series contains the
absolute value of the fixed multiplier, and the bound drops its allowed-edge
factors before applying the weighted selected estimate.  It therefore does
not state the exact printed-far factorization, retain a sign, or recover a
cancellation.  It does not select the paper's `L2`, prove that all forests
occur, remove isolated vertices, restrict the external factor to `H0`, or
form any sum over outputs or retained subsets.  No signed equation-(5.79)
summand, individual cumulant identity, aggregate-to-termwise inference,
Proposition 5.18 bound, `B0` consequence, epsilon threshold, zero-time
estimate, Main endpoint, or Theorem 1 conclusion is proved.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Combinatorics Boltzmann.Molecule Boltzmann.Statistical
  MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false

/-- For one concrete certified unordered Penrose output, the independent
two-carrier tensor magnitude series is almost everywhere bounded by the
initial-density tensor on `H`, the weighted equation-(5.72) product on the
exact selected-edge subtype over `H1`, and the unchanged external/ambient
coverage series. -/
theorem grandCanonicalWeightedEquation579ConcretePenroseTensorCarrierMagnitudeSeries_ae_le_weightedSelected_mul_ambient
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (H H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (boundary :
      {edge : Equation579UnorderedPenroseEdge H1 //
        edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1} →
          InitialLinkBoundaryConvention)
    (hepsilon : 0 < parameters.epsilon) :
    ∀ᵐ z : PaperConfiguration d s ∂volume,
      grandCanonicalWeightedEquation579FixedPenroseTensorCarrierMagnitudeSeries
          data H H1 z
          (equation579UnorderedPenrosePossibleEdges H1)
          (equation579UnorderedPenroseSpecification H1) F
          (fun z edge ↦
            equation579UnorderedPenroseCloseEvent z parameters.epsilon edge) ≤
        (∏ label : {label : ℕ // label ∈ H.1},
            data.initialOneParticleDensity
              (restrictPaperConfiguration H z label)) *
          (ENNReal.ofReal
              (∏ edge :
                  {edge : Equation579UnorderedPenroseEdge H1 //
                    edge ∈
                      (equation579UnorderedPenroseSpecification H1).selected
                        F.1},
                initialLinkDistanceFactor (boundary edge) d
                  parameters.epsilon
                  (equation579UnorderedPenroseEdgeDistance z edge.1)) *
            grandCanonicalWeightedEquation579PaperExternalCoverageSeries
              H1 z parameters.epsilon data.initialOneParticleDensity) := by
  have hselected :=
    equation579UnorderedPenroseSelectedCloseProduct_ae_le_weightedSelectedFactor
      (d := d) H1 F boundary hepsilon
  filter_upwards [hselected] with z hz
  calc
    grandCanonicalWeightedEquation579FixedPenroseTensorCarrierMagnitudeSeries
          data H H1 z
          (equation579UnorderedPenrosePossibleEdges H1)
          (equation579UnorderedPenroseSpecification H1) F
          (fun z edge ↦
            equation579UnorderedPenroseCloseEvent z parameters.epsilon edge) ≤
        (∏ label : {label : ℕ // label ∈ H.1},
            data.initialOneParticleDensity
              (restrictPaperConfiguration H z label)) *
          (ENNReal.ofReal
              (∏ edge ∈
                  (equation579UnorderedPenroseSpecification H1).selected F.1,
                penroseEventIndicator
                  (equation579UnorderedPenroseCloseEvent z
                    parameters.epsilon edge)) *
            grandCanonicalWeightedEquation579PaperExternalCoverageSeries
              H1 z parameters.epsilon data.initialOneParticleDensity) :=
      grandCanonicalWeightedEquation579FixedPenroseTensorCarrierMagnitudeSeries_le_initialDensityProduct_mul_selected_mul_ambient
        h316 H H1 z
        (equation579UnorderedPenrosePossibleEdges H1)
        (equation579UnorderedPenroseSpecification H1) F
        (fun z edge ↦
          equation579UnorderedPenroseCloseEvent z parameters.epsilon edge)
    _ ≤ (∏ label : {label : ℕ // label ∈ H.1},
            data.initialOneParticleDensity
              (restrictPaperConfiguration H z label)) *
          (ENNReal.ofReal
              (∏ edge :
                  {edge : Equation579UnorderedPenroseEdge H1 //
                    edge ∈
                      (equation579UnorderedPenroseSpecification H1).selected
                        F.1},
                initialLinkDistanceFactor (boundary edge) d
                  parameters.epsilon
                  (equation579UnorderedPenroseEdgeDistance z edge.1)) *
            grandCanonicalWeightedEquation579PaperExternalCoverageSeries
              H1 z parameters.epsilon data.initialOneParticleDensity) := by
      gcongr

end

end Boltzmann.Estimates
