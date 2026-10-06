module

public import Boltzmann.Estimates.Proposition518Equation579FixedPenroseTensorCarrier
public import Boltzmann.Estimates.Proposition518Equation579UnorderedPenroseMoleculeInitialLinkSubcarrier

/-!
# Concrete tensor magnitude consumer with an actual molecule initial-link factor

Proposition 3.25, equation (3.16) on printed page 34, represents the
layer-zero one-particle tensor by the initial density.  Equation (5.72) on
printed page 54 supplies the weighted initial-link factor, equation (5.79) on
printed page 55 displays the retained tensor and fixed Penrose factors, and
the last step of equation (5.82) on printed page 56 absorbs the selected
close product together with the scalar `epsilon ^ (upsilon * |H1|)`.

This module combines two already frozen conditional boundaries at that exact
nonnegative-magnitude level.  The sharp fixed-output tensor majorant retains
the initial-density product on an independent carrier `H`, the selected close
product on `H1`, and the complete external/ambient coverage series.  The
caller supplies a pointwise bound of that ambient series by the exact
equation-(5.82) scalar.  The molecule-subcarrier theorem then absorbs the
scalar times the same selected close product into one actual complete
`Molecule.initialLinkFactor`.  Consequently the final right-hand side keeps
both the initial-density product and the actual molecule factor; neither is
bounded by `1` or discarded.

The parameter epsilon throughout is `parameters.epsilon`.  Its positivity
and strict upper bound by `1` are fields of the supplied
`Proposition325Parameters`; no second scalar epsilon is introduced.  The
initial density is supplied by `data : Proposition325Dependencies d
parameters`, so it belongs to that same parameter slice.  The ambient bound
is quantified before the selected output and molecule bridge and is therefore
independent of those later representation choices.  The conclusion is almost
everywhere on `PaperConfiguration d s`: the contact-boundary transport inside
the molecule-subcarrier theorem is not strengthened to a pointwise claim.

This checkpoint consumes rather than constructs the equation-(3.16) premise,
the ambient scalar bound, the certified Penrose output, the molecule and its
well-formed normalized labeling, the selected-link equivalence, the
paper-to-molecule configuration map, its distance equalities, the boundary
conventions, or the remaining-link cardinality bound.  The configuration map
is not asserted measurable, injective, surjective, or measure preserving.
The independent carriers `H` and `H1` are not identified with each other or
with a paper `H0`; no support-union relation, `L1`, `L2`, forest,
no-isolated-vertex, singleton, or cumulant statement is inferred.

The inherited carrier is an absolute-value magnitude series.  Its sign and
allowed-far factors were already removed by the upstream sharp majorant, so
this theorem does not recover cancellation or state a signed fixed summand of
equation (5.79).  It does not construct the ambient estimate from `A0`, `B0`,
a lattice cover, a hierarchy, or an epsilon threshold; sum over Penrose
outputs or retained subsets; identify the result with an individual initial
cumulant; or prove Proposition 5.18, a zero-time correlation rate, a Main
endpoint, or Theorem 1.  Empty carriers, dimension zero, and particle number
zero remain included whenever the explicit premises allow them.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Combinatorics Boltzmann.Molecule Boltzmann.Statistical
  MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false

/-- If the external/ambient coverage series has already been bounded by the
exact equation-(5.82) scalar, the concrete tensor magnitude is almost
everywhere bounded by the initial-density tensor times the actual complete
molecule initial-link factor. -/
theorem grandCanonicalWeightedEquation579ConcretePenroseTensorCarrierMagnitudeSeries_ae_le_initialDensityProduct_mul_initialLinkFactor_of_ambient_le_rpow
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (H H1 : PaperLabelSubset s)
    (hambient : ∀ z : PaperConfiguration d s,
      grandCanonicalWeightedEquation579PaperExternalCoverageSeries
          H1 z parameters.epsilon data.initialOneParticleDensity ≤
        ENNReal.ofReal
          (parameters.epsilon ^
            (initialLinkUpsilon d * (H1.1.card : ℝ))))
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    {molecule : MoleculeData}
    {moleculeWellFormed : molecule.WellFormed}
    {labels : NormalizedLineLabeling molecule.incidence}
    (bridge : Equation579UnorderedPenroseMoleculeInitialLinkSubcarrierBridge
      (d := d) H1 F molecule moleculeWellFormed labels)
    (boundary : molecule.incidence.Link → InitialLinkBoundaryConvention)
    (hremaining :
      (molecule.incidence.linkFinset \ bridge.selectedLinks).card ≤ H1.1.card) :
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
          ENNReal.ofReal
            (initialLinkFactor moleculeWellFormed labels boundary
              parameters.epsilon (bridge.configurationMap z)) := by
  have hlink :=
    bridge.rpow_mul_selectedCloseProduct_ae_le_initialLinkFactor
      boundary parameters.epsilon_positive parameters.epsilon_lt_one.le
        hremaining
  have hscalarNonnegative :
      0 ≤ parameters.epsilon ^
        (initialLinkUpsilon d * (H1.1.card : ℝ)) :=
    Real.rpow_nonneg parameters.epsilon_positive.le _
  filter_upwards [hlink] with z hz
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
          ENNReal.ofReal
            (initialLinkFactor moleculeWellFormed labels boundary
              parameters.epsilon (bridge.configurationMap z)) := by
      apply mul_le_mul_right
      calc
        ENNReal.ofReal
              (∏ edge ∈
                (equation579UnorderedPenroseSpecification H1).selected F.1,
                penroseEventIndicator
                  (equation579UnorderedPenroseCloseEvent z
                    parameters.epsilon edge)) *
            grandCanonicalWeightedEquation579PaperExternalCoverageSeries
              H1 z parameters.epsilon data.initialOneParticleDensity ≤
          ENNReal.ofReal
              (∏ edge ∈
                (equation579UnorderedPenroseSpecification H1).selected F.1,
                penroseEventIndicator
                  (equation579UnorderedPenroseCloseEvent z
                    parameters.epsilon edge)) *
            ENNReal.ofReal
              (parameters.epsilon ^
                (initialLinkUpsilon d * (H1.1.card : ℝ))) :=
          mul_le_mul_right (hambient z) _
        _ = ENNReal.ofReal
              (parameters.epsilon ^
                  (initialLinkUpsilon d * (H1.1.card : ℝ)) *
                ∏ edge ∈
                  (equation579UnorderedPenroseSpecification H1).selected F.1,
                  penroseEventIndicator
                    (equation579UnorderedPenroseCloseEvent z
                      parameters.epsilon edge)) := by
          rw [mul_comm, ENNReal.ofReal_mul hscalarNonnegative]
        _ ≤ ENNReal.ofReal
              (initialLinkFactor moleculeWellFormed labels boundary
                parameters.epsilon (bridge.configurationMap z)) :=
          ENNReal.ofReal_le_ofReal hz

end

end Boltzmann.Estimates
