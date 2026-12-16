module

public import Boltzmann.Estimates.Proposition518Equation579ConcreteTensorMoleculeInitialLinkConsumer
public import Boltzmann.Main.Proposition518Equation579AmbientCoverageSpatialDensityLogRangeThreshold

/-!
# Spatial-density log-range threshold for the concrete tensor-to-molecule magnitude consumer

Proposition 3.25, equation (3.16) on printed page 34, represents the
layer-zero retained tensor by the initial one-particle density.  Equations
(5.72)--(5.79) on printed pages 54--55 display the weighted initial-link,
retained-tensor, external, and fixed-Penrose factors.  The final scalar step
around equation (5.82) on printed page 56 uses
`epsilon ^ (upsilon * |H1|)`.

The existing spatial-density logarithmic-range ambient endpoint fixes `d`,
`L`, and a finite primitive spatial-density constant `rho` before one
positive epsilon threshold.  After that threshold it bounds, for every paper
configuration, the complete external/ambient coverage series by exactly this
scalar whenever the later source particle number lies in the
Definition-1.6(3), equation-(1.32) logarithmic range.  This module abstracts
that pointwise endpoint over the paper configuration and feeds the resulting
uniform ambient premise to the concrete two-carrier magnitude theorem.  Its
conclusion retains the initial-density product on `H` and one actual complete
`Molecule.initialLinkFactor` supplied through the explicit `H1` subcarrier
bridge.

The parameter record precedes the dependent Proposition-3.25 data and
equation-(3.16) realization.  Only afterwards are `s`, its logarithmic-range
premise, the independent carriers `H` and `H1`, the concrete
`AESpatialDensityBound` for `data.initialOneParticleDensity`, and the output
and molecule representation supplied.  The ambient lambda is uniform in the
paper configuration and is formed before the later `F` and molecule bridge
are consumed.  Every occurrence of epsilon is `parameters.epsilon`, and the
ambient series and retained product use the same initial density.  The final
statement remains almost everywhere because the molecule contact-boundary
transport has only that strength.

Both the finite `rho` and the almost-everywhere spatial-density premise are
caller-supplied analytic boundaries.  This theorem constructs neither from a
lattice cover, `B0`, a gradient predicate, or an initial-data package, and it
adds no such assumptions.  It also consumes rather than constructs the
parameter record, equation-(3.16) premise, logarithmic range, certified
Penrose output, molecule, well-formed normalized labeling, selected-link
equivalence, paper-to-molecule configuration and distance bridge, boundary
conventions, or remaining-link cardinality estimate.

This is a conditional nonnegative almost-everywhere magnitude consumer.  It
does not prove a signed equation-(5.79) identity, the erroneous literal
estimate (5.81) printed on page 56, or the full printed equation (5.82), and
it does not recover cancellation or the removed allowed-far factors.  The
tensor carrier `H` remains independent of `H1`; neither is identified with a
paper `H0`, and no support-union, `L1`, `L2`, forest,
no-isolated-vertex, singleton, or cumulant conclusion is inferred.  The
theorem does not sum over outputs or retained subsets, identify an individual
initial cumulant, prove Proposition 5.18, construct a zero-time correlation
bound, or establish a Main/Theorem-1 conclusion.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Combinatorics Boltzmann.Estimates Boltzmann.Kinetic
  Boltzmann.Molecule Boltzmann.Statistical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false

/-- A finite primitive spatial-density bound and the upper logarithmic
particle range supply one uniform ambient scalar bound, which the conditional
molecule bridge absorbs into the complete initial-link factor for every later
concrete output and representation. -/
theorem exists_pos_grandCanonicalWeightedEquation579ConcretePenroseTensorCarrierMagnitudeSeries_ae_le_initialDensityProduct_mul_initialLinkFactor_of_aeSpatialDensityBound_of_cast_le_log_fixedScales
    (d L : ℕ) (rho : ℝ≥0∞)
    (hd : 2 ≤ d) (hrho_top : rho ≠ ⊤) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.DimensionCompatible d → parameters.L = L →
        parameters.epsilon ≤ epsilon0 →
        ∀ {data : Proposition325Dependencies d parameters}
          {classes : Proposition325ClassEnumerations parameters}
          {integrals : Proposition325IntegralRealizations d parameters data.fA
            classes},
          Proposition325Equation316 data classes integrals →
          ∀ {s : ℕ}, (s : ℝ) ≤ |Real.log parameters.epsilon| →
            ∀ (H H1 : PaperLabelSubset s),
              AESpatialDensityBound
                  (fun w ↦ data.initialOneParticleDensity w) rho →
              ∀ (F : {output : Equation579UnorderedPenroseForest H1 //
                  output ∈
                    (equation579UnorderedPenroseSpecification H1).range
                      (equation579UnorderedPenrosePossibleEdges H1)})
                {molecule : MoleculeData}
                {moleculeWellFormed : molecule.WellFormed}
                {labels : NormalizedLineLabeling molecule.incidence}
                (bridge :
                  Equation579UnorderedPenroseMoleculeInitialLinkSubcarrierBridge
                    (d := d) H1 F molecule moleculeWellFormed labels)
                (boundary :
                  molecule.incidence.Link → InitialLinkBoundaryConvention),
                (molecule.incidence.linkFinset \ bridge.selectedLinks).card ≤
                    H1.1.card →
                  ∀ᵐ z : PaperConfiguration d s ∂volume,
                    grandCanonicalWeightedEquation579FixedPenroseTensorCarrierMagnitudeSeries
                        data H H1 z
                        (equation579UnorderedPenrosePossibleEdges H1)
                        (equation579UnorderedPenroseSpecification H1) F
                        (fun z edge ↦
                          equation579UnorderedPenroseCloseEvent z
                            parameters.epsilon edge) ≤
                      (∏ label : {label : ℕ // label ∈ H.1},
                          data.initialOneParticleDensity
                            (restrictPaperConfiguration H z label)) *
                        ENNReal.ofReal
                          (initialLinkFactor moleculeWellFormed labels boundary
                            parameters.epsilon
                              (bridge.configurationMap z)) := by
  obtain ⟨epsilon0, hepsilon0, hambient⟩ :=
    exists_pos_grandCanonicalWeightedEquation579PaperExternalCoverageSeries_le_rpow_of_aeSpatialDensityBound_of_cast_le_log_fixedScales
      d L rho hd hrho_top
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro parameters hdimension hL hepsilon data classes integrals h316 s hslog
    H H1 hrho F molecule moleculeWellFormed labels bridge boundary hremaining
  exact
    grandCanonicalWeightedEquation579ConcretePenroseTensorCarrierMagnitudeSeries_ae_le_initialDensityProduct_mul_initialLinkFactor_of_ambient_le_rpow
      h316 H H1
        (fun z ↦ hambient parameters hdimension hL hepsilon hslog H1 z
          data.initialOneParticleDensity hrho)
        F bridge boundary hremaining

end

end Boltzmann.Main
