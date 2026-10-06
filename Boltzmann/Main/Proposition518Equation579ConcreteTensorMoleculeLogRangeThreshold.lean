module

public import Boltzmann.Estimates.Proposition518Equation579ConcreteTensorMoleculeInitialLinkConsumer
public import Boltzmann.Main.Proposition518Equation579AmbientCoverageLogRangeThreshold

/-!
# Log-range threshold for the concrete tensor-to-molecule magnitude consumer

Proposition 3.25, equation (3.16) on printed page 34, represents the
layer-zero retained tensor by the initial one-particle density.  Equations
(5.72)--(5.79) on printed pages 54--55 display the weighted initial-link,
retained-tensor, external, and fixed-Penrose factors.  The final scalar step
around equation (5.82) on printed page 56 uses
`epsilon ^ (upsilon * |H1|)`.

The existing logarithmic-range ambient endpoint fixes `d`, `L`, `beta`, and
`B0` before one positive epsilon threshold.  After that threshold it bounds,
for every paper configuration, the complete external/ambient coverage series
by exactly this scalar whenever the later source particle number lies in the
Definition-1.6 logarithmic range.  This module fixes the common analytic
inputs and abstracts that pointwise endpoint over the paper configuration.
The resulting uniform ambient premise is then consumed by the concrete
two-carrier magnitude theorem.  Its conclusion retains the initial-density
product on `H` and one actual complete `Molecule.initialLinkFactor` supplied
through the explicit `H1` subcarrier bridge.

The parameter record precedes the dependent Proposition-3.25 data and
equation-(3.16) realization; only afterwards are `s`, its logarithmic-range
premise, `H`, `H1`, the analytic initial-data inputs, and the concrete output
and molecule representation supplied.  The ambient lambda is formed before
the later `F` and molecule bridge are consumed.  Every occurrence of epsilon
is `parameters.epsilon`, and the ambient series and retained product use
`data.initialOneParticleDensity`.  There is no distinguished configuration
chosen before the conclusion: the ambient estimate is genuinely uniform in
`z`, while the final statement remains almost everywhere because contact
boundary transport has only that strength.

This is a conditional nonnegative magnitude consumer, not a proof of the
erroneous literal estimate (5.81) printed on page 56 and not a signed
equation-(5.79) identity.  It consumes rather than constructs the parameter
record, equation-(3.16) premise, logarithmic range, gradient predicate,
`LatticeBallsCover d`, initial-data assumptions, certified output, molecule,
well-formed labeling, selected-link equivalence, configuration and distance
bridge, boundary conventions, or remaining-link cardinality estimate.  The
current explicit lattice-cover implementation is available only through
dimension four, so this premise remains an all-dimensional blocker.

The tensor carrier `H` remains independent of `H1`; neither is identified
with a paper `H0`.  No `H0 = H1 union p(L2)` relation, `L1`, `L2`, forest,
support, no-isolated-vertex, or singleton assertion is produced.  The
upstream magnitude majorant has already removed the sign and allowed-far
product, so no cancellation is recovered.  The theorem does not sum over
outputs or retained subsets, identify an individual initial cumulant, prove
Proposition 5.18, construct a zero-time correlation bound, or establish a
Main/Theorem-1 conclusion.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Combinatorics Boltzmann.Estimates Boltzmann.Kinetic
  Boltzmann.Molecule Boltzmann.Statistical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false

/-- The logarithmic particle range supplies one uniform ambient scalar bound,
which the conditional molecule bridge absorbs into the complete initial-link
factor for every later concrete output and representation. -/
theorem exists_pos_grandCanonicalWeightedEquation579ConcretePenroseTensorCarrierMagnitudeSeries_ae_le_initialDensityProduct_mul_initialLinkFactor_of_cast_le_log_fixedScales
    (d L : ℕ) (beta B0 : ℝ)
    (hd : 2 ≤ d) (hbeta : 0 < beta) (hB0 : 0 ≤ B0) :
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
            ∀ (H H1 : PaperLabelSubset s)
              (gradientBound : ℝ → ℝ → NonnegativePhaseDensity d → Prop)
              (_hcov : LatticeBallsCover d),
              (concreteMainStatementModel gradientBound)
                  |>.initialDataAssumptions beta B0
                    (fun w ↦ data.initialOneParticleDensity w) →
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
    exists_pos_grandCanonicalWeightedEquation579PaperExternalCoverageSeries_le_rpow_of_cast_le_log_fixedScales
      d L beta B0 hd hbeta hB0
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro parameters hdimension hL hepsilon data classes integrals h316 s hslog
    H H1 gradientBound hcov hinitial F molecule moleculeWellFormed labels
    bridge boundary hremaining
  exact
    grandCanonicalWeightedEquation579ConcretePenroseTensorCarrierMagnitudeSeries_ae_le_initialDensityProduct_mul_initialLinkFactor_of_ambient_le_rpow
      h316 H H1
        (fun z ↦ hambient parameters hdimension hL hepsilon hslog H1 z
          gradientBound hcov data.initialOneParticleDensity hinitial)
        F bridge boundary hremaining

end

end Boltzmann.Main
