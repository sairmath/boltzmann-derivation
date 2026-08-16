import Boltzmann.Estimates.MaxwellianDensity
import Boltzmann.Estimates.Proposition518Equation579MoleculeRemainingEndpointForest
import Boltzmann.Main.ConcreteModel
import Boltzmann.Main.Proposition518Equation579ConcreteTensorMoleculeSpatialDensityLogRangeThreshold

/-!
# Maxwellian and endpoint-forest log-range magnitude endpoint

The Boltzmann equation (1.13) and its initial condition, together with the
essential-supremum Maxwellian estimate (1.16) on printed page 6, give at time
zero the almost-everywhere spatial-density bound obtained by integrating the
velocity Gaussian.  The first theorem below records that exact bridge for a
normalized one-particle density.  Its constant is
`ENNReal.ofReal A * gaussianMass (2 * beta) d`, with the factor `2 * beta`
coming literally from (1.16).

Definition 1.6(3), equation (1.32) on printed page 14, supplies the upper
logarithmic particle range.  Proposition 3.25, equation (3.16) on printed
page 34, identifies the retained layer-zero tensor with the initial
one-particle density.  Equations (5.72)--(5.80) on printed pages 54--55
separate the retained tensor, external coverage, fixed Penrose factor, and
weighted initial links.  The scalar comparison following the problematic
display (5.81), around (5.82) on printed page 56, needs the remaining actual
molecule links to have cardinality at most `|H1|`.  The second theorem obtains
that cardinality only from an explicit endpoint-forest realization of those
literal molecule links, then consumes the spatial-density log-range endpoint.

All fixed analytic scales `d`, `L`, `beta`, `A`, and `T` precede the single
positive epsilon threshold.  The Proposition-3.25 parameters, dependent data,
and equation-(3.16) premise remain later.  The global time-dependent density,
paper solution, and Maxwellian bound are supplied before the later particle
number, carriers, Penrose output, and molecule representation.  Every
epsilon in the conclusion is `parameters.epsilon`, and the solution's initial
density is definitionally the same normalized density used by the retained
tensor and external series.

The endpoint is all-dimensional subject only to the paper assumption `d >= 2`.
It uses no lattice cover, `B0`, Proposition A.1, gradient premise, or standing
bound (1.29).  It consumes rather than constructs the paper solution,
Maxwellian estimate, equation-(3.16) realization, certified output, molecule,
normalized labeling, selected-link representation bridge, configuration and
distance bridge, boundary convention, endpoint embedding, or forest proof.

This is a nonnegative almost-everywhere magnitude bound.  The tensor carrier
`H` and the initial-link carrier `H1` remain independent, and neither is
identified with `H0`.  No signed equation-(5.79) identity, literal printed
(5.81), full printed (5.82), allowed-far product, cancellation, individual
cumulant identity, Proposition 5.18 conclusion, zero-time correlation bound,
or Theorem-1 conclusion is asserted.
-/

namespace Boltzmann.Main

open Boltzmann.Combinatorics Boltzmann.Estimates Boltzmann.Kinetic
  Boltzmann.Molecule Boltzmann.Statistical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false

/-- The time-zero identity of a paper solution transports the source's
essential-supremum Maxwellian estimate (1.16) to the normalized initial
density, and velocity integration gives its exact finite-dimensional Gaussian
spatial-density constant. -/
theorem aeSpatialDensityBound_initial_of_paperSolution_maxwellianEssSupBound
    {d : ℕ} {beta A T : ℝ} (hT : 0 ≤ T)
    (f0 : OneParticleProbabilityDensity d) {f : TimeDependentDensity d}
    (solution : PaperBoltzmannSolution T (fun z ↦ f0 z) f)
    (hmax : maxwellianEssSupBound beta A f T) :
    AESpatialDensityBound (fun z ↦ f0 z)
      (ENNReal.ofReal A * gaussianMass (2 * beta) d) := by
  have hzero : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  have hweighted := hmax 0 hzero
  rw [solution.initial_eq] at hweighted
  exact ae_spatialDensity_le_of_essSup f0.measurable_toFun hweighted

/-- A paper solution with the source Maxwellian estimate and an explicit
endpoint-forest realization supplies the concrete tensor-to-molecule
equation-(5.79) magnitude majorant throughout the logarithmic particle range.
The final factor is the actual complete `Molecule.initialLinkFactor`. -/
theorem exists_pos_grandCanonicalWeightedEquation579ConcretePenroseTensorCarrierMagnitudeSeries_ae_le_initialDensityProduct_mul_initialLinkFactor_of_endpointForest_of_maxwellianEssSupBound_of_cast_le_log_fixedScales
    (d L : ℕ) (beta A T : ℝ)
    (hd : 2 ≤ d) (hbeta : 0 < beta) (hT : 0 ≤ T) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.DimensionCompatible d → parameters.L = L →
        parameters.epsilon ≤ epsilon0 →
        ∀ {data : Proposition325Dependencies d parameters}
          {classes : Proposition325ClassEnumerations parameters}
          {integrals : Proposition325IntegralRealizations d parameters data.fA
            classes},
          Proposition325Equation316 data classes integrals →
          ∀ (f : TimeDependentDensity d),
            PaperBoltzmannSolution T
                (fun w ↦ data.initialOneParticleDensity w) f →
            maxwellianEssSupBound beta A f T →
            ∀ {s : ℕ}, (s : ℝ) ≤ |Real.log parameters.epsilon| →
              ∀ (H H1 : PaperLabelSubset s)
                (F : {output : Equation579UnorderedPenroseForest H1 //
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
                Equation579MoleculeRemainingEndpointForestRealization bridge →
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
  have htwoBeta : 0 < 2 * beta := mul_pos (by norm_num) hbeta
  have hrho_top :
      ENNReal.ofReal A * gaussianMass (2 * beta) d ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (gaussianMass_ne_top htwoBeta d)
  obtain ⟨epsilon0, hepsilon0, hspatial⟩ :=
    exists_pos_grandCanonicalWeightedEquation579ConcretePenroseTensorCarrierMagnitudeSeries_ae_le_initialDensityProduct_mul_initialLinkFactor_of_aeSpatialDensityBound_of_cast_le_log_fixedScales
      d L (ENNReal.ofReal A * gaussianMass (2 * beta) d) hd hrho_top
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro parameters hdimension hL hepsilon data classes integrals h316 f
    solution hmax s hslog H H1 F molecule moleculeWellFormed labels bridge
    boundary realization
  have hrho :
      AESpatialDensityBound
        (fun w ↦ data.initialOneParticleDensity w)
        (ENNReal.ofReal A * gaussianMass (2 * beta) d) :=
    aeSpatialDensityBound_initial_of_paperSolution_maxwellianEssSupBound
      hT data.initialOneParticleDensity solution hmax
  exact
    hspatial parameters hdimension hL hepsilon h316 hslog H H1 hrho F bridge
      boundary
        (remainingInitialLinks_card_le_H1_of_endpointForest bridge realization)

end

end Boltzmann.Main
