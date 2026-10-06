module

public import Boltzmann.Estimates.MaxwellianDensity
public import Boltzmann.Kinetic.IntervalClassicalSolution
public import Boltzmann.Main.ConcreteModel
public import Boltzmann.Main.Proposition518Equation579H0FAZeroCumulantMagnitudeConsumer

/-!
# Finite-classical initial density into one actual H0 cumulant estimate

Source: equation (1.13) and the Maxwellian essential-supremum bound (1.16),
printed pages 5--6, equation (3.16), page 34, and the canonical-H0 cumulant
expansion (5.79)--(5.82), pages 55--56, arXiv:2408.07818v3.

The SAME finite-interval classical solution supplies its initial identity.
Existing Gaussian velocity integration gives the initial spatial bound with
exact constant `ENNReal.ofReal A * gaussianMass (2 * beta) d`. The existing
actual-cumulant consumer then chooses its threshold before T and all later
data. No extension to the stronger legacy solution class is constructed.

Equation (3.16), the actual cumulant representation and bottom-forest sources
remain explicit. This proves neither those inputs nor full P5.18, A.1,
an epsilon error rate, PDE existence or a solution-class equivalence.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Combinatorics Boltzmann.Estimates Boltzmann.Kinetic
  Boltzmann.Molecule Boltzmann.Statistical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false
set_option warningAsError true

/-- The SAME finite-classical initial density inherits the source Maxwellian
essential-supremum bound and its exact Gaussian spatial-marginal constant. -/
theorem aeSpatialDensityBound_initial_of_finiteIntervalClassicalSolution_maxwellianEssSupBound
    {d : ℕ} {beta A T : ℝ} (hT : 0 ≤ T)
    (f0 : OneParticleProbabilityDensity d) {f : TimeDependentDensity d}
    (solution : FiniteIntervalClassicalBoltzmannSolution T
      (fun z ↦ f0 z) f)
    (hmax : maxwellianEssSupBound beta A f T) :
    AESpatialDensityBound (fun z ↦ f0 z)
      (ENNReal.ofReal A * gaussianMass (2 * beta) d) := by
  have hweighted := hmax 0 ⟨le_rfl, hT⟩
  rw [solution.equation.initial_eq] at hweighted
  exact ae_spatialDensity_le_of_essSup f0.measurable_toFun hweighted

/-- The finite-classical source removes the primitive spatial bound from
the ONE actual H0 cumulant consumer. Its fixed threshold precedes T and all
physical, solution, representation and bottom-forest data. -/
theorem
    exists_pos_abs_cumulant_ae_le_H0FAZeroTensorMoleculeMajorant_of_finiteIntervalClassicalSolution_maxwellianEssSupBound_of_cast_le_log_fixedScales
    (d L : ℕ) (beta A : ℝ)
    (hd : 2 ≤ d) (hbeta : 0 < beta) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (T : ℝ), 0 ≤ T →
        ∀ (parameters : Proposition325Parameters),
          parameters.DimensionCompatible d → parameters.L = L →
          parameters.epsilon ≤ epsilon0 →
          ∀ (data : Proposition325Dependencies d parameters)
            (classes : Proposition325ClassEnumerations parameters)
            (integrals : Proposition325IntegralRealizations d parameters
              data.fA classes),
            Proposition325Equation316 data classes integrals →
            ∀ (f : TimeDependentDensity d),
              FiniteIntervalClassicalBoltzmannSolution T
                  (fun w ↦ data.initialOneParticleDensity w) f →
              maxwellianEssSupBound beta A f T →
              ∀ {s : ℕ},
                (s : ℝ) ≤ |Real.log parameters.epsilon| →
                ∀ (H0 : PaperLabelSubset s),
                  Proposition518Equation579H0TensorAmbientSeriesCumulantRepresentationAt
                      data H0 →
                  ∀
                  (sources : (H1 : PaperLabelSubset s) →
                    (F : {output : Equation579UnorderedPenroseForest H1 //
                      output ∈
                        (equation579UnorderedPenroseSpecification H1).range
                          (equation579UnorderedPenrosePossibleEdges H1)}) →
                    (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
                        (equation579UnorderedPenroseSpecification H1) F = H0 →
                      Equation579RetainedMoleculeBottomForestSource
                        (d := d) H1 F),
                    ∀ᵐ z : PaperConfiguration d s ∂volume,
                      |data.cumulant H0.1 0
                          (restrictPaperConfiguration H0 z)| ≤
                        equation579H0FAZeroCumulantMoleculeMajorant
                          data H0 sources z := by
  have htwoBeta : 0 < 2 * beta := mul_pos (by norm_num) hbeta
  have hrho_top : ENNReal.ofReal A * gaussianMass (2 * beta) d ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (gaussianMass_ne_top htwoBeta d)
  obtain ⟨epsilon0, hepsilon0, hconsumer⟩ :=
    exists_pos_abs_cumulant_ae_le_H0FAZeroTensorMoleculeMajorant
      d L (ENNReal.ofReal A * gaussianMass (2 * beta) d) hd hrho_top
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro T hT parameters hdimension hL hepsilon data classes integrals h316
    f solution hmax s hslog H0 hrepresentation sources
  have hs1 : 1 ≤ s := by
    obtain ⟨label, hlabel⟩ := hrepresentation.1
    have hlabelPaper : label ∈ paperParticleLabelSet s :=
      (Finset.mem_powerset.mp H0.2) hlabel
    rw [paperParticleLabelSet] at hlabelPaper
    exact (Finset.mem_Icc.mp hlabelPaper).1.trans (Finset.mem_Icc.mp hlabelPaper).2
  exact hconsumer parameters hdimension hL hepsilon data classes integrals
    h316 hs1 hslog H0 hrepresentation sources
      (aeSpatialDensityBound_initial_of_finiteIntervalClassicalSolution_maxwellianEssSupBound
        hT data.initialOneParticleDensity solution hmax)

end

end Boltzmann.Main
