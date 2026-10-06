module

public import Boltzmann.Main.Proposition518Equation579H0SelectedForestAllH0ZeroTimeRate
public import Boltzmann.Main.Proposition518Equation579PenroseFiberCumulantRepresentationBoundary

/-!
# Nonempty raw Penrose-fiber generated zero-time rate

## Source map and exact bridge

Equations (1.16) and (1.18), printed page 6, supply respectively the
Maxwellian input used by the final corollary and the generated correlation
error specialized here to time zero.  Equations (3.15)--(3.16) and (3.18),
printed page 34, supply the layer-zero cumulant decomposition, normalized
initial tensor, and zero-error clause consumed by the committed all-target
selected-forest endpoint.

Equations (5.76)--(5.77) and (5.79), printed page 55, motivate the supplied
nonempty raw Penrose-fiber representation.  The private adapter applies the
committed pointwise finite Penrose-fiber factorization in the forward
direction, target by target, to obtain exactly the canonical nonempty
`RepresentationAt` family.  This is the corrected route toward equations
(5.81)--(5.82), printed page 56.  The independent excluded-overlap absorption
comes from Step 5 on printed page 62.

## Quantifiers and scope

The two public statements preserve the fixed-scale binder order and the same
`parameters.epsilon` from the committed endpoints.  The logarithmic sector
cap and dimension compatibility derive `s <= parameters.A 0` internally.
The Maxwellian terminal derives only the finite spatial-density cap; the
nonempty raw representation remains supplied.  No empty-target normalization
or globally quantified concrete-signed representation is requested.

## Nonclaims

The nonempty raw Penrose-fiber cumulant identity is still a substantive
missing premise and is not constructed here.  No aggregate identity is
reversed to obtain a termwise fact, and no infinite sum--integral interchange
occurs.  No declaration identifies the certified Penrose output range with
all paper forests, constructs a paper `L1` or `L1 union L2`, or proves full
equation (5.78), full equation (5.79), printed equation (5.81), complete
equation (5.82), Proposition 5.18, the missing `B0` estimate, a positive-time
estimate, or Theorem 1.  Positivity of `targetRate` is not assumed, so the
power bound is not called decay.  The generic threshold depends on `rho` and
is not uniform in it; the Maxwellian endpoint instead depends on `A` and
`beta`.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Combinatorics Boltzmann.Estimates Boltzmann.Kinetic
  Boltzmann.Molecule Boltzmann.Statistical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false
set_option warningAsError true

/-- In one admissible sector, the supplied nonempty raw Penrose-fiber identity
projects to exactly the nonempty canonical representation family consumed by
the selected-forest rate. -/
private theorem
    all_nonempty_H0TensorAmbientSeriesCumulantRepresentations_of_nonemptyPenroseFiber
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    (hrepresentation :
      Proposition518Equation579NonemptyPenroseFiberCumulantRepresentation data)
    (hs1 : 1 ≤ s) (hsA : s ≤ parameters.A 0) :
    ∀ H0 : PaperLabelSubset s, H0.1.Nonempty →
      Proposition518Equation579H0TensorAmbientSeriesCumulantRepresentationAt
        data H0 := by
  intro H0 hH0
  refine ⟨hH0, ?_⟩
  filter_upwards [hrepresentation s hs1 hsA H0 hH0] with z hz
  exact hz.trans
    (equation579H0FilteredPenroseFiberGraphSum_eq_ambientSeriesSum data H0 z)

/-- One supplied nonempty raw Penrose-fiber representation replaces the
per-target canonical representation family in the fixed-density generated
zero-time rate. -/
theorem
    exists_pos_correlationErrorL1_zero_le_epsilonPower_of_allH0SelectedForest_of_nonemptyPenroseFiber_fixedScales
    (d L : ℕ) (rho : ℝ≥0∞)
    (hd : 2 ≤ d) (hrho_top : rho ≠ ⊤)
    (targetRate : ℝ)
    (htargetUpsilon : targetRate < initialLinkUpsilon d)
    (htargetDimension : targetRate < (d : ℝ)) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.DimensionCompatible d → parameters.L = L →
        parameters.epsilon ≤ epsilon0 →
        ∀ (data : Proposition325Dependencies d parameters)
          (classes : Proposition325ClassEnumerations parameters)
          (integrals : Proposition325IntegralRealizations d parameters data.fA
            classes)
          (initial : Proposition325InitialLaw d parameters)
          (originalFlow : Proposition325OriginalFlowRealization d),
          data.MatchesInitialLaw initial →
          data.MatchesOriginalFlow initial originalFlow →
          Proposition325Equation315 data →
          Proposition325Equation318 data classes integrals →
          Proposition325LayerZeroTruncationMatch data →
          Proposition325EmptyCumulant data →
          Proposition325Equation316 data classes integrals →
          Proposition518Equation579NonemptyPenroseFiberCumulantRepresentation
            data →
          ∀ {s : ℕ}, 1 ≤ s →
            (s : ℝ) ≤ |Real.log parameters.epsilon| →
            AESpatialDensityBound
                (fun w ↦ data.initialOneParticleDensity w) rho →
            correlationErrorL1 parameters.epsilon
                (originalGrandCanonicalEvolution originalFlow.regularity
                  originalFlow.dimension_at_least_two
                  parameters.epsilon_positive initial.oneParticleDensity)
                s 0 initial.oneParticleDensity ≤
              ENNReal.ofReal (parameters.epsilon ^ targetRate) := by
  obtain ⟨epsilon0, hepsilon0, hrate⟩ :=
    exists_pos_correlationErrorL1_zero_le_epsilonPower_of_allH0SelectedForest_fixedScales
      d L rho hd hrho_top targetRate htargetUpsilon htargetDimension
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro parameters hdimension hL hepsilon data classes integrals initial
    originalFlow hinitial hflow h315 h318 hzero hEmpty h316 hrepresentation
    s hs1 hslog hrho
  have hsA : s ≤ parameters.A 0 :=
    ((parameters.A_terminal_spec s).2 hslog).trans
      (A_terminal_le_A_zero parameters hdimension (by omega))
  exact hrate parameters hdimension hL hepsilon data classes integrals initial
    originalFlow hinitial hflow h315 h318 hzero hEmpty h316 hs1 hslog
      (all_nonempty_H0TensorAmbientSeriesCumulantRepresentations_of_nonemptyPenroseFiber
        hrepresentation hs1 hsA)
      hrho

/-- A supplied paper solution and Maxwellian essential-supremum bound provide
the finite density cap for the nonempty raw Penrose-fiber zero-time endpoint. -/
theorem
    exists_pos_correlationErrorL1_zero_le_epsilonPower_of_allH0SelectedForest_of_nonemptyPenroseFiber_of_paperSolution_maxwellianEssSupBound_of_cast_le_log_fixedScales
    (d L : ℕ) (beta A targetRate : ℝ)
    (hd : 2 ≤ d) (hbeta : 0 < beta)
    (htargetUpsilon : targetRate < initialLinkUpsilon d)
    (htargetDimension : targetRate < (d : ℝ)) :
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
            ∀ (initial : Proposition325InitialLaw d parameters)
              (originalFlow : Proposition325OriginalFlowRealization d),
              data.MatchesInitialLaw initial →
              data.MatchesOriginalFlow initial originalFlow →
              Proposition325Equation315 data →
              Proposition325Equation318 data classes integrals →
              Proposition325LayerZeroTruncationMatch data →
              Proposition325EmptyCumulant data →
              ∀ (f : TimeDependentDensity d),
                PaperBoltzmannSolution T
                    (fun w ↦ data.initialOneParticleDensity w) f →
                maxwellianEssSupBound beta A f T →
                Proposition518Equation579NonemptyPenroseFiberCumulantRepresentation
                    data →
                ∀ {s : ℕ}, 1 ≤ s →
                  (s : ℝ) ≤ |Real.log parameters.epsilon| →
                  correlationErrorL1 parameters.epsilon
                      (originalGrandCanonicalEvolution
                        originalFlow.regularity
                        originalFlow.dimension_at_least_two
                        parameters.epsilon_positive
                        initial.oneParticleDensity)
                      s 0 initial.oneParticleDensity ≤
                    ENNReal.ofReal
                      (parameters.epsilon ^ targetRate) := by
  let rho : ℝ≥0∞ :=
    ENNReal.ofReal A * gaussianMass (2 * beta) d
  have htwoBeta : 0 < 2 * beta := mul_pos (by norm_num) hbeta
  have hrho_top : rho ≠ ⊤ := by
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (gaussianMass_ne_top htwoBeta d)
  obtain ⟨epsilon0, hepsilon0, hrate⟩ :=
    exists_pos_correlationErrorL1_zero_le_epsilonPower_of_allH0SelectedForest_of_nonemptyPenroseFiber_fixedScales
      d L rho hd hrho_top targetRate htargetUpsilon htargetDimension
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro T hT parameters hdimension hL hepsilon data classes integrals h316
    initial originalFlow hinitial hflow h315 h318 hzero hEmpty f solution
    hmax hrepresentation s hs1 hslog
  exact hrate parameters hdimension hL hepsilon data classes integrals initial
    originalFlow hinitial hflow h315 h318 hzero hEmpty h316 hrepresentation
    hs1 hslog
      (aeSpatialDensityBound_initial_of_paperSolution_maxwellianEssSupBound
        hT data.initialOneParticleDensity solution hmax)

end

end Boltzmann.Main
