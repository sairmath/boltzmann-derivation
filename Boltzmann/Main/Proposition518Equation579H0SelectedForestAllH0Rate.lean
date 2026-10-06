module

public import Boltzmann.Estimates.Proposition518Equation579H0SelectedForestAllH0MixedPower
public import Boltzmann.Main.Proposition518Equation579H0SelectedForestCumulantIntegral
public import Boltzmann.Main.Proposition518Equation579H0SelectedForestPreAbsorptionThreshold

/-!
# All-target selected-forest integral and cumulant rates

## Source map and scope

Equation (3.15), printed on page 34, is the finite outer sum over target
subsets.  Equation (3.16) on the same page supplies the normalized initial
one-particle density used by the committed cumulant-integral bridge.  The
empty-target convention and equation-(3.16) identity remain explicit
premises of the actual layer-zero conclusions.

Equations (5.79)--(5.80), printed on page 55, motivate the exact retained
branch integrals and their selected-forest mixed-power majorants.  The first
theorem intersects the fixed-scale per-target integration threshold with the
all-nonempty-target mixed-power threshold.  The resulting inequality is the
corrected route toward equations (5.81)--(5.82), printed on page 56, using
the page-62 logarithmic-power absorber.  It is a finite sum of individual
`lintegral` values; no sum--integral interchange is performed.

The fixed binders `d`, `L`, finite `rho`, and `targetRate`, together with
`2 <= d`, `targetRate < initialLinkUpsilon d`, and `targetRate < d`, occur
before the positive threshold.  Parameters, dependencies, the sector and its
logarithmic cap, and the supplied spatial-density bound occur after it.  Both
threshold components receive exactly the same `parameters.epsilon`.

The second theorem composes the first with the committed actual-cumulant
integral seam.  It retains the exact empty-cumulant convention, equation
(3.16), and a supplied forward `RepresentationAt` for every nonempty `H0`.
The final theorem replaces that family by the stronger globally quantified
concrete-signed representation.  Its fixed-sector upper bound is derived
from the logarithmic cap; the lower-sector condition required by the global
representation is derived target by target from nonemptiness.

## Nonclaims

No declaration constructs the spatial-density bound, empty convention,
equation-(3.16) witness, or cumulant representation.  The global
concrete-signed premise remains stronger than the nonempty fixed-sector
family.  No aggregate estimate is reversed to obtain a termwise statement,
and no infinite sum--integral interchange or target-cardinality loss occurs.
Positivity of `targetRate` is not assumed, so the displayed power is not
claimed to decay.  The threshold depends on `rho` and is not uniform in it.
There is no excluded-overlap or zero-time correlation estimate, full equation
(5.78), full equation (5.79), printed equation (5.81), complete equation
(5.82), Proposition 5.18, the missing `B0` estimate, or Theorem 1.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Combinatorics Boltzmann.Estimates Boltzmann.Molecule
  Boltzmann.Statistical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false
set_option warningAsError true

/-- The fixed-scale integration and all-target mixed-power thresholds share
one epsilon and bound the complete nonempty-target sum of exact local branch
integrals without a target-cardinality multiplier. -/
theorem
    exists_pos_sum_nonemptyH0_equation579H0SelectedPreAbsorptionIntegralSum_le_epsilonPower_fixedScales
    (d L : ℕ) (rho : ℝ≥0∞)
    (hd : 2 ≤ d) (hrho_top : rho ≠ ⊤)
    (targetRate : ℝ)
    (htargetUpsilon : targetRate < initialLinkUpsilon d)
    (htargetDimension : targetRate < (d : ℝ)) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.DimensionCompatible d → parameters.L = L →
        parameters.epsilon ≤ epsilon0 →
        ∀ (data : Proposition325Dependencies d parameters) {s : ℕ},
          (s : ℝ) ≤ |Real.log parameters.epsilon| →
          AESpatialDensityBound
              (fun w ↦ data.initialOneParticleDensity w) rho →
          (∑ H0 ∈ (Finset.univ : Finset (PaperLabelSubset s)).filter
              (fun H0 ↦ H0.1.Nonempty),
            equation579H0SelectedPreAbsorptionIntegralSum data H0) ≤
              ENNReal.ofReal (parameters.epsilon ^ targetRate) := by
  obtain ⟨epsilonIntegral, hepsilonIntegral, hintegral⟩ :=
    exists_pos_equation579H0SelectedPreAbsorptionIntegralSum_le_mixedPowerSum_fixedScales
      d L rho hd hrho_top
  obtain ⟨epsilonRate, hepsilonRate, hrate⟩ :=
    exists_pos_sum_nonemptyH0_equation579H0SelectedPreAbsorptionMixedPowerSum_le_epsilonPower
      d rho (by omega) hrho_top targetRate htargetUpsilon htargetDimension
  refine ⟨min epsilonIntegral epsilonRate,
    lt_min hepsilonIntegral hepsilonRate, ?_⟩
  intro parameters hdimension hL hepsilon data s hs hrho
  have hepsilonIntegralLe : parameters.epsilon ≤ epsilonIntegral :=
    hepsilon.trans (min_le_left _ _)
  have hepsilonRateLe : parameters.epsilon ≤ epsilonRate :=
    hepsilon.trans (min_le_right _ _)
  calc
    (∑ H0 ∈ (Finset.univ : Finset (PaperLabelSubset s)).filter
        (fun H0 ↦ H0.1.Nonempty),
      equation579H0SelectedPreAbsorptionIntegralSum data H0) ≤
        ∑ H0 ∈ (Finset.univ : Finset (PaperLabelSubset s)).filter
          (fun H0 ↦ H0.1.Nonempty),
        equation579H0SelectedPreAbsorptionMixedPowerSum data H0 rho := by
      apply Finset.sum_le_sum
      intro H0 _hH0
      exact hintegral parameters hdimension hL hepsilonIntegralLe data hs
        H0 hrho
    _ ≤ ENNReal.ofReal (parameters.epsilon ^ targetRate) :=
      hrate parameters hepsilonRateLe data hs

/-- The actual nonempty layer-zero cumulant gap inherits the all-target
epsilon-power bound.  No positivity of the requested exponent is needed for
the inequality. -/
theorem
    exists_pos_layerZeroCumulantExpansionGapL1_le_epsilonPower_fixedScales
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
            classes) {s : ℕ},
          (s : ℝ) ≤ |Real.log parameters.epsilon| →
          Proposition325EmptyCumulant data →
          Proposition325Equation316 data classes integrals →
          (∀ H0 : PaperLabelSubset s, H0.1.Nonempty →
            Proposition518Equation579H0TensorAmbientSeriesCumulantRepresentationAt
              data H0) →
          AESpatialDensityBound
              (fun w ↦ data.initialOneParticleDensity w) rho →
          paperConfigurationL1Norm (fun z : PaperConfiguration d s ↦
              proposition325LayerZeroCumulantExpansion data s z -
                oneParticleTensorComplement (data.fA 0) ∅ z) ≤
            ENNReal.ofReal (parameters.epsilon ^ targetRate) := by
  obtain ⟨epsilon0, hepsilon0, hrate⟩ :=
    exists_pos_sum_nonemptyH0_equation579H0SelectedPreAbsorptionIntegralSum_le_epsilonPower_fixedScales
      d L rho hd hrho_top targetRate htargetUpsilon htargetDimension
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro parameters hdimension hL hepsilon data classes integrals s hs hEmpty
    h316 hrepresentation hrho
  calc
    paperConfigurationL1Norm (fun z : PaperConfiguration d s ↦
        proposition325LayerZeroCumulantExpansion data s z -
          oneParticleTensorComplement (data.fA 0) ∅ z) ≤
      ∑ H0 ∈ (Finset.univ : Finset (PaperLabelSubset s)).filter
          (fun H0 ↦ H0.1.Nonempty),
        equation579H0SelectedPreAbsorptionIntegralSum data H0 :=
      layerZeroCumulantExpansionGapL1_le_sum_preAbsorptionIntegralSum
        hEmpty h316 hrepresentation
    _ ≤ ENNReal.ofReal (parameters.epsilon ^ targetRate) :=
      hrate parameters hdimension hL hepsilon data hs hrho

/-- The global concrete-signed representation supplies the exact nonempty
fixed-sector representation family required by the actual layer-zero rate. -/
theorem
    exists_pos_layerZeroCumulantExpansionGapL1_le_epsilonPower_of_concreteSigned_fixedScales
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
            classes) {s : ℕ},
          (s : ℝ) ≤ |Real.log parameters.epsilon| →
          Proposition325EmptyCumulant data →
          Proposition325Equation316 data classes integrals →
          Proposition518Equation579ConcreteSignedCumulantRepresentation data
              (fun _s H0 H1 _F z ↦
                equation579AmbientSeriesRealCoefficient data H0 H1 z) →
          AESpatialDensityBound
              (fun w ↦ data.initialOneParticleDensity w) rho →
          paperConfigurationL1Norm (fun z : PaperConfiguration d s ↦
              proposition325LayerZeroCumulantExpansion data s z -
                oneParticleTensorComplement (data.fA 0) ∅ z) ≤
            ENNReal.ofReal (parameters.epsilon ^ targetRate) := by
  obtain ⟨epsilon0, hepsilon0, hrate⟩ :=
    exists_pos_layerZeroCumulantExpansionGapL1_le_epsilonPower_fixedScales
      d L rho hd hrho_top targetRate htargetUpsilon htargetDimension
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro parameters hdimension hL hepsilon data classes integrals s hs hEmpty
    h316 hrepresentation hrho
  have hsA : s ≤ parameters.A 0 :=
    ((parameters.A_terminal_spec s).2 hs).trans
      (A_terminal_le_A_zero parameters hdimension (by omega))
  exact hrate parameters hdimension hL hepsilon data classes integrals hs
    hEmpty h316
      (all_nonempty_H0TensorAmbientSeriesCumulantRepresentations_of_concreteSigned
        hrepresentation hsA)
    hrho

end

end Boltzmann.Main
