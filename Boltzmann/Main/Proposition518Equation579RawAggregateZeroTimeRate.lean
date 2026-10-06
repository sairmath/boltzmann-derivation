module

public import Boltzmann.Main.Proposition518Equation579H0FAZeroCumulantMaxwellianExcludedOverlapLogRate
public import Boltzmann.Main.Proposition518Equation579H0SelectedForestAllH0ZeroTimeRate
public import Boltzmann.Main.Proposition518Equation579RawAggregateCumulantRate

/-!
# Raw-aggregate generated zero-time rate

## Source map

Equation (1.18) on printed page 6 defines the generated correlation error;
the conclusions below specialize it to time zero.  The Maxwellian hypothesis
in the last theorem is the supplied equation-(1.16) bound on the same page.

Equations (3.15)--(3.16) on printed page 34 give the finite layer-zero
cumulant expansion and its normalized initial one-particle tensor.  The
zero-layer clause of equation (3.18), also on page 34, and the explicit
layer-zero truncation match identify this expansion with the generated
zero-time correlation.  Equation (5.70) on printed page 54 is the matching
canonical target.

The imported raw-aggregate rate completes the equation-(5.79) route on
printed page 55 at the level needed here.  It uses the structural empty-fiber
normalization and the selected-forest estimates toward equations
(5.80)--(5.82) on printed pages 55--56 to bound the layer-zero cumulant gap.
That theorem constructs the raw aggregate internally from equations (3.15),
(3.16), and (3.18), the layer-zero match, and the supplied initial-law and
original-flow matches.  Consequently the first theorem below applies the
exact correlation-error bridge with no individual retained-carrier
representation and leaves one literal hard-core excluded-overlap term.

For the second theorem, `sourceRate` is the midpoint between the requested
rate and the minimum of the initial-link and dimensional exponents.  The
aggregate-gap threshold, the independent excluded-overlap estimate from
Step 5 on printed page 62, and the finite two-power absorber are intersected
without changing `parameters.epsilon`.  The excluded-overlap mass occurs
once in the bridge, is estimated once, and joins the gap as exactly the two
entries of `Fin 2` at the common midpoint exponent.

The last theorem derives the finite spatial-density cap from a supplied paper
solution and equation-(1.16) Maxwellian essential-supremum bound.  The cap is
`ENNReal.ofReal A * gaussianMass (2 * beta) d`; positivity of `beta` gives
the required finiteness.

## Scope and nonclaims

No declaration assumes `Proposition325EmptyCumulant`, an individual
`RepresentationAt`, or a global concrete-signed representation.  The
structural equations, layer-zero match, initial-law match, original-flow
match, spatial-density input, paper solution, and Maxwellian estimate remain
explicit where they are used; this module does not construct those data.
The same diameter `parameters.epsilon` is used throughout, and no aggregate
identity is reversed termwise or exchanged with an infinite integral.

Positivity of `targetRate` is not assumed, so the proved power inequality is
not independently asserted to decay.  The fixed-scale threshold depends on
the supplied density cap, and the Maxwellian terminal depends on `beta` and
`A`.  These theorems do not construct a termwise full equation (5.79), prove
printed equation (5.81) or the complete equation (5.82), supply the missing
`B0` estimate, or establish the positive-time part of Proposition 5.18.
Accordingly they do not prove Proposition 5.18 in full or Theorem 1.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Combinatorics Boltzmann.Estimates Boltzmann.Kinetic
  Boltzmann.Molecule Boltzmann.Statistical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false
set_option warningAsError true

/-- The constructed raw aggregate gap rate controls the genuine generated
zero-time error, leaving exactly one literal hard-core complement term. -/
theorem
    exists_pos_correlationErrorL1_zero_le_epsilonPower_add_excludedOverlap_of_initialLaw_fixedScales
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
          Proposition325Equation315 data →
          Proposition325Equation316 data classes integrals →
          Proposition325Equation318 data classes integrals →
          Proposition325LayerZeroTruncationMatch data →
          data.MatchesOriginalFlow initial originalFlow →
          data.MatchesInitialLaw initial →
          ∀ {s : ℕ}, 1 ≤ s →
            (s : ℝ) ≤ |Real.log parameters.epsilon| →
            AESpatialDensityBound
                (fun w ↦ data.initialOneParticleDensity w) rho →
            correlationErrorL1 parameters.epsilon
                (originalGrandCanonicalEvolution originalFlow.regularity
                  originalFlow.dimension_at_least_two
                  parameters.epsilon_positive initial.oneParticleDensity)
                s 0 initial.oneParticleDensity ≤
              ENNReal.ofReal (parameters.epsilon ^ targetRate) +
                ∫⁻ z in (Boltzmann.nonoverlapSet d s parameters.epsilon)ᶜ,
                  productDensity initial.oneParticleDensity z ∂volume := by
  obtain ⟨epsilon0, hepsilon0, hgapRate⟩ :=
    exists_pos_layerZeroCumulantExpansionGapL1_le_epsilonPower_of_initialLaw_fixedScales
      d L rho hd hrho_top targetRate htargetUpsilon htargetDimension
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro parameters hdimension hL hepsilon data classes integrals initial
    originalFlow h315 h316 h318 hzero hflow hinitial s hs1 hslog hrho
  have hsA : s ≤ parameters.A 0 :=
    ((parameters.A_terminal_spec s).2 hslog).trans
      (A_terminal_le_A_zero parameters hdimension (by omega))
  have hgap :=
    hgapRate parameters hdimension hL hepsilon data classes integrals initial
      originalFlow h315 h316 h318 hzero hflow hinitial hs1 hslog hrho
  exact
    (correlationErrorL1_zero_le_layerZeroCumulantExpansionGapL1_add_excludedOverlap
      hinitial hflow h315 h318 hzero h316 hs1 hsA).trans
        (add_le_add hgap le_rfl)

/-- The aggregate gap and the single excluded-overlap term are estimated at
one common midpoint exponent and absorbed as exactly two powers. -/
theorem
    exists_pos_correlationErrorL1_zero_le_epsilonPower_of_initialLaw_fixedScales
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
          Proposition325Equation315 data →
          Proposition325Equation316 data classes integrals →
          Proposition325Equation318 data classes integrals →
          Proposition325LayerZeroTruncationMatch data →
          data.MatchesOriginalFlow initial originalFlow →
          data.MatchesInitialLaw initial →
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
  let sourceRate : ℝ :=
    (targetRate + min (initialLinkUpsilon d) (d : ℝ)) / 2
  have htargetMin :
      targetRate < min (initialLinkUpsilon d) (d : ℝ) :=
    lt_min htargetUpsilon htargetDimension
  have htargetSource : targetRate < sourceRate := by
    dsimp [sourceRate]
    linarith
  have hsourceMin :
      sourceRate < min (initialLinkUpsilon d) (d : ℝ) := by
    dsimp [sourceRate]
    linarith
  have hsourceUpsilon : sourceRate < initialLinkUpsilon d :=
    hsourceMin.trans_le (min_le_left _ _)
  have hsourceDimension : sourceRate < (d : ℝ) :=
    hsourceMin.trans_le (min_le_right _ _)
  obtain ⟨epsilonSelected, hepsilonSelected, hselected⟩ :=
    exists_pos_correlationErrorL1_zero_le_epsilonPower_add_excludedOverlap_of_initialLaw_fixedScales
      d L rho hd hrho_top sourceRate hsourceUpsilon hsourceDimension
  obtain ⟨epsilonOverlap, hepsilonOverlap, hoverlap⟩ :=
    exists_pos_lintegral_productDensity_compl_nonoverlapSet_le_rpow_of_aeSpatialDensityBound_of_cast_le_log
      d rho sourceRate (by omega) hrho_top hsourceDimension
  let rates : Fin 2 → ℝ := ![sourceRate, sourceRate]
  have hrates : ∀ i : Fin 2, targetRate < rates i := by
    intro i
    fin_cases i <;> simp [rates, htargetSource]
  obtain ⟨epsilonSum, hepsilonSum, hsum⟩ :=
    exists_pos_finset_sum_ofReal_rpow_le_ofReal_rpow
      Finset.univ rates targetRate (fun i _ ↦ hrates i)
  let epsilon0 : ℝ := min epsilonSelected (min epsilonOverlap epsilonSum)
  have hepsilon0 : 0 < epsilon0 :=
    lt_min hepsilonSelected (lt_min hepsilonOverlap hepsilonSum)
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro parameters hdimension hL hepsilon data classes integrals initial
    originalFlow h315 h316 h318 hzero hflow hinitial s hs1 hslog hrho
  have hselectedBound :=
    hselected parameters hdimension hL
      (hepsilon.trans (min_le_left _ _)) data classes integrals initial
      originalFlow h315 h316 h318 hzero hflow hinitial hs1 hslog hrho
  have hoverlapData :=
    hoverlap parameters.epsilon parameters.epsilon_positive
      (hepsilon.trans ((min_le_right _ _).trans (min_le_left _ _)))
      s hslog data.initialOneParticleDensity hrho
  have hoverlapInitial :
      (∫⁻ z in (Boltzmann.nonoverlapSet d s parameters.epsilon)ᶜ,
          productDensity initial.oneParticleDensity z ∂volume) ≤
        ENNReal.ofReal (parameters.epsilon ^ sourceRate) := by
    simpa only [hinitial.1] using hoverlapData
  have hpowers :
      ENNReal.ofReal (parameters.epsilon ^ sourceRate) +
          ENNReal.ofReal (parameters.epsilon ^ sourceRate) ≤
        ENNReal.ofReal (parameters.epsilon ^ targetRate) := by
    simpa [rates, Fin.sum_univ_succ] using
      hsum parameters.epsilon parameters.epsilon_positive
        (hepsilon.trans ((min_le_right _ _).trans (min_le_right _ _)))
  exact hselectedBound.trans
    ((add_le_add le_rfl hoverlapInitial).trans hpowers)

/-- A paper solution and the equation-(1.16) Maxwellian essential-supremum
hypothesis construct the finite spatial-density cap for the representation-
free raw-aggregate generated zero-time rate. -/
theorem
    exists_pos_correlationErrorL1_zero_le_epsilonPower_of_initialLaw_of_paperSolution_maxwellianEssSupBound_of_cast_le_log_fixedScales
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
              data.fA classes)
            (initial : Proposition325InitialLaw d parameters)
            (originalFlow : Proposition325OriginalFlowRealization d),
            Proposition325Equation315 data →
            Proposition325Equation316 data classes integrals →
            Proposition325Equation318 data classes integrals →
            Proposition325LayerZeroTruncationMatch data →
            data.MatchesOriginalFlow initial originalFlow →
            data.MatchesInitialLaw initial →
            ∀ (f : TimeDependentDensity d),
              PaperBoltzmannSolution T
                  (fun w ↦ data.initialOneParticleDensity w) f →
              maxwellianEssSupBound beta A f T →
              ∀ {s : ℕ}, 1 ≤ s →
                (s : ℝ) ≤ |Real.log parameters.epsilon| →
                correlationErrorL1 parameters.epsilon
                    (originalGrandCanonicalEvolution
                      originalFlow.regularity
                      originalFlow.dimension_at_least_two
                      parameters.epsilon_positive initial.oneParticleDensity)
                    s 0 initial.oneParticleDensity ≤
                  ENNReal.ofReal (parameters.epsilon ^ targetRate) := by
  let rho : ℝ≥0∞ := ENNReal.ofReal A * gaussianMass (2 * beta) d
  have htwoBeta : 0 < 2 * beta := mul_pos (by norm_num) hbeta
  have hrho_top : rho ≠ ⊤ := by
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (gaussianMass_ne_top htwoBeta d)
  obtain ⟨epsilon0, hepsilon0, hrate⟩ :=
    exists_pos_correlationErrorL1_zero_le_epsilonPower_of_initialLaw_fixedScales
      d L rho hd hrho_top targetRate htargetUpsilon htargetDimension
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro T hT parameters hdimension hL hepsilon data classes integrals initial
    originalFlow h315 h316 h318 hzero hflow hinitial f solution hmax s hs1
    hslog
  exact hrate parameters hdimension hL hepsilon data classes integrals initial
    originalFlow h315 h316 h318 hzero hflow hinitial hs1 hslog
      (aeSpatialDensityBound_initial_of_paperSolution_maxwellianEssSupBound
        hT data.initialOneParticleDensity solution hmax)

end

end Boltzmann.Main
