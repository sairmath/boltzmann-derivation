module

public import Boltzmann.Main.Proposition518Equation579H0FAZeroCumulantMaxwellianExcludedOverlapLogRate
public import Boltzmann.Main.Proposition518Equation579H0SelectedForestAllH0Rate

/-!
# All-target selected-forest generated zero-time rate

## Source map and scope

Equation (1.18), printed on page 6, is the generated correlation-error
quantity specialized here to time zero.  The Maxwellian essential-supremum
input in the final corollary is the supplied equation-(1.16) bound on the
same page.

Equations (3.15)--(3.16), printed on page 34, supply the finite target
decomposition and normalized initial tensor.  Equation (3.18), on the same
page, together with the layer-zero truncation match identifies the generated
zero-time correlation with the layer-zero cumulant expansion.  The first
theorem transports that exact almost-everywhere identification and the
equation-(3.16) initial tensor equality through the public correlation-error
bridge.  It leaves the layer-zero gap norm and hard-core excluded-overlap mass
as two literal terms, independently of any cumulant representation.

Equations (5.79)--(5.80), printed on page 55, motivate the exact retained
branch sums.  The imported all-target theorem bounds their finite nonempty
`H0` sum at one `parameters.epsilon`; this is the corrected route toward
equations (5.81)--(5.82), printed on page 56.  The independent excluded-
overlap estimate and finite two-power absorber come from Step 5 on printed
page 62.  One intermediate exponent lies strictly between the requested
target and the minimum of the initial-link and dimensional powers, and all
three positive thresholds are intersected without changing epsilon.

The rate statements retain the supplied initial-law and original-flow
matches, equations (3.15), (3.18), the layer-zero match, empty-cumulant
convention, equation (3.16), and a forward representation at every nonempty
target.  The concrete-signed corollary replaces that family by one stronger
globally quantified representation.  The final corollary derives the finite
spatial-density cap from a supplied paper solution and Maxwellian bound, but
the global representation remains supplied.

## Nonclaims

No declaration constructs the initial/flow matches, equations (3.15),
(3.18), or (3.16), the empty convention, layer-zero match, or cumulant
representation.  In particular, the representation remains the substantive
unresolved equation-(5.79) premise even in the Maxwellian endpoint.  No
aggregate estimate is reversed to obtain a termwise statement and no
infinite sum--integral interchange occurs.  Positivity of `targetRate` is not
assumed, so the proved power inequality is not called decay.  The fixed-scale
threshold depends on the supplied density cap and is not uniform in it.
There is no construction of full equation (5.78), full equation (5.79),
printed equation (5.81), complete equation (5.82), Proposition 5.18, the
missing `B0` estimate, a positive-time estimate, or Theorem 1.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Combinatorics Boltzmann.Estimates Boltzmann.Kinetic
  Boltzmann.Molecule Boltzmann.Statistical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false
set_option warningAsError true

/-- The genuine generated zero-time correlation error is bounded by the
literal layer-zero cumulant gap norm plus the mass outside the hard-core
nonoverlap set. -/
theorem
    correlationErrorL1_zero_le_layerZeroCumulantExpansionGapL1_add_excludedOverlap
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    {initial : Proposition325InitialLaw d parameters}
    {originalFlow : Proposition325OriginalFlowRealization d}
    (hinitial : data.MatchesInitialLaw initial)
    (hflow : data.MatchesOriginalFlow initial originalFlow)
    (h315 : Proposition325Equation315 data)
    (h318 : Proposition325Equation318 data classes integrals)
    (hzero : Proposition325LayerZeroTruncationMatch data)
    (h316 : Proposition325Equation316 data classes integrals)
    (hs1 : 1 ≤ s) (hsA : s ≤ parameters.A 0) :
    correlationErrorL1 parameters.epsilon
        (originalGrandCanonicalEvolution originalFlow.regularity
          originalFlow.dimension_at_least_two
          parameters.epsilon_positive initial.oneParticleDensity)
        s 0 initial.oneParticleDensity ≤
      paperConfigurationL1Norm (fun z : PaperConfiguration d s ↦
          proposition325LayerZeroCumulantExpansion data s z -
            oneParticleTensorComplement (data.fA 0) ∅ z) +
        ∫⁻ z in (Boltzmann.nonoverlapSet d s parameters.epsilon)ᶜ,
          productDensity initial.oneParticleDensity z ∂volume := by
  have hcorrelation : data.correlation s 0 =ᵐ[volume]
      proposition325LayerZeroCumulantExpansion data s := by
    filter_upwards [hzero s hs1 hsA] with z hz
    rw [hz]
    exact truncatedCorrelation_zero_eq_proposition325LayerZeroCumulantExpansion
      h315 h318 hs1 hsA z
  have hinitialReal :
      (fun w : Boltzmann.PhasePoint d ↦
        (initial.oneParticleDensity w).toReal) = data.fA 0 := by
    funext w
    rw [← hinitial.1]
    exact initialOneParticleDensity_toReal_eq_fA_zero h316 w
  have hgap :
      paperConfigurationL1Norm (fun z : PaperConfiguration d s ↦
        data.correlation s 0 z -
          oneParticleTensorComplement
            (fun w ↦ (initial.oneParticleDensity w).toReal) ∅ z) =
        paperConfigurationL1Norm (fun z : PaperConfiguration d s ↦
          proposition325LayerZeroCumulantExpansion data s z -
            oneParticleTensorComplement (data.fA 0) ∅ z) := by
    unfold paperConfigurationL1Norm
    apply lintegral_congr_ae
    filter_upwards [hcorrelation] with z hz
    rw [hz, hinitialReal]
  have hproductFinite :
      ∀ᵐ z : Boltzmann.Configuration d s ∂volume,
        productDensity initial.oneParticleDensity z ≠ ⊤ :=
    Filter.Eventually.of_forall fun z ↦ by
      unfold productDensity
      exact ENNReal.prod_ne_top fun i _ ↦ by
        rw [initial.oneParticleDensity_eq_ofReal]
        exact ENNReal.ofReal_ne_top
  have hbridge :=
    correlationErrorL1_le_paperCorrelationTensorGap_add_excludedOverlap
      hflow s 0 initial.oneParticleDensity
        initial.oneParticleDensity.measurable_toFun hproductFinite
  calc
    correlationErrorL1 parameters.epsilon
        (originalGrandCanonicalEvolution originalFlow.regularity
          originalFlow.dimension_at_least_two
          parameters.epsilon_positive initial.oneParticleDensity)
        s 0 initial.oneParticleDensity ≤
      paperConfigurationL1Norm (fun z : PaperConfiguration d s ↦
          data.correlation s 0 z -
            oneParticleTensorComplement
              (fun w ↦ (initial.oneParticleDensity w).toReal) ∅ z) +
        ∫⁻ z in (Boltzmann.nonoverlapSet d s parameters.epsilon)ᶜ,
          productDensity initial.oneParticleDensity z ∂volume := hbridge
    _ = _ := by rw [hgap]

/-- The all-target integral rate controls the generated zero-time correlation
error while the excluded-overlap mass remains literal. -/
theorem
    exists_pos_correlationErrorL1_zero_le_epsilonPower_add_excludedOverlap_fixedScales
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
          ∀ {s : ℕ}, 1 ≤ s →
            (s : ℝ) ≤ |Real.log parameters.epsilon| →
            (∀ H0 : PaperLabelSubset s, H0.1.Nonempty →
              Proposition518Equation579H0TensorAmbientSeriesCumulantRepresentationAt
                data H0) →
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
  obtain ⟨epsilon0, hepsilon0, hrate⟩ :=
    exists_pos_layerZeroCumulantExpansionGapL1_le_epsilonPower_fixedScales
      d L rho hd hrho_top targetRate htargetUpsilon htargetDimension
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro parameters hdimension hL hepsilon data classes integrals initial
    originalFlow hinitial hflow h315 h318 hzero hEmpty h316 s hs1 hslog
    hrepresentation hrho
  have hsA : s ≤ parameters.A 0 :=
    ((parameters.A_terminal_spec s).2 hslog).trans
      (A_terminal_le_A_zero parameters hdimension (by omega))
  have hzeroTime :=
    correlationErrorL1_zero_le_layerZeroCumulantExpansionGapL1_add_excludedOverlap
      hinitial hflow h315 h318 hzero h316 hs1 hsA
  exact hzeroTime.trans (add_le_add
    (hrate parameters hdimension hL hepsilon data classes integrals hslog
      hEmpty h316 hrepresentation hrho) le_rfl)

/-- The selected-forest rate and independent excluded-overlap estimate combine
to the requested generated zero-time power inequality. -/
theorem
    exists_pos_correlationErrorL1_zero_le_epsilonPower_of_allH0SelectedForest_fixedScales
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
          ∀ {s : ℕ}, 1 ≤ s →
            (s : ℝ) ≤ |Real.log parameters.epsilon| →
            (∀ H0 : PaperLabelSubset s, H0.1.Nonempty →
              Proposition518Equation579H0TensorAmbientSeriesCumulantRepresentationAt
                data H0) →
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
    exists_pos_correlationErrorL1_zero_le_epsilonPower_add_excludedOverlap_fixedScales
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
    originalFlow hinitial hflow h315 h318 hzero hEmpty h316 s hs1 hslog
    hrepresentation hrho
  have hselectedBound :=
    hselected parameters hdimension hL
      (hepsilon.trans (min_le_left _ _)) data classes integrals initial
      originalFlow hinitial hflow h315 h318 hzero hEmpty h316 hs1 hslog
      hrepresentation hrho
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

/-- Replace the nonempty fixed-sector representation family by one supplied
global concrete-signed representation. -/
theorem
    exists_pos_correlationErrorL1_zero_le_epsilonPower_of_allH0SelectedForest_of_concreteSigned_fixedScales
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
          Proposition518Equation579ConcreteSignedCumulantRepresentation data
              (fun _s H0 H1 _F z ↦
                equation579AmbientSeriesRealCoefficient data H0 H1 z) →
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
      (all_nonempty_H0TensorAmbientSeriesCumulantRepresentations_of_concreteSigned
        hrepresentation hsA)
      hrho

/-- A supplied paper solution and Maxwellian essential-supremum estimate
provide the finite initial spatial-density cap for the preceding global-
representation terminal. -/
theorem
    exists_pos_correlationErrorL1_zero_le_epsilonPower_of_allH0SelectedForest_of_concreteSigned_of_paperSolution_maxwellianEssSupBound_of_cast_le_log_fixedScales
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
                Proposition518Equation579ConcreteSignedCumulantRepresentation
                    data
                      (fun _s H0 H1 _F z ↦
                        equation579AmbientSeriesRealCoefficient
                          data H0 H1 z) →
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
    exists_pos_correlationErrorL1_zero_le_epsilonPower_of_allH0SelectedForest_of_concreteSigned_fixedScales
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
