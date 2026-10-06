module

public import Boltzmann.Main.Proposition518Equation579H0FAZeroCumulantMaxwellianLogRangeThreshold

/-!
# Maxwellian excluded-overlap log rate for the canonical-H0 cumulant endpoint

## Source map

The excluded-overlap term in Step 5 on printed page 62 is the product-density
mass outside the hard-sphere nonoverlap domain.  The first theorem bounds that
mass from a finite almost-everywhere spatial-density constant and absorbs the
resulting squared logarithmic particle cap into any epsilon power whose
exponent `targetRate` is strictly below the dimension.  The second theorem
obtains the same density constant at time zero from a later paper solution and
its equation-(1.16) Maxwellian essential-supremum bound.

The final theorem intersects this independent threshold with the canonical-
`H0` actual-cumulant threshold toward equations (5.79)--(5.82).  It replaces
only the excluded-overlap summand in the generated zero-time correlation-error
bound by the requested epsilon power.  The integral of the finite nonempty-
target tensor-molecule majorant is retained literally.

## Scope boundary

The scalar theorem requires only `targetRate < d`.  Its right side is a
decaying small-epsilon rate only when the caller also chooses
`0 < targetRate`, as for the paper's positive `d / 2` exponent.  The generic
molecule-majorant integral may equal infinity, so the terminal theorem is not
the complete zero-time epsilon rate.  No lattice cover, solution, Maxwellian
bound, cumulant representation, or bottom-forest source family is constructed.
This module proves neither complete equation (5.82), Proposition 5.18, the
full paper rate, nor Theorem 1.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Combinatorics Boltzmann.Estimates Boltzmann.Kinetic
  Boltzmann.Molecule Boltzmann.Statistical MeasureTheory
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option warningAsError true

/-- Any fixed finite almost-everywhere spatial-density bound gives every
excluded-overlap epsilon rate strictly below the dimensional power, uniformly
throughout the logarithmic particle range. -/
theorem exists_pos_lintegral_productDensity_compl_nonoverlapSet_le_rpow_of_aeSpatialDensityBound_of_cast_le_log
    (d : ℕ) (rho : ℝ≥0∞) (targetRate : ℝ)
    (hd : 0 < d) (hrho_top : rho ≠ ⊤)
    (hrate : targetRate < (d : ℝ)) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (epsilon : ℝ), 0 < epsilon → epsilon ≤ epsilon0 →
        ∀ (s : ℕ), (s : ℝ) ≤ |Real.log epsilon| →
          ∀ (f0 : OneParticleProbabilityDensity d),
            AESpatialDensityBound (fun w ↦ f0 w) rho →
              (∫⁻ z in (Boltzmann.nonoverlapSet d s epsilon)ᶜ,
                  productDensity (fun w ↦ f0 w) z ∂volume) ≤
                ENNReal.ofReal (epsilon ^ targetRate) := by
  let constant : ℝ≥0∞ := rho * euclideanBallVolumeConstant d
  have hconstant : constant ≠ ⊤ :=
    ENNReal.mul_ne_top hrho_top ENNReal.ofReal_ne_top
  obtain ⟨epsilon0, hepsilon0, hscalar⟩ :=
    exists_pos_ennreal_const_mul_absLog_rpow_mul_rpow_le_rpow
      constant hconstant 2 (d : ℝ) targetRate hrate
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro epsilon hepsilon hepsilon_bound s hslog f0 hrho
  have hoverlap :=
    lintegral_productDensity_compl_nonoverlapSet_le_of_spatialDensity
      f0.measurable_toFun hrho f0.lintegral_eq_one hd epsilon (s := s)
  have hslog_ennreal : (s : ℝ≥0∞) ≤ ENNReal.ofReal |Real.log epsilon| := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hslog
  have hlog :
      ENNReal.ofReal (|Real.log epsilon| ^ (2 : ℝ)) =
        ENNReal.ofReal |Real.log epsilon| ^ 2 := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
    exact ENNReal.rpow_natCast _ 2
  have hepsilonPower :
      ENNReal.ofReal (epsilon ^ (d : ℝ)) =
        ENNReal.ofReal epsilon ^ d := by
    rw [← ENNReal.ofReal_rpow_of_pos hepsilon]
    exact ENNReal.rpow_natCast _ d
  calc
    (∫⁻ z in (Boltzmann.nonoverlapSet d s epsilon)ᶜ,
        productDensity (fun w ↦ f0 w) z ∂volume) ≤
        (s : ℝ≥0∞) ^ 2 *
          (rho * ((ENNReal.ofReal epsilon) ^ d *
            euclideanBallVolumeConstant d)) := hoverlap
    _ ≤ ENNReal.ofReal |Real.log epsilon| ^ 2 *
          (rho * ((ENNReal.ofReal epsilon) ^ d *
            euclideanBallVolumeConstant d)) := by
      gcongr
    _ = constant *
          ENNReal.ofReal (|Real.log epsilon| ^ (2 : ℝ)) *
          ENNReal.ofReal (epsilon ^ (d : ℝ)) := by
      rw [hlog, hepsilonPower]
      ring
    _ ≤ ENNReal.ofReal (epsilon ^ targetRate) :=
      hscalar epsilon hepsilon hepsilon_bound

/-- A later paper solution and its Maxwellian essential-supremum bound supply
the same excluded-overlap rate for the normalized initial density.  The final
time, solution, epsilon, and particle number all remain after the threshold. -/
theorem exists_pos_lintegral_initialProduct_compl_nonoverlapSet_le_rpow_of_paperSolution_maxwellianEssSupBound_of_cast_le_log
    (d : ℕ) (beta A targetRate : ℝ)
    (hd : 0 < d) (hbeta : 0 < beta)
    (hrate : targetRate < (d : ℝ)) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (T : ℝ), 0 ≤ T →
        ∀ (f0 : OneParticleProbabilityDensity d)
          (f : TimeDependentDensity d),
          PaperBoltzmannSolution T (fun w ↦ f0 w) f →
          maxwellianEssSupBound beta A f T →
          ∀ (epsilon : ℝ), 0 < epsilon → epsilon ≤ epsilon0 →
            ∀ (s : ℕ), (s : ℝ) ≤ |Real.log epsilon| →
              (∫⁻ z in (Boltzmann.nonoverlapSet d s epsilon)ᶜ,
                  productDensity (fun w ↦ f0 w) z ∂volume) ≤
                ENNReal.ofReal (epsilon ^ targetRate) := by
  have htwoBeta : 0 < 2 * beta := mul_pos (by norm_num) hbeta
  have hrho_top :
      ENNReal.ofReal A * gaussianMass (2 * beta) d ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (gaussianMass_ne_top htwoBeta d)
  obtain ⟨epsilon0, hepsilon0, hall⟩ :=
    exists_pos_lintegral_productDensity_compl_nonoverlapSet_le_rpow_of_aeSpatialDensityBound_of_cast_le_log
      d (ENNReal.ofReal A * gaussianMass (2 * beta) d) targetRate hd
        hrho_top hrate
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro T hT f0 f solution hmax epsilon hepsilon hepsilon_le s hslog
  exact hall epsilon hepsilon hepsilon_le s hslog f0
    (aeSpatialDensityBound_initial_of_paperSolution_maxwellianEssSupBound
      hT f0 solution hmax)

/-- Intersect the actual-cumulant threshold with the independent page-62
excluded-overlap threshold.  Only the overlap summand is replaced by an
epsilon power; the generic nonempty-cumulant majorant integral is retained
literally and may still equal infinity. -/
theorem exists_pos_correlationErrorL1_zero_le_allH0FAZeroCumulantMoleculeMajorantIntegral_add_rpow_of_paperSolution_maxwellianEssSupBound_of_cast_le_log_fixedScales
    (d L : ℕ) (beta A targetRate : ℝ)
    (hd : 2 ≤ d) (hbeta : 0 < beta)
    (hrate : targetRate < (d : ℝ)) :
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
                ∀ {s : ℕ}, 1 ≤ s →
                  (s : ℝ) ≤ |Real.log parameters.epsilon| →
                  (∀ (H0 : PaperLabelSubset s), H0.1.Nonempty →
                    Proposition518Equation579H0TensorAmbientSeriesCumulantRepresentationAt
                      data H0) →
                  ∀ (sources :
                    Equation579NonemptyH0BottomForestSourceFamily d s),
                    correlationErrorL1 parameters.epsilon
                        (originalGrandCanonicalEvolution
                          originalFlow.regularity
                          originalFlow.dimension_at_least_two
                          parameters.epsilon_positive
                          initial.oneParticleDensity)
                        s 0 initial.oneParticleDensity ≤
                      (∫⁻ z : PaperConfiguration d s,
                        ENNReal.ofReal
                          (proposition518LayerZeroNonemptyCumulantMajorant data
                            (equation579AllH0FAZeroCumulantMoleculeMajorant
                              data sources) z) ∂volume) +
                        ENNReal.ofReal
                          (parameters.epsilon ^ targetRate) := by
  obtain ⟨epsilonCumulant, hepsilonCumulant, hcumulant⟩ :=
    exists_pos_correlationErrorL1_zero_le_allH0FAZeroCumulantMoleculeMajorantIntegral_add_excludedOverlap_of_paperSolution_maxwellianEssSupBound_of_cast_le_log_fixedScales
      d L beta A hd hbeta
  have hdpos : 0 < d := lt_of_lt_of_le (by norm_num) hd
  obtain ⟨epsilonOverlap, hepsilonOverlap, hoverlap⟩ :=
    exists_pos_lintegral_initialProduct_compl_nonoverlapSet_le_rpow_of_paperSolution_maxwellianEssSupBound_of_cast_le_log
      d beta A targetRate hdpos hbeta hrate
  let epsilon0 : ℝ := min epsilonCumulant epsilonOverlap
  have hepsilon0 : 0 < epsilon0 :=
    lt_min hepsilonCumulant hepsilonOverlap
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro T hT parameters hdimension hL hepsilon data classes integrals h316
    initial originalFlow hinitial hflow h315 h318 hzero hEmpty f solution hmax
    s hs1 hslog representations sources
  have hcumulantBound :=
    hcumulant T hT parameters hdimension hL
      (hepsilon.trans (min_le_left _ _)) data classes integrals h316 initial
      originalFlow hinitial hflow h315 h318 hzero hEmpty f solution hmax hs1
      hslog representations sources
  have hoverlapData :=
    hoverlap T hT data.initialOneParticleDensity f solution hmax
      parameters.epsilon parameters.epsilon_positive
      (hepsilon.trans (min_le_right _ _)) s hslog
  have hoverlapInitial :
      (∫⁻ z in (Boltzmann.nonoverlapSet d s parameters.epsilon)ᶜ,
          productDensity initial.oneParticleDensity z ∂volume) ≤
        ENNReal.ofReal (parameters.epsilon ^ targetRate) := by
    simpa only [hinitial.1] using hoverlapData
  exact hcumulantBound.trans (add_le_add le_rfl hoverlapInitial)

#print axioms exists_pos_lintegral_productDensity_compl_nonoverlapSet_le_rpow_of_aeSpatialDensityBound_of_cast_le_log
#print axioms exists_pos_lintegral_initialProduct_compl_nonoverlapSet_le_rpow_of_paperSolution_maxwellianEssSupBound_of_cast_le_log
#print axioms exists_pos_correlationErrorL1_zero_le_allH0FAZeroCumulantMoleculeMajorantIntegral_add_rpow_of_paperSolution_maxwellianEssSupBound_of_cast_le_log_fixedScales

end

end Boltzmann.Main
