module

public import Boltzmann.Main.Section14ExactTClassRateCore
public import Boltzmann.Main.Section14TErrorZeroClassRateHolds
public import Boltzmann.Estimates.Section14TErrorPositiveClassRate

/-!
# (14.28) for the `T^err` classes with a positive-`rho` source (node B6a)

Locked arXiv:2408.07818v3, Section 14.3 (printed pp. 175--177), the error case
of Point 5: "If `rho(M') > 0` ...". An error molecule `M ∈ T^err` is an exact
`T` source `M'` with one inserted O-atom: `|M| = |M'| + 1` and
`rho(M) = rho(M') + 1`. When `rho(M) ≥ 2` the source has `rho(M') ≥ 1`, and the
deletion comparison (`Section14TErrorPositiveClassRate`) bounds the error's
own-root mass by the source's at every root phase. The source's own (14.28)
bound, the per-representative core `Section14ExactTClassRateCore`, then pays
the error class with:

* the same integer good count `g ≥ 1`, and `rho(M) = rho(M') + 1 ≤ 10 Gamma g + 1`;
* the time power `|M| - 1 = |M'|` at the same fixed width `Delta = T / L`;
* the log power `|log eps|^{K(1+rho(M'))} ≤ |log eps|^{K(1+rho(M))}`, valid once
  `|log eps| ≥ 1`, which the threshold `min (epsilon1 L) e^{-1}` secures.

A source violating NoTwo has zero mass at every root phase, so the error mass
vanishes too and any admissible good count works (`g = rho(M)`, using
`Gamma ≥ 1`).

## What is proved

* `coveredClassRate_le_succ_rho`: the rate grows when `rho` grows by one, for
  `C, K ≥ 0`, `width ≥ 0` and `|log eps| ≥ 1`.
* `coveredErrorPositiveSourceClassRate_of_exactTCore` (node B6a): the core
  gives `CoveredErrorPositiveSourceClassRate`.
* `coveredErrorClassRate_of_cores`: with node B6b
  (`coveredErrorZeroSourceClassRate_of_rhoOneCore`) and the merge
  `coveredErrorClassRate_of_zero_positive`, the two analytic cores give the
  frozen head `CoveredErrorClassRate`.

## Nonclaims

Neither `Section14ExactTClassRateCore` (node B5) nor
`Section14RhoOneClassRateCore` (node B6b's core) is proved here; both are
hypotheses of the conditional theorems. No rate, count or piece bound is
assumed beyond them.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Classical MeasureTheory
open Boltzmann.Kinetic Boltzmann.Estimates Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Section14ActualCompletePointwiseCoveredNativeRecursion
open Boltzmann.Estimates.BlueprintActualCoveredNativeLayerRecursion
open Boltzmann.Estimates.Section14TErrorZeroClassRate
open Boltzmann.Estimates.Section14TErrorPositiveClassRate
open RetainedFixedTopDisintegration MixedFixedRootCompositionTopFixed
open scoped ENNReal NNReal

noncomputable section

/-- `coveredClassRate` grows when `rho` grows by one: the log power
`|log eps|^{K(1+rho)}` is monotone in `rho` once `K ≥ 0` and `|log eps| ≥ 1`,
and the other two factors are nonnegative for `C ≥ 0` and `width ≥ 0`. -/
theorem coveredClassRate_le_succ_rho (d : ℕ) {C K epsilon width : ℝ} (n rho good : ℕ)
    (nonnegativeC : 0 ≤ C) (nonnegativeK : 0 ≤ K) (logOne : 1 ≤ |Real.log epsilon|)
    (nonnegativeWidth : 0 ≤ width) (positiveEpsilon : 0 < epsilon) :
    coveredClassRate d C K epsilon width n rho good ≤
      coveredClassRate d C K epsilon width n (rho + 1) good := by
  unfold coveredClassRate
  have exponent : K * (1 + (rho : ℝ)) ≤ K * (1 + ((rho + 1 : ℕ) : ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ nonnegativeK
    push_cast
    linarith
  have logPower : |Real.log epsilon| ^ (K * (1 + (rho : ℝ))) ≤
      |Real.log epsilon| ^ (K * (1 + ((rho + 1 : ℕ) : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_le logOne exponent
  have rootWidth : 0 ≤ width ^ ((1 : ℝ) / 9) := Real.rpow_nonneg nonnegativeWidth _
  have base : 0 ≤ (C * width ^ ((1 : ℝ) / 9)) ^ n :=
    pow_nonneg (mul_nonneg nonnegativeC rootWidth) n
  have gain : 0 ≤ epsilon ^ (initialLinkUpsilon d * (good : ℝ)) :=
    Real.rpow_nonneg positiveEpsilon.le _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right logPower base) gain

/-- **Node B6a: the per-representative core gives (14.28) for the `T^err`
classes with a positive-`rho` source.** The constants `C`, `L1` and `K` are
the core's; the threshold is `min (epsilon1 L) e^{-1}`, so that
`|log eps| ≥ 1`. For an error class with `rho ≥ 2`, its chosen generation's
exact `T` source has `rho ≥ 1` and an atom. If the source satisfies NoTwo, the
core applies to it (member: the generation's `source_isExactT`) and the
deletion comparison transfers its bound to the error class with the same good
count. Otherwise the source mass, hence the error mass, is zero at every root
phase. -/
theorem coveredErrorPositiveSourceClassRate_of_exactTCore {d Gamma : ℕ} {hd : 2 ≤ d}
    {T beta A B0 : ℝ} (positiveGamma : 1 ≤ Gamma)
    (core : Section14ExactTClassRateCore d Gamma hd T beta A B0) :
    CoveredErrorPositiveSourceClassRate d Gamma hd T beta A B0 := by
  obtain ⟨C, positiveC, L1, positiveL1, K, nonnegativeK, epsilon1, positiveEpsilon1, rate⟩ := core
  refine ⟨C, positiveC, L1, positiveL1, K, nonnegativeK,
    fun L => min (epsilon1 L) (Real.exp (-1)),
    fun L => lt_min (positiveEpsilon1 L) (Real.exp_pos _), ?_⟩
  intro L p compatible layers sameGamma small horizon two f0 finite q regular solution standing
    ell positiveEll bounded before errorClass rhoTwo
  have smallCore : p.epsilon ≤ epsilon1 L := small.trans (min_le_left _ _)
  have smallLog : p.epsilon ≤ Real.exp (-1) := small.trans (min_le_right _ _)
  have logOne : 1 ≤ |Real.log p.epsilon| := by
    have logLe := Real.log_le_log p.epsilon_positive smallLog
    rw [Real.log_exp] at logLe
    exact (by linarith : (1 : ℝ) ≤ -Real.log p.epsilon).trans (neg_le_abs _)
  have widthNonneg : 0 ≤ T / (L.1 : ℝ) := by
    have product : 0 ≤ (L.1 : ℝ) * (p.tau.1 : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (NNReal.coe_nonneg _)
    exact div_nonneg (product.trans horizon) (Nat.cast_nonneg _)
  have measurableDensity : Measurable
      (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite (ell - 1)).1 :=
    (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite (ell - 1)).2.1
  have rhoEq : coveredMoleculeRho (Quotient.out errorClass).1 =
      coveredMoleculeRho (coveredErrorGeneration errorClass).source + 1 :=
    error_recollisionNumber_toNat_eq (coveredErrorGeneration errorClass)
  have sourceRho : 0 < coveredMoleculeRho (coveredErrorGeneration errorClass).source := by omega
  have sourceRecollision : 0 < (coveredErrorGeneration errorClass).source.data.incidence.recollisionNumber
      (coveredErrorGeneration errorClass).source.wellFormed.bondOrientation Finset.univ := by
    have cast := coveredMoleculeRho_cast (coveredErrorGeneration errorClass).source
    omega
  have hasAtom := source_hasAtom_of_recollisionNumber_pos (coveredErrorGeneration errorClass)
    sourceRecollision
  have atomEq : (Quotient.out errorClass).1.data.incidence.atomCount - 1 =
      (coveredErrorGeneration errorClass).source.data.incidence.atomCount := by
    rw [error_atomCount_eq (coveredErrorGeneration errorClass)]
    rfl
  rw [coveredErrorClassMass_eq_singleRootClassMass]
  by_cases noTwo : (coveredErrorGeneration errorClass).source.data.incidence.NoTwoOvSegments
  · obtain ⟨good, goodOne, rhoBound, bound⟩ := rate L p compatible layers sameGamma smallCore horizon
      two f0 finite q regular solution standing ell positiveEll bounded before
      (coveredErrorGeneration errorClass).source (coveredErrorGeneration errorClass).source_isExactT
      hasAtom noTwo sourceRho
    refine ⟨good, goodOne, by omega, ?_⟩
    calc Kinetic.bolNorm (Boltzmann.layerBeta p.L beta ell)
          (singleRootClassMass (Quotient.out errorClass).1
            (coveredErrorGeneration errorClass).section14_unique_root
            (coveredErrorGeneration errorClass).section14_connected
            (coveredErrorGeneration errorClass).section14_data.1 p.epsilon p.tau
            (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite (ell - 1)).1)
        ≤ Kinetic.bolNorm (Boltzmann.layerBeta p.L beta ell)
          (singleRootClassMass (coveredErrorGeneration errorClass).source
            (coveredErrorGeneration errorClass).source_isExactT.2.2.2.1
            (section14_exact_T_connected (coveredErrorGeneration errorClass).source_isExactT) hasAtom
            p.epsilon p.tau
            (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite (ell - 1)).1) :=
          singleRootClassMass_error_bolNorm_le_source (coveredErrorGeneration errorClass) hasAtom
            p.epsilon_positive p.tau _ measurableDensity _
      _ ≤ ENNReal.ofReal (coveredClassRate d C (K L) p.epsilon (T / (L.1 : ℝ))
            (coveredErrorGeneration errorClass).source.data.incidence.atomCount
            (coveredMoleculeRho (coveredErrorGeneration errorClass).source) good) := bound
      _ ≤ ENNReal.ofReal (coveredClassRate d C (K L) p.epsilon (T / (L.1 : ℝ))
            ((Quotient.out errorClass).1.data.incidence.atomCount - 1)
            (coveredMoleculeRho (Quotient.out errorClass).1) good) := by
          apply ENNReal.ofReal_le_ofReal
          rw [atomEq, rhoEq]
          exact coveredClassRate_le_succ_rho d _ _ good positiveC.le (nonnegativeK L) logOne
            widthNonneg p.epsilon_positive
  · have zero : singleRootClassMass (Quotient.out errorClass).1
        (coveredErrorGeneration errorClass).section14_unique_root
        (coveredErrorGeneration errorClass).section14_connected
        (coveredErrorGeneration errorClass).section14_data.1 p.epsilon p.tau
        (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite (ell - 1)).1 =
          fun _ => 0 :=
      funext (singleRootClassMass_error_eq_zero_of_source_not_noTwo (coveredErrorGeneration errorClass)
        hasAtom hd p.epsilon_positive p.tau _ measurableDensity noTwo)
    have zeroNorm : Kinetic.bolNorm (Boltzmann.layerBeta p.L beta ell)
        (fun _ : PhasePoint d => (0 : ℝ≥0∞)) = 0 := by
      simp [Kinetic.bolNorm, Kinetic.bolLocalSup, Kinetic.bolIntegrand]
    refine ⟨coveredMoleculeRho (Quotient.out errorClass).1, by omega, ?_, ?_⟩
    · have tenGamma : 1 ≤ 10 * Gamma := by omega
      calc coveredMoleculeRho (Quotient.out errorClass).1
          = 1 * coveredMoleculeRho (Quotient.out errorClass).1 := (one_mul _).symm
        _ ≤ 10 * Gamma * coveredMoleculeRho (Quotient.out errorClass).1 :=
          Nat.mul_le_mul_right _ tenGamma
        _ ≤ 10 * Gamma * coveredMoleculeRho (Quotient.out errorClass).1 + 1 := Nat.le_succ _
    · rw [zero, zeroNorm]
      exact zero_le

/-- **The two analytic cores give the frozen error head.** Node B6b
(`Section14RhoOneClassRateCore`, the `rho = 1` classes) and node B5's
per-representative core (`Section14ExactTClassRateCore`, through node B6a for
the `rho ≥ 2` classes) together give `CoveredErrorClassRate`. -/
theorem coveredErrorClassRate_of_cores {d Gamma : ℕ} {hd : 2 ≤ d} {T beta A B0 : ℝ}
    (positiveGamma : 1 ≤ Gamma) (rhoOneCore : Section14RhoOneClassRateCore d Gamma hd T beta A B0)
    (exactTCore : Section14ExactTClassRateCore d Gamma hd T beta A B0) :
    CoveredErrorClassRate d Gamma hd T beta A B0 :=
  coveredErrorClassRate_of_zero_positive (coveredErrorZeroSourceClassRate_of_rhoOneCore rhoOneCore)
    (coveredErrorPositiveSourceClassRate_of_exactTCore positiveGamma exactTCore)

end

end Boltzmann.Main
