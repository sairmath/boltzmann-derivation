module

public import Boltzmann.Main.Proposition61ClassRateHeads
public import Boltzmann.Main.Section14FixedTopNoTwoZeroClasses
public import Boltzmann.Estimates.Section14TErrorZeroClassRate

/-!
# (14.28) for the `T^err` classes with a `rho = 0` source (node B6b)

Locked arXiv:2408.07818v3, Section 14.3 (printed pp. 175--177): Point 4 (the
regularization at the fixed end `e_tr`), Point 5 (the cutting algorithm and
(14.30)), the error case "If `rho(M') > 0` ... if not, then `rho(M) = 1`",
Definition 9.4(3) (good `{3}` and `{33A}` molecules), Proposition 12.2(3)--(4).

## Where the gain comes from

An error molecule `M ∈ T^err` is a corrected `T` molecule `M'` with one extra
O-atom joining two of its edges. When `rho(M') = 0` the extra O-atom closes the
only cycle: `rho(M) = 1` (`ExactDefinition320TErrorGeneration.section14_data`).
After the Point 4 regularization, the root-first DOWN run of the whole molecule
has, by the identity `#{4} - (#{2} + #{33}) = sigma = -rho` and `#{4} = 0`,
exactly one `{33A}` piece, no `{2}` piece, and `n - 2` `{3}` pieces (the root
piece first). The two fixed ends of that `{33A}` lie on distinct maximal
ov-segments (Proposition 10.4(2)) and each has an earlier free reference (the
root piece, or the `{3}` piece that created it). The two-case near/far split of
the reference positions gives one good piece in each case: near, the later
reference's creator `{3}` is good by (9.46); far, the `{33A}` is good by (9.47).
Each good piece carries `eps^upsilon`; the normal `{3}` pieces carry the time
powers. The extra O-atom alone, deleted by the comparison majorant of
`Section14TErrorInputIntegral`, gives no gain.

## This module

* `coveredErrorClassMass_eq_singleRootClassMass`: the error class mass is the
  literal single-root class mass of its canonical representative (`rfl`).
* `CoveredErrorZeroSourceClassRate` (node B6b): the restriction of the frozen
  head `CoveredErrorClassRate` to the classes with `rho = 1` (equivalently, a
  `rho = 0` source), with good count one.
* `CoveredErrorPositiveSourceClassRate` (node B6a): the complementary
  restriction to `rho ≥ 2`, in the frozen head's form.
* `coveredErrorClassRate_of_zero_positive`: the two halves give the frozen head.
* `Section14RhoOneClassRateCore`: the analytic core, for ANY single-root,
  connected, link-free molecule of one layer `ell` within the `T` line cap, with
  NoTwo and `rho = 1`, under the contextual hypotheses of the frozen heads.
* `coveredErrorZeroSourceClassRate_of_rhoOneCore`: the core gives node B6b
  (NoTwo violations have zero mass, `Section14FixedTopNoTwoZeroClasses`).

## Nonclaims

`Section14RhoOneClassRateCore` is NOT proved here; it is the open producer
obligation of node B6b. No rate, count or piece bound is assumed by any
declaration.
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
open RetainedFixedTopDisintegration MixedFixedRootCompositionTopFixed
open scoped ENNReal NNReal

noncomputable section

/-! ## The error class mass is a single-root class mass -/

/-- The generation certificate chosen for the canonical representative of an
error class: the same choice as the one used by `coveredErrorClassMass`. -/
def coveredErrorGeneration {earlier : MoleculeData.Definition320TParameters}
    (errorClass : ExactDefinition320TError earlier) :
    ExactDefinition320TErrorGeneration earlier (Quotient.out errorClass).1 :=
  Classical.choice (Quotient.out errorClass).2

/-- The error class mass is the single-root class mass of the canonical
representative with the certificates of its chosen generation. -/
theorem coveredErrorClassMass_eq_singleRootClassMass
    {earlier : MoleculeData.Definition320TParameters}
    (errorClass : ExactDefinition320TError earlier) {d : ℕ}
    (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) :
    coveredErrorClassMass errorClass epsilon tau g =
      singleRootClassMass (Quotient.out errorClass).1
        (coveredErrorGeneration errorClass).section14_unique_root
        (coveredErrorGeneration errorClass).section14_connected
        (coveredErrorGeneration errorClass).section14_data.1 epsilon tau g :=
  rfl

/-- Every corrected `T^err` class has `rho ≥ 1`: its chosen generation adds one
cycle to a source with nonnegative `rho`. -/
theorem one_le_coveredMoleculeRho_of_error {earlier : MoleculeData.Definition320TParameters}
    (errorClass : ExactDefinition320TError earlier) :
    1 ≤ coveredMoleculeRho (Quotient.out errorClass).1 := by
  let generation := coveredErrorGeneration errorClass
  have read := generation.section14_data.2.2.2
  have nonnegative := generation.source.data.incidence.recollisionNumber_nonneg
    generation.source.wellFormed.bondOrientation Finset.univ
  have cast := coveredMoleculeRho_cast (Quotient.out errorClass).1
  omega

/-! ## The rate is monotone in its constants -/

/-- `coveredClassRate` grows with `C ≥ 0` and with `K` once `|log eps| ≥ 1`. -/
theorem coveredClassRate_mono (d : ℕ) {C C' K K' epsilon tau : ℝ} (n rho good : ℕ)
    (nonnegativeC : 0 ≤ C) (orderC : C ≤ C') (orderK : K ≤ K')
    (logOne : 1 ≤ |Real.log epsilon|) (nonnegativeTau : 0 ≤ tau) (positiveEpsilon : 0 < epsilon) :
    coveredClassRate d C K epsilon tau n rho good ≤ coveredClassRate d C' K' epsilon tau n rho good := by
  unfold coveredClassRate
  have rhoNonneg : (0 : ℝ) ≤ 1 + (rho : ℝ) := by positivity
  have logPower : |Real.log epsilon| ^ (K * (1 + (rho : ℝ))) ≤
      |Real.log epsilon| ^ (K' * (1 + (rho : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_le logOne (mul_le_mul_of_nonneg_right orderK rhoNonneg)
  have rootTau : 0 ≤ tau ^ ((1 : ℝ) / 9) := Real.rpow_nonneg nonnegativeTau _
  have base : (C * tau ^ ((1 : ℝ) / 9)) ^ n ≤ (C' * tau ^ ((1 : ℝ) / 9)) ^ n :=
    pow_le_pow_left₀ (mul_nonneg nonnegativeC rootTau) (mul_le_mul_of_nonneg_right orderC rootTau) n
  have gain : 0 ≤ epsilon ^ (initialLinkUpsilon d * (good : ℝ)) :=
    Real.rpow_nonneg positiveEpsilon.le _
  have firstNonneg : 0 ≤ |Real.log epsilon| ^ (K * (1 + (rho : ℝ))) :=
    Real.rpow_nonneg (abs_nonneg _) _
  have secondNonneg : 0 ≤ (C * tau ^ ((1 : ℝ) / 9)) ^ n :=
    pow_nonneg (mul_nonneg nonnegativeC rootTau) n
  exact mul_le_mul_of_nonneg_right (mul_le_mul logPower base secondNonneg
    (firstNonneg.trans logPower)) gain

/-! ## The two halves of the frozen error head -/

/-- **Node B6b: (14.28) for the `T^err` classes with a `rho = 0` source.**
The restriction of `CoveredErrorClassRate` to the error classes with
`rho = 1` (one certified O-creation raises `rho` by exactly one, so these are
exactly the classes whose sources have `rho = 0`), with good count one: the
Bol^{beta_ell} norm of the own-root mass is at most
`|log eps|^{2K} (C Delta^{1/9})^{n-1} eps^upsilon` at the fixed layer width
`Delta = T / L` of the frozen heads. -/
def CoveredErrorZeroSourceClassRate (d Gamma : ℕ) (hd : 2 ≤ d) (T beta A B0 : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ L1 : ℕ, 1 ≤ L1 ∧ ∃ K : {L : ℕ // L1 ≤ L} → ℝ, (∀ L, 0 ≤ K L) ∧
  ∃ epsilon1 : {L : ℕ // L1 ≤ L} → ℝ, (∀ L, 0 < epsilon1 L) ∧
    ∀ (L : {L : ℕ // L1 ≤ L}) (p : Proposition325Parameters),
      p.DimensionCompatible d → p.L = L.1 → p.Gamma = Gamma → p.epsilon ≤ epsilon1 L →
      (L.1 : ℝ) * (p.tau.1 : ℝ) ≤ T →
      ∀ (two : ∀ ell, 1 ≤ ell → ell ≤ p.L → 2 ≤ p.Lambda ell)
        (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
        (q : TimeDependentDensity d),
        TheoremOneClassicalInitialRegularity beta B0 f0 →
        FiniteIntervalClassicalBoltzmannSolution T f0 q →
        (∀ t ∈ paperSolutionTimeInterval T, BolNormBounded beta (q t)
          (theoremOneSpatialEssentialDensityCoefficient beta T A B0 d).toReal) →
        ∀ (ell : ℕ) (positive : 1 ≤ ell) (bounded : ell ≤ p.L),
          ActualCoveredProposition61Before p hd two f0 finite beta q ell →
          ∀ errorClass : ExactDefinition320TError
              (p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩),
            coveredMoleculeRho (Quotient.out errorClass).1 = 1 →
              Kinetic.bolNorm (Boltzmann.layerBeta p.L beta ell)
                (coveredErrorClassMass errorClass p.epsilon p.tau
                  (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite (ell - 1)).1) ≤
                ENNReal.ofReal (coveredClassRate d C (K L) p.epsilon (T / (L.1 : ℝ))
                  ((Quotient.out errorClass).1.data.incidence.atomCount - 1) 1 1)

/-- **Node B6a: the `T^err` classes with a positive-`rho` source** (`rho ≥ 2`),
in the exact form of the frozen head `CoveredErrorClassRate`. -/
def CoveredErrorPositiveSourceClassRate (d Gamma : ℕ) (hd : 2 ≤ d) (T beta A B0 : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ L1 : ℕ, 1 ≤ L1 ∧ ∃ K : {L : ℕ // L1 ≤ L} → ℝ, (∀ L, 0 ≤ K L) ∧
  ∃ epsilon1 : {L : ℕ // L1 ≤ L} → ℝ, (∀ L, 0 < epsilon1 L) ∧
    ∀ (L : {L : ℕ // L1 ≤ L}) (p : Proposition325Parameters),
      p.DimensionCompatible d → p.L = L.1 → p.Gamma = Gamma → p.epsilon ≤ epsilon1 L →
      (L.1 : ℝ) * (p.tau.1 : ℝ) ≤ T →
      ∀ (two : ∀ ell, 1 ≤ ell → ell ≤ p.L → 2 ≤ p.Lambda ell)
        (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
        (q : TimeDependentDensity d),
        TheoremOneClassicalInitialRegularity beta B0 f0 →
        FiniteIntervalClassicalBoltzmannSolution T f0 q →
        (∀ t ∈ paperSolutionTimeInterval T, BolNormBounded beta (q t)
          (theoremOneSpatialEssentialDensityCoefficient beta T A B0 d).toReal) →
        ∀ (ell : ℕ) (positive : 1 ≤ ell) (bounded : ell ≤ p.L),
          ActualCoveredProposition61Before p hd two f0 finite beta q ell →
          ∀ errorClass : ExactDefinition320TError
              (p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩),
            2 ≤ coveredMoleculeRho (Quotient.out errorClass).1 →
            ∃ good : ℕ, 1 ≤ good ∧
              coveredMoleculeRho (Quotient.out errorClass).1 ≤ 10 * Gamma * good + 1 ∧
              Kinetic.bolNorm (Boltzmann.layerBeta p.L beta ell)
                (coveredErrorClassMass errorClass p.epsilon p.tau
                  (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite (ell - 1)).1) ≤
                ENNReal.ofReal (coveredClassRate d C (K L) p.epsilon (T / (L.1 : ℝ))
                  ((Quotient.out errorClass).1.data.incidence.atomCount - 1)
                  (coveredMoleculeRho (Quotient.out errorClass).1) good)

/-- **The two halves give the frozen head.** Constants are merged by maxima
(`C`, `L1`, `K`) and minima (thresholds, also below `e^{-1}` so that
`|log eps| ≥ 1`). -/
theorem coveredErrorClassRate_of_zero_positive {d Gamma : ℕ} {hd : 2 ≤ d} {T beta A B0 : ℝ}
    (zero : CoveredErrorZeroSourceClassRate d Gamma hd T beta A B0)
    (positive : CoveredErrorPositiveSourceClassRate d Gamma hd T beta A B0) :
    CoveredErrorClassRate d Gamma hd T beta A B0 := by
  obtain ⟨C0, positiveC0, L0, positiveL0, K0, nonnegativeK0, e0, positiveE0, rate0⟩ := zero
  obtain ⟨C1, positiveC1, L1, positiveL1, K1, nonnegativeK1, e1, positiveE1, rate1⟩ := positive
  let lift0 : {L : ℕ // max L0 L1 ≤ L} → {L : ℕ // L0 ≤ L} :=
    fun L => ⟨L.1, (le_max_left L0 L1).trans L.2⟩
  let lift1 : {L : ℕ // max L0 L1 ≤ L} → {L : ℕ // L1 ≤ L} :=
    fun L => ⟨L.1, (le_max_right L0 L1).trans L.2⟩
  refine ⟨max C0 C1, lt_max_of_lt_left positiveC0, max L0 L1, le_max_of_le_left positiveL0,
    fun L => max (K0 (lift0 L)) (K1 (lift1 L)), fun L => le_max_of_le_left (nonnegativeK0 _),
    fun L => min (min (e0 (lift0 L)) (e1 (lift1 L))) (Real.exp (-1)),
    fun L => lt_min (lt_min (positiveE0 _) (positiveE1 _)) (Real.exp_pos _), ?_⟩
  intro L p compatible layers sameGamma small horizon two f0 finite q regular solution standing
    ell positiveEll bounded before errorClass
  have small0 : p.epsilon ≤ e0 (lift0 L) := small.trans ((min_le_left _ _).trans (min_le_left _ _))
  have small1 : p.epsilon ≤ e1 (lift1 L) := small.trans ((min_le_left _ _).trans (min_le_right _ _))
  have smallLog : p.epsilon ≤ Real.exp (-1) := small.trans (min_le_right _ _)
  have logOne : 1 ≤ |Real.log p.epsilon| := by
    have logLe := Real.log_le_log p.epsilon_positive smallLog
    rw [Real.log_exp] at logLe
    exact (by linarith : (1 : ℝ) ≤ -Real.log p.epsilon).trans (neg_le_abs _)
  have widthNonneg : 0 ≤ T / (L.1 : ℝ) := by
    have product : 0 ≤ (L.1 : ℝ) * (p.tau.1 : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (NNReal.coe_nonneg _)
    exact div_nonneg (product.trans horizon) (Nat.cast_nonneg _)
  have rhoOne := one_le_coveredMoleculeRho_of_error errorClass
  rcases Nat.lt_or_ge (coveredMoleculeRho (Quotient.out errorClass).1) 2 with lower | upper
  · have exact : coveredMoleculeRho (Quotient.out errorClass).1 = 1 := by omega
    have bound := rate0 (lift0 L) p compatible layers sameGamma small0 horizon two f0 finite q
      regular solution standing ell positiveEll bounded before errorClass exact
    refine ⟨1, le_rfl, by rw [exact]; omega, bound.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    rw [exact]
    exact coveredClassRate_mono d _ 1 1 positiveC0.le (le_max_left C0 C1) (le_max_left _ _)
      logOne widthNonneg p.epsilon_positive
  · obtain ⟨good, goodOne, rhoBound, bound⟩ := rate1 (lift1 L) p compatible layers sameGamma small1
      horizon two f0 finite q regular solution standing ell positiveEll bounded before errorClass upper
    exact ⟨good, goodOne, rhoBound, bound.trans (ENNReal.ofReal_le_ofReal
      (coveredClassRate_mono d _ _ good positiveC1.le (le_max_right C0 C1) (le_max_right _ _)
        logOne widthNonneg p.epsilon_positive))⟩

/-! ## The analytic core -/

/-- **The `rho = 1` single-root (14.28) core.** Under the contextual
hypotheses of the frozen heads, every corrected `T^err` representative of the
layer `ell` (with its single-root certificates), single-layer, link-free,
within the line cap of the `T` parameters, with NoTwo and `rho = 1`, has
own-root mass of Bol^{beta_ell} norm at most
`|log eps|^{2K} (C Delta^{1/9})^{n-1} eps^upsilon`, `Delta = T / L`.

This is the one-gain instance of the Section 14.3 Point 5 chain along the
root-first DOWN run of the Point 4 regularized molecule (one `{33A}`, no `{2}`,
`n - 2` `{3}` pieces; the near/far good piece). The representative is a
`T^err` one: its Proposition 9.8 clock prefactor is transported from its exact
`T` source, since Definition 3.20 clause C fails for every `T^err` molecule.
It is an open producer obligation, stated, not assumed. -/
def Section14RhoOneClassRateCore (d Gamma : ℕ) (hd : 2 ≤ d) (T beta A B0 : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ L1 : ℕ, 1 ≤ L1 ∧ ∃ K : {L : ℕ // L1 ≤ L} → ℝ, (∀ L, 0 ≤ K L) ∧
  ∃ epsilon1 : {L : ℕ // L1 ≤ L} → ℝ, (∀ L, 0 < epsilon1 L) ∧
    ∀ (L : {L : ℕ // L1 ≤ L}) (p : Proposition325Parameters),
      p.DimensionCompatible d → p.L = L.1 → p.Gamma = Gamma → p.epsilon ≤ epsilon1 L →
      (L.1 : ℝ) * (p.tau.1 : ℝ) ≤ T →
      ∀ (two : ∀ ell, 1 ≤ ell → ell ≤ p.L → 2 ≤ p.Lambda ell)
        (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
        (q : TimeDependentDensity d),
        TheoremOneClassicalInitialRegularity beta B0 f0 →
        FiniteIntervalClassicalBoltzmannSolution T f0 q →
        (∀ t ∈ paperSolutionTimeInterval T, BolNormBounded beta (q t)
          (theoremOneSpatialEssentialDensityCoefficient beta T A B0 d).toReal) →
        ∀ (ell : ℕ) (positive : 1 ≤ ell) (bounded : ell ≤ p.L),
          ActualCoveredProposition61Before p hd two f0 finite beta q ell →
          ∀ (M : LabeledMolecule) (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
            (connected : ∀ line : M.data.incidence.Line,
              HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
                HardSphere.definition57ExactComponentOfLine M line)
            (hasAtom : Nonempty M.data.incidence.Atom)
            (_member : MoleculeData.ExactIsTErrorRepresentative
              (p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩) M),
            M.data.incidence.linkCount = 0 →
            M.data.layers.bounds =
              (p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩).exactTBounds →
            M.data.incidence.lineCount ≤
              (p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩).exactTLineBound →
            M.data.incidence.NoTwoOvSegments →
            M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 1 →
              Kinetic.bolNorm (Boltzmann.layerBeta p.L beta ell)
                (singleRootClassMass M uniqueRoot connected hasAtom p.epsilon p.tau
                  (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite (ell - 1)).1) ≤
                ENNReal.ofReal (coveredClassRate d C (K L) p.epsilon (T / (L.1 : ℝ))
                  (M.data.incidence.atomCount - 1) 1 1)

/-- **The core gives node B6b.** For a `rho = 1` error class: a NoTwo violation
has zero mass at every root phase; otherwise the canonical representative, with
the certificates of its chosen generation, its single layer `ell` and its line
cap, is an input of the core. -/
theorem coveredErrorZeroSourceClassRate_of_rhoOneCore {d Gamma : ℕ} {hd : 2 ≤ d} {T beta A B0 : ℝ}
    (core : Section14RhoOneClassRateCore d Gamma hd T beta A B0) :
    CoveredErrorZeroSourceClassRate d Gamma hd T beta A B0 := by
  obtain ⟨C, positiveC, L1, positiveL1, K, nonnegativeK, epsilon1, positiveEpsilon1, rate⟩ := core
  refine ⟨C, positiveC, L1, positiveL1, K, nonnegativeK, epsilon1, positiveEpsilon1, ?_⟩
  intro L p compatible layers sameGamma small horizon two f0 finite q regular solution standing
    ell positiveEll bounded before errorClass rhoOne
  by_cases noTwo : (Quotient.out errorClass).1.data.incidence.NoTwoOvSegments
  · let M := (Quotient.out errorClass).1
    let generation := coveredErrorGeneration errorClass
    have member := (Quotient.out errorClass).2
    have recollision : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 1 := by
      have cast := coveredMoleculeRho_cast M
      rw [show coveredMoleculeRho M = 1 from rhoOne] at cast
      exact_mod_cast cast.symm
    rw [coveredErrorClassMass_eq_singleRootClassMass]
    exact rate L p compatible layers sameGamma small horizon two f0 finite q regular solution standing
      ell positiveEll bounded before M generation.section14_unique_root generation.section14_connected
      generation.section14_data.1 member generation.section14_data.2.1
      (MoleculeData.ExactIsTErrorRepresentative.layers_bounds_eq member)
      (MoleculeData.ExactIsTErrorRepresentative.lineCount_le member) noTwo recollision
  · rw [coveredErrorClassMass_bolNorm_eq_zero_of_not_noTwo hd errorClass p.epsilon_positive p.tau _ noTwo]
    exact zero_le

end

end Boltzmann.Main
