module

public import Boltzmann.Main.Section14ExactTClassRateCore
public import Boltzmann.Main.Section14CoveredLayerInputSplit
public import Boltzmann.Estimates.Section14ChoiceTwoGainPackageInstance
public import Boltzmann.HardSphere.Section14TErrorCounting

/-!
# The exact-`T` per-representative core from the generic gain core (node B5)

Locked arXiv:2408.07818v3, Section 14.3 (printed pp. 175--177): Points 1--5, the
per-sub-case bound (14.28) and the cutting property (14.30)
`#good ≥ rho / (10 Gamma)` from Choice 2 on the cyclic clusters.

`section14ExactTClassRateCore_of_gainCore` proves the per-representative core
`Section14ExactTClassRateCore` from the generic package-level (14.28) core
`Section14GainCoreStatement` at the standing coefficient. For an exact `T`
representative `M` with NoTwo and `rho > 0`:

* input: the covered factor of layer `ell - 1` is `f + g_rem` with the two
  (14.29) bounds (`coveredLayerInput_split`);
* presentations: the canonical bottom-port-pair family of `M`;
* prefactor: the Proposition 9.8 prefactor at width `Delta = T / L`
  (`section14_exactT_subleading_velocity_clock`, with `beta ≤ 10^5 L` and
  `L Delta = T`);
* gain package: Choice 2 on the cyclic clusters (`choiceTwo_gainPackage_exists`):
  `1 ≤ card I`, `rho ≤ Gamma card I`, `card I ≤ rho`, and at most `2 rho + 2`
  atoms in non-`{3}` pieces;
* good count `card I`, hence `rho ≤ 10 Gamma good`;
* budget `2 rho + 2`: Definition 7.1's `rho` of a single-root molecule is
  `1 + rho`, and `card I ≤ rho`;
* rate: `|log eps|^{K(1 + 2 rho + 2)} ≤ |log eps|^{3K(1 + rho)}` once
  `|log eps| ≥ 1`; the time power is the atom count itself.

The core `Section14GainCoreStatement` is node B5's open obligation; it is a
hypothesis here, not an axiom.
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
open Boltzmann.Estimates.Section14ChoiceTwoClassBolRate
open RetainedFixedTopDisintegration MixedFixedRootCompositionTopFixed
open scoped ENNReal NNReal

noncomputable section

/-- **Node B5's per-representative core from the generic gain core.** The
generic package-level (14.28) core at the standing coefficient gives the
exact-`T` per-representative core, for every positive `beta`. -/
theorem section14ExactTClassRateCore_of_gainCore {d Gamma : ℕ} {hd : 2 ≤ d} {T beta A B0 : ℝ}
    (betaPositive : 0 < beta)
    (core : Section14GainCoreStatement d Gamma T beta
      (theoremOneSpatialEssentialDensityCoefficient beta T A B0 d).toReal) :
    Section14ExactTClassRateCore d Gamma hd T beta A B0 := by
  obtain ⟨C, positiveC, L1, positiveL1, K, nonnegativeK, epsilon1, positiveEpsilon1, rate⟩ := core
  let L2 : ℕ := max L1 (⌈beta / 100000⌉₊ + 1)
  let lift : {L : ℕ // L2 ≤ L} → {L : ℕ // L1 ≤ L} := fun L => ⟨L.1, (le_max_left _ _).trans L.2⟩
  refine ⟨C, positiveC, L2, le_max_of_le_left positiveL1, fun L => 3 * K (lift L),
    fun L => by have := nonnegativeK (lift L); positivity,
    fun L => min (epsilon1 (lift L)) (Real.exp (-1)),
    fun L => lt_min (positiveEpsilon1 _) (Real.exp_pos _), ?_⟩
  intro L p compatible layers sameGamma small horizon two f0 finite q regular solution standing
    ell positiveEll bounded before M member hasAtom noTwo positiveRho
  have small1 : p.epsilon ≤ epsilon1 (lift L) := small.trans (min_le_left _ _)
  have smallLog : p.epsilon ≤ Real.exp (-1) := small.trans (min_le_right _ _)
  have logOne : 1 ≤ |Real.log p.epsilon| := by
    have logLe := Real.log_le_log p.epsilon_positive smallLog
    rw [Real.log_exp] at logLe
    exact (by linarith : (1 : ℝ) ≤ -Real.log p.epsilon).trans (neg_le_abs _)
  -- the input split
  have horizon' : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T := by rw [layers]; exact horizon
  obtain ⟨f, remainder, measurableF, measurableR, split, fBound, rBound⟩ :=
    coveredLayerInput_split p hd two f0 finite horizon' solution standing ell positiveEll before
  rw [split]
  -- the numbers of the layer
  have boundBeta : ⌈beta / 100000⌉₊ + 1 ≤ L.1 := le_trans (le_max_right L1 _) L.2
  have Lpositive : 0 < L.1 := lt_of_lt_of_le (Nat.succ_pos _) boundBeta
  have Lcast : (0 : ℝ) < L.1 := by exact_mod_cast Lpositive
  have tauPositive : (0 : ℝ) < p.tau.1 := p.tau.2
  have Tpositive : 0 < T := lt_of_lt_of_le (mul_pos Lcast tauPositive) horizon
  have pL : (p.L : ℝ) = L.1 := by exact_mod_cast layers
  have betaUpper : beta ≤ 100000 * (p.L : ℝ) := by
    rw [pL]
    have ceil := Nat.le_ceil (beta / 100000)
    have cast : ((⌈beta / 100000⌉₊ + 1 : ℕ) : ℝ) ≤ (L.1 : ℝ) := by exact_mod_cast boundBeta
    push_cast at cast
    linarith
  -- the fixed width
  let width : PositiveLayerWidth := ⟨⟨T / (L.1 : ℝ), div_nonneg Tpositive.le Lcast.le⟩,
    by change (0 : ℝ) < T / (L.1 : ℝ); exact div_pos Tpositive Lcast⟩
  have widthValue : (width.1 : ℝ) = T / (L.1 : ℝ) := rfl
  have timeBudget : ((p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positiveEll, bounded⟩⟩).L : ℝ) *
      (width.1 : ℝ) ≤ T := by
    change (p.L : ℝ) * (T / (L.1 : ℝ)) ≤ T
    rw [pL, mul_div_cancel₀ _ Lcast.ne']
  -- presentations and the exact-T prefactor
  let presentations : M.data.incidence.Definition73AtomBranchPresentationFamily := fun atom =>
    RawIncidence.Definition73AtomBranchPresentation.ofBottomPortPair M.wellFormed.linePathWellFormed
      (M.data.incidence.bottomPortPair M.wellFormed.atomsHaveTwoBottomPorts atom)
  have prefactor : Section14ClockPrefactor M presentations p.L Gamma beta T width := by
    intro speed speedNonneg
    obtain ⟨B, oneB, velocity, clock⟩ := section14_exactT_subleading_velocity_clock
      (p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positiveEll, bounded⟩⟩) M member presentations width
      betaPositive betaUpper timeBudget speed speedNonneg
    refine ⟨B, oneB, velocity, ?_⟩
    rw [← sameGamma]
    exact clock
  -- the Choice 2 gain package
  have rhoCast := coveredMoleculeRho_cast M
  have rhoPositive : 0 < M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ := by
    rw [← rhoCast]; exact_mod_cast positiveRho
  obtain ⟨I, instI, pkg, cardOne, rhoCap, cardRho, nonThree⟩ :=
    choiceTwo_gainPackage_exists M member hasAtom noTwo rhoPositive (d := d) p.epsilon_positive presentations
  -- the budget `2 rho + 2`
  let budget : ℕ := 2 * coveredMoleculeRho M + 2
  have rho71 : M.definition71Rho ≤ budget := by
    have shape := Section14TErrorCounting.exactT_singleRootShape member
    rw [shape.definition71Rho_eq_one_add_recollisionNumber]
    change 1 + coveredMoleculeRho M ≤ 2 * coveredMoleculeRho M + 2
    omega
  have cardRhoNat : Fintype.card I ≤ coveredMoleculeRho M := by
    have : (Fintype.card I : ℤ) ≤ (coveredMoleculeRho M : ℤ) := by rw [rhoCast]; exact cardRho
    exact_mod_cast this
  have cardBudget : Fintype.card I ≤ budget := by
    change Fintype.card I ≤ 2 * coveredMoleculeRho M + 2
    omega
  have nonThreeBudget : nonThreeAtoms pkg ≤ budget := by
    have : (nonThreeAtoms pkg : ℤ) ≤ 2 * (coveredMoleculeRho M : ℤ) + 2 := by rw [rhoCast]; exact nonThree
    change nonThreeAtoms pkg ≤ 2 * coveredMoleculeRho M + 2
    exact_mod_cast this
  have atoms : M.data.incidence.atomCount ≤
      (p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positiveEll, bounded⟩⟩).exactTAtomBound + 1 :=
    Nat.le_succ_of_le member.atomCount_le_exactTAtomBound
  have bound := rate (lift L) p compatible layers sameGamma small1 horizon ell positiveEll bounded f remainder
    measurableF measurableR fBound rBound M member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    member.2.2.1 member.layers_bounds_eq atoms noTwo presentations width widthValue prefactor I pkg budget
    rho71 cardBudget nonThreeBudget
  refine ⟨Fintype.card I, cardOne, ?_, bound.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · -- `rho ≤ 10 Gamma good`
    have capGamma : ((p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positiveEll, bounded⟩⟩).recollisionCap : ℤ) =
        (Gamma : ℤ) := by
      change ((p.Gamma : ℕ) : ℤ) = (Gamma : ℤ)
      rw [sameGamma]
    have capped : (coveredMoleculeRho M : ℤ) ≤ (Gamma : ℤ) * (Fintype.card I : ℤ) := by
      rw [rhoCast, ← capGamma]; exact rhoCap
    have natCapped : coveredMoleculeRho M ≤ Gamma * Fintype.card I := by exact_mod_cast capped
    calc coveredMoleculeRho M ≤ Gamma * Fintype.card I := natCapped
      _ ≤ 10 * (Gamma * Fintype.card I) := Nat.le_mul_of_pos_left _ (by norm_num)
      _ = 10 * Gamma * Fintype.card I := by ring
  · -- the rate conversion
    unfold coveredClassRate
    have exponent : K (lift L) * (1 + (budget : ℝ)) ≤ 3 * K (lift L) * (1 + (coveredMoleculeRho M : ℝ)) := by
      have nonneg := nonnegativeK (lift L)
      change K (lift L) * (1 + ((2 * coveredMoleculeRho M + 2 : ℕ) : ℝ)) ≤ _
      push_cast
      nlinarith [(Nat.cast_nonneg (coveredMoleculeRho M) : (0 : ℝ) ≤ coveredMoleculeRho M)]
    have logs : |Real.log p.epsilon| ^ (K (lift L) * (1 + (budget : ℝ))) ≤
        |Real.log p.epsilon| ^ (3 * K (lift L) * (1 + (coveredMoleculeRho M : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le logOne exponent
    have powNonneg : 0 ≤ (C * (T / (L.1 : ℝ)) ^ ((1 : ℝ) / 9)) ^ M.data.incidence.atomCount :=
      pow_nonneg (mul_nonneg positiveC.le (Real.rpow_nonneg (div_nonneg Tpositive.le Lcast.le) _)) _
    have gainNonneg : 0 ≤ p.epsilon ^ (initialLinkUpsilon d * (Fintype.card I : ℝ)) :=
      Real.rpow_nonneg p.epsilon_positive.le _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right logs powNonneg) gainNonneg

end

end Boltzmann.Main
