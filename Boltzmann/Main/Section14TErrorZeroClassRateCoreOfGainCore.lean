module

public import Boltzmann.Main.Section14TErrorZeroClassRateHolds
public import Boltzmann.Main.Section14CoveredLayerInputSplit
public import Boltzmann.Estimates.Section14ChoiceTwoGainPackageInstance
public import Boltzmann.Estimates.Section14TErrorZeroClassRateClock
public import Boltzmann.Molecule.Section14TErrorZeroSingleRunPackage

/-!
# The `rho = 1` core from the generic gain core (node B6b)

Locked arXiv:2408.07818v3, Section 14.3 (printed pp. 175--177): the error case of
Point 5 ("if not, then `rho(M) = 1` ... We then apply DOWN to `M` ... This then
leads to at least one good molecule") and the per-sub-case bound (14.28).

`section14RhoOneClassRateCore_of_gainCore` proves the node B6b core
`Section14RhoOneClassRateCore` from the generic package-level (14.28) core
`Section14GainCoreStatement` (node B5) at the standing coefficient. For a
`T^err` representative `M` with NoTwo and `rho = 1`:

* input: the covered factor of layer `ell - 1` is `f + g_rem` with the two
  (14.29) bounds (`coveredLayerInput_split`);
* presentations: the canonical bottom-port-pair family of `M`;
* prefactor: the Proposition 9.8 prefactor at width `Delta = T / L`, transported
  from the exact `T` source (`section14_error_clock_prefactor`; this is where
  `beta ≤ 10^5 L` and `L Delta = T` enter);
* gain package: the root-first DOWN run with one gain block
  (`section14_single_run_gain_package_holds`), `I = Unit`;
* budget `2`: Definition 7.1's `rho` of a single-root molecule is `1 + rho = 2`,
  `card Unit = 1`, and at most `2 rho = 2` atoms lie in non-`{3}` pieces
  (`nonThreeAtoms_le_two_mul_rho`);
* rate: `|log eps|^{3K} = |log eps|^{(3K/2)(1+1)}`, and the time power drops from
  `n` to `n - 1` because `C Delta^{1/9} ≤ 1` once `L ≥ T C^9`.

The core `Section14GainCoreStatement` itself is node B5's open obligation; it is
a hypothesis here, not an axiom.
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
open Boltzmann.Estimates.Section14TErrorZeroClassRateClock
open RetainedFixedTopDisintegration MixedFixedRootCompositionTopFixed
open scoped ENNReal NNReal

noncomputable section

/-- `C width^{1/9} ≤ 1` once `T C^9 ≤ L` and `width = T / L`. -/
theorem width_root_le_one {C T : ℝ} (hC : 0 < C) (hT : 0 ≤ T) {L : ℕ} (positive : 0 < L)
    (large : T * C ^ 9 ≤ L) :
    C * (T / (L : ℝ)) ^ ((1 : ℝ) / 9) ≤ 1 := by
  have Lpos : (0 : ℝ) < L := by exact_mod_cast positive
  have ratio : C ^ 9 * (T / (L : ℝ)) ≤ 1 := by
    rw [mul_div_assoc', div_le_one Lpos]
    linarith [mul_comm T (C ^ 9)]
  have nonneg : 0 ≤ T / (L : ℝ) := div_nonneg hT Lpos.le
  have root : (C ^ 9 * (T / (L : ℝ))) ^ ((1 : ℝ) / 9) ≤ 1 :=
    Real.rpow_le_one (mul_nonneg (pow_nonneg hC.le 9) nonneg) ratio (by norm_num)
  rw [Real.mul_rpow (pow_nonneg hC.le 9) nonneg] at root
  have pow9 : (C ^ 9) ^ ((1 : ℝ) / 9) = C := by
    rw [show ((1 : ℝ) / 9) = ((9 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast hC.le (by norm_num)
  rwa [pow9] at root

/-- **Node B6b from node B5.** The generic package-level (14.28) core at the
standing coefficient gives the `rho = 1` core, for every positive `beta`. -/
theorem section14RhoOneClassRateCore_of_gainCore {d Gamma : ℕ} {hd : 2 ≤ d} {T beta A B0 : ℝ}
    (betaPositive : 0 < beta)
    (core : Section14GainCoreStatement d Gamma T beta
      (theoremOneSpatialEssentialDensityCoefficient beta T A B0 d).toReal) :
    Section14RhoOneClassRateCore d Gamma hd T beta A B0 := by
  obtain ⟨C, positiveC, L1, positiveL1, K, nonnegativeK, epsilon1, positiveEpsilon1, rate⟩ := core
  let L2 : ℕ := max L1 (max (⌈T * C ^ 9⌉₊ + 1) (⌈beta / 100000⌉₊ + 1))
  let lift : {L : ℕ // L2 ≤ L} → {L : ℕ // L1 ≤ L} := fun L => ⟨L.1, (le_max_left _ _).trans L.2⟩
  refine ⟨C, positiveC, L2, le_max_of_le_left positiveL1, fun L => 3 / 2 * K (lift L),
    fun L => by have := nonnegativeK (lift L); positivity,
    fun L => epsilon1 (lift L), fun L => positiveEpsilon1 _, ?_⟩
  intro L p compatible layers sameGamma small horizon two f0 finite q regular solution standing
    ell positiveEll bounded before M uniqueRoot connected hasAtom member noLinks bounds lines noTwo rhoOne
  -- the input split
  have horizon' : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T := by rw [layers]; exact horizon
  obtain ⟨f, remainder, measurableF, measurableR, split, fBound, rBound⟩ :=
    coveredLayerInput_split p hd two f0 finite horizon' solution standing ell positiveEll before
  rw [split]
  -- the generation and the numbers of the layer
  obtain ⟨generation⟩ := member
  have boundT : ⌈T * C ^ 9⌉₊ + 1 ≤ L.1 :=
    le_trans (le_max_left (⌈T * C ^ 9⌉₊ + 1) (⌈beta / 100000⌉₊ + 1)) (le_trans (le_max_right L1 _) L.2)
  have boundBeta : ⌈beta / 100000⌉₊ + 1 ≤ L.1 :=
    le_trans (le_max_right (⌈T * C ^ 9⌉₊ + 1) (⌈beta / 100000⌉₊ + 1)) (le_trans (le_max_right L1 _) L.2)
  have Lpositive : 0 < L.1 := lt_of_lt_of_le (Nat.succ_pos _) boundT
  have Lcast : (0 : ℝ) < L.1 := by exact_mod_cast Lpositive
  have tauPositive : (0 : ℝ) < p.tau.1 := p.tau.2
  have Tpositive : 0 < T := lt_of_lt_of_le (mul_pos Lcast tauPositive) horizon
  have pL : (p.L : ℝ) = L.1 := by exact_mod_cast layers
  have betaUpper : beta ≤ 100000 * (p.L : ℝ) := by
    rw [pL]
    have ceil := Nat.le_ceil (beta / 100000)
    have cast : ((⌈beta / 100000⌉₊ + 1 : ℕ) : ℝ) ≤ (L.1 : ℝ) := by
      exact_mod_cast boundBeta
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
  -- presentations and the transported prefactor
  let presentations : M.data.incidence.Definition73AtomBranchPresentationFamily := fun atom =>
    RawIncidence.Definition73AtomBranchPresentation.ofBottomPortPair M.wellFormed.linePathWellFormed
      (M.data.incidence.bottomPortPair M.wellFormed.atomsHaveTwoBottomPorts atom)
  have prefactor := section14_error_clock_prefactor generation presentations betaPositive betaUpper width
    timeBudget
  have prefactor' : Section14ClockPrefactor M presentations p.L Gamma beta T width := by
    rw [← sameGamma]
    exact prefactor
  -- the single-run gain package and its budget
  have positiveRho : 0 < M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ := by
    rw [rhoOne]; norm_num
  obtain ⟨pkg, _⟩ := LabeledMolecule.section14_single_run_gain_package_holds M uniqueRoot connected hasAtom
    noLinks noTwo positiveRho (d := d) p.epsilon presentations
  have rho71 : M.definition71Rho ≤ 2 := by
    have shape := (Section14TErrorCounting.TErrorRepresentative.singleRootShape ⟨generation⟩)
    rw [shape.definition71Rho_eq_one_add_recollisionNumber, rhoOne]
    norm_num
  have nonThree : nonThreeAtoms pkg ≤ 2 := by
    have bound := nonThreeAtoms_le_two_mul_rho M uniqueRoot connected hasAtom noLinks noTwo pkg
    rw [rhoOne] at bound
    exact_mod_cast bound
  have atoms : M.data.incidence.atomCount ≤
      (p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positiveEll, bounded⟩⟩).exactTAtomBound + 1 :=
    MoleculeData.ExactIsTErrorRepresentative.atomCount_le ⟨generation⟩
  have bound := rate (lift L) p compatible layers sameGamma small horizon ell positiveEll bounded f remainder
    measurableF measurableR fBound rBound M uniqueRoot connected hasAtom noLinks bounds atoms noTwo
    presentations width widthValue prefactor' Unit pkg 2 rho71 (by simp) nonThree
  refine bound.trans (ENNReal.ofReal_le_ofReal ?_)
  -- the rate conversion
  have large : T * C ^ 9 ≤ (L.1 : ℝ) := by
    have ceil := Nat.le_ceil (T * C ^ 9)
    have cast : ((⌈T * C ^ 9⌉₊ + 1 : ℕ) : ℝ) ≤ (L.1 : ℝ) := by
      exact_mod_cast boundT
    push_cast at cast
    linarith
  have small' := width_root_le_one positiveC Tpositive.le Lpositive large
  have baseNonneg : 0 ≤ C * (T / (L.1 : ℝ)) ^ ((1 : ℝ) / 9) :=
    mul_nonneg positiveC.le (Real.rpow_nonneg (div_nonneg Tpositive.le Lcast.le) _)
  have powers : (C * (T / (L.1 : ℝ)) ^ ((1 : ℝ) / 9)) ^ M.data.incidence.atomCount ≤
      (C * (T / (L.1 : ℝ)) ^ ((1 : ℝ) / 9)) ^ (M.data.incidence.atomCount - 1) :=
    pow_le_pow_of_le_one baseNonneg small' (Nat.sub_le _ 1)
  have logs : |Real.log p.epsilon| ^ (K (lift L) * (1 + ((2 : ℕ) : ℝ))) =
      |Real.log p.epsilon| ^ (3 / 2 * K (lift L) * (1 + ((1 : ℕ) : ℝ))) := by
    congr 1
    push_cast
    ring
  unfold coveredClassRate
  rw [Fintype.card_unit, logs]
  have logNonneg : 0 ≤ |Real.log p.epsilon| ^ (3 / 2 * K (lift L) * (1 + ((1 : ℕ) : ℝ))) :=
    Real.rpow_nonneg (abs_nonneg _) _
  have gainNonneg : 0 ≤ p.epsilon ^ (initialLinkUpsilon d * ((1 : ℕ) : ℝ)) :=
    Real.rpow_nonneg p.epsilon_positive.le _
  calc |Real.log p.epsilon| ^ (3 / 2 * K (lift L) * (1 + ((1 : ℕ) : ℝ))) *
        (C * (T / (L.1 : ℝ)) ^ ((1 : ℝ) / 9)) ^ M.data.incidence.atomCount *
        p.epsilon ^ (initialLinkUpsilon d * ((1 : ℕ) : ℝ))
      ≤ |Real.log p.epsilon| ^ (3 / 2 * K (lift L) * (1 + ((1 : ℕ) : ℝ))) *
        (C * (T / (L.1 : ℝ)) ^ ((1 : ℝ) / 9)) ^ (M.data.incidence.atomCount - 1) *
        p.epsilon ^ (initialLinkUpsilon d * ((1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left powers logNonneg) gainNonneg
    _ = _ := by push_cast; ring

end

end Boltzmann.Main
