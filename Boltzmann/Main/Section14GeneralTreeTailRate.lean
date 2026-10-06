module

public import Boltzmann.Estimates.Section14GeneralTreeLocalizedBol
public import Boltzmann.Main.Section14ExactTClassRateCore
public import Boltzmann.Main.Section14CoveredLayerInputSplit

/-!
# The `rho = 0` tree tail of the covered Proposition 6.1 (node B3)

Locked arXiv:2408.07818v3, Section 14.3 (printed pp. 175--177): the
sub-leading terms (14.28) for the `rho = 0` classes with `|M|_p ≥ Lambda_ell`,
paid by the time factor; Definition 1.6(2) (constants `C` independent of `L`,
the logarithmic power and the threshold chosen after `L`).

`coveredTreeTailRate_holds` proves the frozen head `CoveredTreeTailRate`: for
every supported `rho = 0` class of `Definition511T ⟨Lambda_ell, Gamma⟩ ell`,
under the contextual hypotheses of the covered Proposition 6.1, the
`Bol^{beta_ell}` norm of its own-root mass is at most
`|log eps| (C Delta^{1/9})^n`, `Delta = T / L`.

The proof is per representative: the supported representative is an exact `T`
representative with `rho = 0`; its class mass is the single-root class mass;
the previous-layer input is `f + g_rem` with the standing and induction bounds;
and the general-tree class bound `section14GeneralTree_class_bol_bound`
(every single-root tree, through the pinned-line change of variables) gives
`Pre_L (base sqrt tau)^n`. The single `L`-dependent prefactor `Pre_L` is paid by
`|log eps|` below a threshold chosen after `L`, and
`sqrt tau ≤ (1 + T) Delta^{1/9}` because `tau ≤ Delta ≤ T`.

The bound holds for EVERY supported `rho = 0` class; the cutoff
`Lambda_ell ≤ |M|_p` of the head is not used.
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
open Boltzmann.Molecule.Section14GeneralTree
open scoped ENNReal NNReal

noncomputable section

/-! ## The constants -/

/-- The single `L`-dependent prefactor of the general-tree class bound. -/
def treeTailPrefactor (d L Gamma : ℕ) (T beta R : ℝ) : ℝ :=
  2 * (2 * (20 * T + 2 * (Real.sqrt (d : ℝ) + (d : ℝ) + 2) + 1) ^ d *
      (Nat.factorial (d + 1) : ℝ) / (beta / (100 * (L : ℝ)) / 8) ^ (d + 1)) * (R + 1) *
    Real.exp (100000 * (L : ℝ) / beta) *
    Real.exp (32 * ((4 + ActualAncestorWeightSummability.ancestorWeightConstant) * (1 + 8 * (Gamma : ℝ))) ^ 3)

/-- The per-atom constant of the general-tree class bound (without `sqrt tau`),
independent of `L`. -/
def treeTailBase (d Gamma : ℕ) (T beta R : ℝ) : ℝ :=
  2 * (2 : ℝ) ^ d * (R + 1) *
    (Real.exp (64 * ((4 + ActualAncestorWeightSummability.ancestorWeightConstant) * (1 + 8 * (Gamma : ℝ))) ^ 3) *
      (4 + ActualAncestorWeightSummability.ancestorWeightConstant) * Real.sqrt (100000 * T / beta)) *
    (Estimates.collisionLocalizationMass (beta / 4) d).toReal

/-- The per-atom rate constant `C` of the head, independent of `L`. -/
def treeTailConstant (d Gamma : ℕ) (T beta R : ℝ) : ℝ :=
  treeTailBase d Gamma T beta R * (1 + T) + 1

theorem treeTailBase_nonneg (d Gamma : ℕ) {T beta R : ℝ} (nonnegativeR : 0 ≤ R) :
    0 ≤ treeTailBase d Gamma T beta R := by
  have c : 0 ≤ ActualAncestorWeightSummability.ancestorWeightConstant :=
    ActualAncestorWeightSummability.ancestorWeightConstant_nonneg
  have m : 0 ≤ (Estimates.collisionLocalizationMass (beta / 4) d).toReal := ENNReal.toReal_nonneg
  unfold treeTailBase
  positivity

theorem treeTailPrefactor_nonneg (d L Gamma : ℕ) {T beta R : ℝ} (nonnegativeT : 0 ≤ T)
    (positiveBeta : 0 < beta) (nonnegativeR : 0 ≤ R) : 0 ≤ treeTailPrefactor d L Gamma T beta R := by
  unfold treeTailPrefactor
  positivity

theorem treeTailConstant_pos (d Gamma : ℕ) {T beta R : ℝ} (nonnegativeT : 0 ≤ T) (nonnegativeR : 0 ≤ R) :
    0 < treeTailConstant d Gamma T beta R := by
  have base := treeTailBase_nonneg d Gamma (T := T) (beta := beta) nonnegativeR
  unfold treeTailConstant
  positivity

/-- The general-tree rate factors into the prefactor and the `n`-th power of
the per-atom constant times `sqrt tau`. -/
theorem generalTreeClassBound_eq (d L Gamma : ℕ) (T beta R tau : ℝ) (n : ℕ) :
    generalTreeClassBound d L Gamma T beta R tau n =
      treeTailPrefactor d L Gamma T beta R * (treeTailBase d Gamma T beta R * Real.sqrt tau) ^ n := by
  unfold generalTreeClassBound generalTreeClockFactor exactTClockFactor treeTailPrefactor treeTailBase
  generalize 4 + ActualAncestorWeightSummability.ancestorWeightConstant = c
  generalize Real.exp (64 * (c * (1 + 8 * (Gamma : ℝ))) ^ 3) = e64
  generalize Real.exp (32 * (c * (1 + 8 * (Gamma : ℝ))) ^ 3) = e32
  generalize (Estimates.collisionLocalizationMass (beta / 4) d).toReal = m
  generalize Real.sqrt (100000 * T / beta) = s
  generalize Real.sqrt tau = r
  generalize R + 1 = r1
  generalize 2 * (20 * T + 2 * (Real.sqrt (d : ℝ) + (d : ℝ) + 2) + 1) ^ d * (Nat.factorial (d + 1) : ℝ) /
    (beta / (100 * (L : ℝ)) / 8) ^ (d + 1) = k
  ring

/-- `sqrt tau ≤ (1 + T) Delta^{1/9}` for `tau ≤ Delta ≤ T`. -/
theorem sqrt_le_one_add_mul_rpow {tau Delta T : ℝ} (nonnegativeTau : 0 ≤ tau) (tauLe : tau ≤ Delta)
    (deltaLe : Delta ≤ T) : Real.sqrt tau ≤ (1 + T) * Delta ^ ((1 : ℝ) / 9) := by
  have nonnegativeDelta : 0 ≤ Delta := nonnegativeTau.trans tauLe
  have nonnegativeT : 0 ≤ T := nonnegativeDelta.trans deltaLe
  have rootNonneg : 0 ≤ Delta ^ ((1 : ℝ) / 9) := Real.rpow_nonneg nonnegativeDelta _
  calc
    Real.sqrt tau ≤ Real.sqrt Delta := Real.sqrt_le_sqrt tauLe
    _ ≤ _ := by
      rcases le_total Delta 1 with small | large
      · rw [Real.sqrt_eq_rpow]
        have power : Delta ^ ((1 : ℝ) / 2) ≤ Delta ^ ((1 : ℝ) / 9) :=
          Real.rpow_le_rpow_of_exponent_ge' nonnegativeDelta small (by norm_num) (by norm_num)
        nlinarith
      · have root : Real.sqrt Delta ≤ Delta := by
          rw [Real.sqrt_le_left nonnegativeDelta]
          nlinarith
        have one : 1 ≤ Delta ^ ((1 : ℝ) / 9) := Real.one_le_rpow large (by norm_num)
        nlinarith

/-- **The scalar step.** Below the threshold `exp(-max 1 Pre_L)`, the
general-tree rate is at most the head's rate with log power one. -/
theorem generalTreeClassBound_le_coveredClassRate (d Gamma : ℕ) {T beta R : ℝ} (nonnegativeT : 0 ≤ T)
    (positiveBeta : 0 < beta) (nonnegativeR : 0 ≤ R) {L : ℕ} (positiveL : 1 ≤ L) {tau : ℝ} (nonnegativeTau : 0 ≤ tau)
    (horizon : (L : ℝ) * tau ≤ T) {epsilon : ℝ} (he : 0 < epsilon)
    (small : epsilon ≤ Real.exp (-(max 1 (treeTailPrefactor d L Gamma T beta R)))) (n : ℕ) :
    generalTreeClassBound d L Gamma T beta R tau n ≤
      coveredClassRate d (treeTailConstant d Gamma T beta R) 1 epsilon (T / (L : ℝ)) n 0 0 := by
  have positiveLReal : (0 : ℝ) < L := by exact_mod_cast positiveL
  have tauLe : tau ≤ T / (L : ℝ) := by
    rw [le_div_iff₀ positiveLReal]
    linarith
  have deltaLe : T / (L : ℝ) ≤ T := div_le_self nonnegativeT (by exact_mod_cast positiveL)
  have rootBound := sqrt_le_one_add_mul_rpow nonnegativeTau tauLe deltaLe
  have baseNonneg := treeTailBase_nonneg d Gamma (T := T) (beta := beta) nonnegativeR
  have prefactorNonneg := treeTailPrefactor_nonneg d L Gamma (beta := beta) nonnegativeT positiveBeta nonnegativeR
  have rootNonneg : 0 ≤ (T / (L : ℝ)) ^ ((1 : ℝ) / 9) :=
    Real.rpow_nonneg (div_nonneg nonnegativeT positiveLReal.le) _
  have perAtom : treeTailBase d Gamma T beta R * Real.sqrt tau ≤
      treeTailConstant d Gamma T beta R * (T / (L : ℝ)) ^ ((1 : ℝ) / 9) := by
    unfold treeTailConstant
    have scaled := mul_le_mul_of_nonneg_left rootBound baseNonneg
    nlinarith
  have logBound : treeTailPrefactor d L Gamma T beta R ≤ |Real.log epsilon| := by
    have logarithm := (Real.log_le_iff_le_exp he).mpr small
    have bound : max 1 (treeTailPrefactor d L Gamma T beta R) ≤ -Real.log epsilon := by linarith
    exact (le_max_right _ _).trans (bound.trans (neg_le_abs _))
  rw [generalTreeClassBound_eq]
  unfold coveredClassRate
  simp only [Nat.cast_zero, add_zero, mul_one, Real.rpow_one, mul_zero, Real.rpow_zero]
  exact mul_le_mul logBound
    (pow_le_pow_left₀ (mul_nonneg baseNonneg (Real.sqrt_nonneg _)) perAtom n)
    (pow_nonneg (mul_nonneg baseNonneg (Real.sqrt_nonneg _)) n) (abs_nonneg _)

/-! ## The head -/

/-- **The `rho = 0` tree tail of the covered Proposition 6.1.** -/
theorem coveredTreeTailRate_holds (d Gamma : ℕ) (hd : 2 ≤ d) (T beta A B0 : ℝ) (nonnegativeT : 0 ≤ T)
    (positiveBeta : 0 < beta) : CoveredTreeTailRate d Gamma hd T beta A B0 := by
  obtain ⟨R, hR⟩ : ∃ R, R = (theoremOneSpatialEssentialDensityCoefficient beta T A B0 d).toReal := ⟨_, rfl⟩
  have nonnegativeR : 0 ≤ R := hR ▸ ENNReal.toReal_nonneg
  refine ⟨treeTailConstant d Gamma T beta R, treeTailConstant_pos d Gamma nonnegativeT nonnegativeR,
    max 1 ⌈beta⌉₊, le_max_left _ _, fun _ => 1, fun _ => zero_le_one,
    fun L => Real.exp (-(max 1 (treeTailPrefactor d L.1 Gamma T beta R))), fun _ => Real.exp_pos _, ?_⟩
  intro L p _compatible layers sameGamma small horizon two f0 finite q _regular solution standing ell
    positive bounded before cls supported hasAtom rhoZeroClass _cutoff
  have hd0 : 0 < d := by omega
  have positiveL : 1 ≤ L.1 := (le_max_left _ _).trans L.2
  have smallOne : p.epsilon ≤ 1 := by
    refine small.trans (Real.exp_le_one_iff.mpr ?_)
    have := le_max_left 1 (treeTailPrefactor d L.1 Gamma T beta R)
    linarith
  have betaLe : beta ≤ (p.L : ℝ) := by
    rw [layers]
    calc
      beta ≤ (⌈beta⌉₊ : ℝ) := Nat.le_ceil beta
      _ ≤ (L.1 : ℝ) := by exact_mod_cast (le_max_right _ _).trans L.2
  have horizon' : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T := by
    rw [layers]
    exact horizon
  obtain ⟨f, remainder, measurableF, measurableR, split, solutionBound, remainderBound⟩ :=
    coveredLayerInput_split p hd two f0 finite horizon' solution (hR ▸ standing) ell positive before
  have member := coveredSubleadingClass_exactT p ell positive bounded cls supported
  have rhoZero := (coveredMoleculeRho_eq_zero_iff _).mp rhoZeroClass
  rw [coveredSubleadingClassMass_eq_singleRootClassMass p ell positive bounded cls supported hasAtom member,
    split]
  have classBound := section14GeneralTree_class_bol_bound
    (p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩) (Quotient.out cls).1 member
    member.2.2.2.1 (section14_exact_T_connected member) hasAtom rhoZero hd0 positiveBeta betaLe p.tau
    horizon' p.epsilon_positive smallOne nonnegativeR f remainder measurableF measurableR solutionBound
    remainderBound
  refine classBound.trans (ENNReal.ofReal_le_ofReal ?_)
  change generalTreeClassBound d p.L p.Gamma T beta R p.tau.1 (Quotient.out cls).1.data.incidence.atomCount ≤ _
  generalize (Quotient.out cls).1.data.incidence.atomCount = n
  rw [sameGamma, layers]
  exact generalTreeClassBound_le_coveredClassRate d Gamma nonnegativeT positiveBeta nonnegativeR positiveL
    (NNReal.coe_nonneg _) horizon p.epsilon_positive small _

/-- The tree tail in the form consumed by
`theoremOneClassicalExplicitRateStatement_of_coresAndProposition63`. -/
theorem coveredTreeTailRate_holds_all (d Gamma : ℕ) (hd : 2 ≤ d) :
    ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      CoveredTreeTailRate d Gamma hd T beta A B0 :=
  fun T beta A B0 nonnegativeT positiveBeta _ _ =>
    coveredTreeTailRate_holds d Gamma hd T beta A B0 nonnegativeT positiveBeta

end

end Boltzmann.Main
