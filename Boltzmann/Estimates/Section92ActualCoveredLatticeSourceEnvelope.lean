module

public import Boltzmann.Estimates.BlueprintActualCoveredNativeLayerRecursion
public import Boltzmann.Kinetic.StandingBound

/-!
# A summable lattice envelope for the same Covered source

The envelope keeps the local lattice suprema of the strictly preceding
Covered errors and the same solution at their original grid times. Its
lattice sum is controlled by Before and the solution's standing bound.
Within each closed sqrt(d) lattice cell, the positive Maxwellian weight
cancels its negative Gaussian without converting the envelope to a real
number. This source-end result supplies the original bottom lattice
weights; it does not assert any cut-fiber AE statement or integral rate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualCoveredLatticeSourceEnvelope

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Boltzmann.Kinetic BlueprintActualCoveredNativeLayerRecursion
open Boltzmann.Main.Section14ActualCompletePointwiseCoveredNativeRecursion
open scoped ENNReal BigOperators

noncomputable section

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)

/-- The single original earlier layer keeps its error and same-solution
lattice weights. Its lattice sum costs only Bq + 1, without an ell factor. -/
def coveredLayerLatticeSourceEnvelope (beta : ℝ) (q : TimeDependentDensity d)
    (k : ℕ) (alpha : Fin d → ℤ) : ℝ≥0∞ :=
  bolLocalSup (layerBeta p.L beta k)
    (fun z => ENNReal.ofReal
      |(actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite k).1 z -
        (q (BlueprintNativeLayerRecursion.nativeGridTime p k) z).toReal|) alpha +
    bolLocalSup beta (q (BlueprintNativeLayerRecursion.nativeGridTime p k)) alpha

/-- The actual earlier Covered errors and the same solution retain their
individual local lattice weights, before any original bottom product. -/
def coveredLatticeSourceEnvelope (beta : ℝ) (q : TimeDependentDensity d)
    (ell : ℕ) (alpha : Fin d → ℤ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range ell,
    (bolLocalSup (layerBeta p.L beta k)
      (fun z => ENNReal.ofReal
        |(actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite k).1 z -
          (q (BlueprintNativeLayerRecursion.nativeGridTime p k) z).toReal|) alpha +
      bolLocalSup beta (q (BlueprintNativeLayerRecursion.nativeGridTime p k)) alpha)

private theorem local_sup_gaussian (beta : ℝ) (f : PhasePoint d → ℝ≥0∞)
    (alpha : Fin d → ℤ) (phase : PhasePoint d)
    (inCell : ‖phase.1 - latticePosition alpha‖ ≤ Real.sqrt (d : ℝ)) :
    f phase ≤ bolLocalSup beta f alpha *
      ENNReal.ofReal (Real.exp (-beta * ‖phase.2‖ ^ 2)) := by
  have weighted : maxwellianWeight beta phase * f phase ≤ bolLocalSup beta f alpha := by
    change bolIntegrand beta f phase ≤ _
    dsimp only [bolLocalSup]
    exact le_iSup_of_le ⟨phase, inCell⟩ le_rfl
  have cancel : maxwellianWeight beta phase *
      ENNReal.ofReal (Real.exp (-beta * ‖phase.2‖ ^ 2)) = 1 := by
    rw [maxwellianWeight, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    have exponent : beta * ‖phase.2‖ ^ 2 + -beta * ‖phase.2‖ ^ 2 = 0 := by ring
    rw [exponent, Real.exp_zero, ENNReal.ofReal_one]
  calc
    f phase = (maxwellianWeight beta phase * f phase) *
        ENNReal.ofReal (Real.exp (-beta * ‖phase.2‖ ^ 2)) := by
      rw [mul_right_comm, cancel, one_mul]
    _ ≤ _ := mul_le_mul' weighted le_rfl

private theorem layer_envelope_grid_spec
    (beta : ℝ) (betaPositive : 0 < beta) (q : TimeDependentDensity d)
    (ell : ℕ) (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (k : ℕ) (earlier : k < ell) (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (standing : BolNormBounded beta (q (BlueprintNativeLayerRecursion.nativeGridTime p k)) Bq) :
    (∑' alpha : Fin d → ℤ,
      coveredLayerLatticeSourceEnvelope p hd two f0 finite beta q k alpha) ≤
        ENNReal.ofReal (Bq + 1) ∧
      (∀ alpha, coveredLayerLatticeSourceEnvelope p hd two f0 finite beta q k alpha ≠ ⊤) ∧
      (∀ (alpha : Fin d → ℤ) (phase : PhasePoint d),
        ‖phase.1 - latticePosition alpha‖ ≤ Real.sqrt (d : ℝ) →
        ENNReal.ofReal
          |(actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite k).1 phase| ≤
            coveredLayerLatticeSourceEnvelope p hd two f0 finite beta q k alpha *
              ENNReal.ofReal (Real.exp (-(2 * beta / 5) * ‖phase.2‖ ^ 2))) := by
  have inRange : k ≤ p.L := earlier.le.trans before.ell_le
  have errorBound :
      bolNormReal (layerBeta p.L beta k)
        (fun z => (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite k).1 z -
          (q (BlueprintNativeLayerRecursion.nativeGridTime p k) z).toReal) ≤ 1 := by
    have power : p.epsilon ^ layerTheta p.L d k ≤ 1 :=
      Real.rpow_le_one p.epsilon_positive.le p.epsilon_lt_one.le (layerTheta_pos inRange d).le
    exact (before.bound k earlier).trans (by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal power)
  have total :
      (∑' alpha : Fin d → ℤ,
        coveredLayerLatticeSourceEnvelope p hd two f0 finite beta q k alpha) ≤
          ENNReal.ofReal (Bq + 1) := by
    dsimp only [coveredLayerLatticeSourceEnvelope]
    rw [ENNReal.tsum_add]
    change bolNormReal (layerBeta p.L beta k)
      (fun z => (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite k).1 z -
        (q (BlueprintNativeLayerRecursion.nativeGridTime p k) z).toReal) +
      bolNorm beta (q (BlueprintNativeLayerRecursion.nativeGridTime p k)) ≤ _
    calc
      _ ≤ 1 + ENNReal.ofReal Bq := add_le_add errorBound standing
      _ = ENNReal.ofReal (Bq + 1) := by
        rw [ENNReal.ofReal_add BqNonnegative zero_le_one, ENNReal.ofReal_one]
        exact add_comm _ _
  refine ⟨total, ?_, ?_⟩
  · intro alpha
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((ENNReal.le_tsum alpha).trans total)
  · intro alpha phase inCell
    let g := (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite k).1
    let solution := q (BlueprintNativeLayerRecursion.nativeGridTime p k)
    let error := fun z => g z - (solution z).toReal
    let gaussian := ENNReal.ofReal (Real.exp (-(2 * beta / 5) * ‖phase.2‖ ^ 2))
    have weight := layerBeta_anti (L := p.L) inRange betaPositive.le
    rw [layerBeta_last] at weight
    have errorWeight : 2 * beta / 5 ≤ layerBeta p.L beta k := by linarith
    have solutionWeight : 2 * beta / 5 ≤ beta := by linarith
    have errorCell : ENNReal.ofReal |error phase| ≤
        bolLocalSup (layerBeta p.L beta k) (fun z => ENNReal.ofReal |error z|) alpha *
          gaussian := by
      exact (local_sup_gaussian (2 * beta / 5) (fun z => ENNReal.ofReal |error z|)
        alpha phase inCell).trans
        (mul_le_mul' (bolLocalSup_mono_beta errorWeight _ alpha) le_rfl)
    have solutionPoint : ENNReal.ofReal |(solution phase).toReal| ≤ solution phase := by
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le
    have solutionCell : ENNReal.ofReal |(solution phase).toReal| ≤
        bolLocalSup beta solution alpha * gaussian :=
      solutionPoint.trans ((local_sup_gaussian (2 * beta / 5) solution alpha phase inCell).trans
        (mul_le_mul' (bolLocalSup_mono_beta solutionWeight solution alpha) le_rfl))
    have decompose : g phase = error phase + (solution phase).toReal := by
      dsimp only [error]
      ring
    have triangle : |g phase| ≤ |error phase| + |(solution phase).toReal| := by
      rw [decompose]
      exact abs_add_le _ _
    change ENNReal.ofReal |g phase| ≤ _
    calc
      _ ≤ ENNReal.ofReal (|error phase| + |(solution phase).toReal|) :=
        ENNReal.ofReal_le_ofReal triangle
      _ = ENNReal.ofReal |error phase| + ENNReal.ofReal |(solution phase).toReal| :=
        ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
      _ ≤ bolLocalSup (layerBeta p.L beta k)
          (fun z => ENNReal.ofReal |error z|) alpha * gaussian +
          bolLocalSup beta solution alpha * gaussian := add_le_add errorCell solutionCell
      _ = (bolLocalSup (layerBeta p.L beta k)
          (fun z => ENNReal.ofReal |error z|) alpha + bolLocalSup beta solution alpha) *
          gaussian := (add_mul _ _ _).symm
      _ = _ := rfl

private theorem envelope_grid_spec
    (beta : ℝ) (betaPositive : 0 < beta) (q : TimeDependentDensity d)
    (ell : ℕ) (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (standing : ∀ k, k < ell →
      BolNormBounded beta (q (BlueprintNativeLayerRecursion.nativeGridTime p k)) Bq) :
    (∑' alpha : Fin d → ℤ, coveredLatticeSourceEnvelope p hd two f0 finite beta q ell alpha) ≤
        ENNReal.ofReal ((ell : ℝ) * (Bq + 1)) ∧
      (∀ alpha, coveredLatticeSourceEnvelope p hd two f0 finite beta q ell alpha ≠ ⊤) ∧
      (∀ k, k < ell → ∀ (alpha : Fin d → ℤ) (phase : PhasePoint d),
        ‖phase.1 - latticePosition alpha‖ ≤ Real.sqrt (d : ℝ) →
        ENNReal.ofReal
          |(actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite k).1 phase| ≤
            coveredLatticeSourceEnvelope p hd two f0 finite beta q ell alpha *
              ENNReal.ofReal (Real.exp (-(2 * beta / 5) * ‖phase.2‖ ^ 2))) := by
  have layerSpec (k : ℕ) (earlier : k < ell) :=
    layer_envelope_grid_spec p hd two f0 finite beta betaPositive q ell before k earlier
      Bq BqNonnegative (standing k earlier)
  have total :
      (∑' alpha : Fin d → ℤ, coveredLatticeSourceEnvelope p hd two f0 finite beta q ell alpha) ≤
        ENNReal.ofReal ((ell : ℝ) * (Bq + 1)) := by
    classical
    change (∑' alpha : Fin d → ℤ, ∑ k ∈ Finset.range ell,
      coveredLayerLatticeSourceEnvelope p hd two f0 finite beta q k alpha) ≤ _
    rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    calc
      _ ≤ ∑ _k ∈ Finset.range ell, ENNReal.ofReal (Bq + 1) := by
        apply Finset.sum_le_sum
        intro k member
        exact (layerSpec k (Finset.mem_range.mp member)).1
      _ = (ell : ℝ≥0∞) * ENNReal.ofReal (Bq + 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ENNReal.ofReal ((ell : ℝ) * (Bq + 1)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg ell), ENNReal.ofReal_natCast]
  refine ⟨total, ?_, ?_⟩
  · intro alpha
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((ENNReal.le_tsum alpha).trans total)
  · intro k earlier alpha phase inCell
    have termLe : coveredLayerLatticeSourceEnvelope p hd two f0 finite beta q k alpha ≤
        coveredLatticeSourceEnvelope p hd two f0 finite beta q ell alpha := by
      change _ ≤ ∑ j ∈ Finset.range ell,
        coveredLayerLatticeSourceEnvelope p hd two f0 finite beta q j alpha
      exact Finset.single_le_sum
        (f := fun j : ℕ => coveredLayerLatticeSourceEnvelope p hd two f0 finite beta q j alpha)
        (fun _ _ => (show (0 : ℝ≥0∞) ≤ _ from bot_le)) (Finset.mem_range.mpr earlier)
    exact ((layerSpec k earlier).2.2 alpha phase inCell).trans (mul_le_mul' termLe le_rfl)

private theorem standing_at_grid
    (beta : ℝ) (q : TimeDependentDensity d) (ell : ℕ) (bounded : ell ≤ p.L)
    (Bq T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (standing : ∀ time ∈ Set.Icc (0 : ℝ) T, BolNormBounded beta (q time) Bq)
    (k : ℕ) (earlier : k < ell) :
    BolNormBounded beta (q (BlueprintNativeLayerRecursion.nativeGridTime p k)) Bq := by
  have inRange : k ≤ p.L := earlier.le.trans bounded
  have gridRead : BlueprintNativeLayerRecursion.nativeGridTime p k =
      (k : ℝ) * (p.tau.1 : ℝ) := by
    simp only [BlueprintNativeLayerRecursion.nativeGridTime, NNReal.coe_mul, NNReal.coe_natCast]
  apply standing _
  constructor
  · rw [gridRead]
    exact mul_nonneg (Nat.cast_nonneg k) p.tau.1.2
  · calc
      _ = (k : ℝ) * (p.tau.1 : ℝ) := gridRead
      _ ≤ (p.L : ℝ) * (p.tau.1 : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast inRange) p.tau.1.2
      _ ≤ T := horizon

/-- A single original bottom layer costs Bq + 1 in its lattice sum and has
its own same-cell Gaussian bound. No sum over earlier layers is paid by
this bound, and finiteness is produced rather than assumed. -/
theorem covered_layer_lattice_source_envelope
    (beta : ℝ) (betaPositive : 0 < beta) (q : TimeDependentDensity d)
    (ell : ℕ) (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (k : ℕ) (earlier : k < ell) (Bq : ℝ) (BqNonnegative : 0 ≤ Bq) (T : ℝ)
    (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (standing : ∀ time ∈ Set.Icc (0 : ℝ) T, BolNormBounded beta (q time) Bq) :
    (∑' alpha : Fin d → ℤ,
      coveredLayerLatticeSourceEnvelope p hd two f0 finite beta q k alpha) ≤
        ENNReal.ofReal (Bq + 1) ∧
      (∀ alpha, coveredLayerLatticeSourceEnvelope p hd two f0 finite beta q k alpha ≠ ⊤) ∧
      (∀ (alpha : Fin d → ℤ) (phase : PhasePoint d),
        ‖phase.1 - latticePosition alpha‖ ≤ Real.sqrt (d : ℝ) →
        ENNReal.ofReal
          |(actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite k).1 phase| ≤
            coveredLayerLatticeSourceEnvelope p hd two f0 finite beta q k alpha *
              ENNReal.ofReal (Real.exp (-(2 * beta / 5) * ‖phase.2‖ ^ 2))) := by
  exact layer_envelope_grid_spec p hd two f0 finite beta betaPositive q ell before k earlier
    Bq BqNonnegative (standing_at_grid p beta q ell before.ell_le Bq T horizon standing k earlier)

/-- The original physical horizon supplies the same solution's grid bound.
The explicit lattice envelope is summable and finite at every lattice point,
and dominates every strictly earlier Covered factor in that same cell.
No current-layer Bol bound or source/fiber integral estimate is assumed. -/
theorem covered_lattice_source_envelope
    (beta : ℝ) (betaPositive : 0 < beta) (q : TimeDependentDensity d)
    (ell : ℕ) (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq) (T : ℝ)
    (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (standing : ∀ time ∈ Set.Icc (0 : ℝ) T, BolNormBounded beta (q time) Bq) :
    (∑' alpha : Fin d → ℤ, coveredLatticeSourceEnvelope p hd two f0 finite beta q ell alpha) ≤
        ENNReal.ofReal ((ell : ℝ) * (Bq + 1)) ∧
      (∀ alpha, coveredLatticeSourceEnvelope p hd two f0 finite beta q ell alpha ≠ ⊤) ∧
      (∀ k, k < ell → ∀ (alpha : Fin d → ℤ) (phase : PhasePoint d),
        ‖phase.1 - latticePosition alpha‖ ≤ Real.sqrt (d : ℝ) →
        ENNReal.ofReal
          |(actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite k).1 phase| ≤
            coveredLatticeSourceEnvelope p hd two f0 finite beta q ell alpha *
              ENNReal.ofReal (Real.exp (-(2 * beta / 5) * ‖phase.2‖ ^ 2))) := by
  exact envelope_grid_spec p hd two f0 finite beta betaPositive q ell before Bq BqNonnegative
    (standing_at_grid p beta q ell before.ell_le Bq T horizon standing)

end

end Boltzmann.Estimates.Section92ActualCoveredLatticeSourceEnvelope
