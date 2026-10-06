module

public import Boltzmann.Estimates.BlueprintActualCoveredNativeLayerRecursion
public import Boltzmann.Estimates.Section15QuantitativeTreeRemovalStatement
public import Boltzmann.Estimates.BolToL1
public import Boltzmann.Estimates.LatticeBallsCoverDimension
public import Boltzmann.Main.ConcreteModel
public import Boltzmann.Main.TheoremOneMassNormalization

/-!
# Section 15: the `L¹` norm of `f^A` at an earlier layer and its powers

Locked source: arXiv:2408.07818v3, printed page 178 (removal of the isolated
empty top roots `J(M)`), where every removed line contributes one factor
`‖f^A((ℓ−1)τ)‖_{L¹}`; and printed page 62, where the `Bol` bound (6.2) of
Proposition 6.1 is turned into an `L¹` bound.

## What is proved

1. `layerLOneNorm_le_one_add`: for the actual measurable approximation
   `f^A = actualMeasurableLayerApproximation`, the strict induction input
   `ActualCoveredProposition61Before … ell` and every `k < ell`,

   `‖f^A(kτ)‖_{L¹} ≤ 1 + C · ε^{θ_k}`,

   with `C = lOneConstant d β = |B(0, √d)| · gaussianMass (9β/20) d`
   (`C ≠ ⊤` for `β > 0`). The covered factor `F_k` of `Before` equals
   `f^A(kτ)` almost everywhere; pointwise `|F_k| ≤ |F_k − q| + q`; the solution
   has unit mass at `kτ ≤ Lτ ≤ T` (from the essential Maxwellian bound and
   unit initial mass); and `‖F_k − q‖_{L¹} ≤ |B(0, √d)| · gaussianMass(β_k) ·
   Bol_{β_k}(F_k − q)`. The constant is uniform in the layer because
   `β_k ≥ β_L = 9β/20` for `k ≤ L` and the Gaussian mass decreases in its
   weight.
2. `one_add_lOneConstant_pow_le_log_sq`: with the explicit threshold
   `lOneEpsilonZero d β = min (e^{−2}) ((a / (2 (C + 1)))^{2/a})`,
   `a = lowestLayerTheta d = (9/10) θ_0` (which depends on `d` and `β` only,
   not on `L`), for every record with `ε ≤ ε₀`, every `k ≤ L` and every
   `n ≤ |log ε|`: `(1 + C ε^{θ_k})^n ≤ |log ε|²`. The proof is
   `(1 + x)^n ≤ e^{n x}`, `θ_k ≥ a`, `|log ε| ε^a ≤ 1/(C + 1)` below the
   threshold, and `e ≤ 4 ≤ |log ε|²` for `ε ≤ e^{−2}`.
3. `layerLOneNorm_pow_le_log_sq` combines both, and
   `layerLOneNorm_previous_pow_le_log_sq` / `layerLOneNorm_topStartTime_pow_le_log_sq`
   state it at the time `((ℓ − 1 : ℕ) : ℝ≥0) · τ` of the page-178 identity.

## Nonclaims

No dimension-compatibility, `Γ + 2 ≤ |log ε|` or spatial density hypothesis
is used. Nothing about Proposition 6.1, 6.3, the removal identity or the class
rate is asserted; the strict input `Before ℓ` is a hypothesis.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15SuppliedClassRateLOne

open MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open BlueprintActualCoveredNativeLayerRecursion
open Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualMeasurableLayerApproximation
open scoped ENNReal NNReal

noncomputable section

/-! ## The constants -/

/-- The smallest layer weight `β_L = 9β/20`; `β_k ≥ β_L` for every `k ≤ L`. -/
def lowestLayerBeta (beta : ℝ) : ℝ := 9 * beta / 20

/-- The smallest layer exponent `θ_L = (9/10) θ_0`, independent of `L`. -/
def lowestLayerTheta (d : ℕ) : ℝ := 9 / 10 * paperThetaZero d

/-- The `L¹` constant `|B(0, √d)| · gaussianMass (9β/20) d`, which is
`|B(0, √d)| · (20π/(9β))^{d/2}` for `β > 0`. -/
def lOneConstant (d : ℕ) (beta : ℝ) : ℝ≥0∞ :=
  volume (Metric.closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
    gaussianMass (lowestLayerBeta beta) d

/-- The explicit smallness threshold
`min (e^{−2}) ((a / (2 (C + 1)))^{2/a})`, `a = θ_L`, `C = lOneConstant d β`. -/
def lOneEpsilonZero (d : ℕ) (beta : ℝ) : ℝ :=
  min (Real.exp (-2))
    ((lowestLayerTheta d / (2 * ((lOneConstant d beta).toReal + 1))) ^
      (2 / lowestLayerTheta d))

theorem lowestLayerBeta_pos {beta : ℝ} (hbeta : 0 < beta) : 0 < lowestLayerBeta beta := by
  unfold lowestLayerBeta
  positivity

theorem lowestLayerBeta_le_layerBeta {L k : ℕ} (kL : k ≤ L) {beta : ℝ} (hbeta : 0 ≤ beta) :
    lowestLayerBeta beta ≤ layerBeta L beta k := by
  have h := layerBeta_anti (L := L) kL hbeta
  rw [layerBeta_last] at h
  unfold lowestLayerBeta
  exact h

theorem lowestLayerTheta_pos (d : ℕ) : 0 < lowestLayerTheta d := by
  unfold lowestLayerTheta
  exact mul_pos (by norm_num) (paperThetaZero_pos d)

theorem lowestLayerTheta_le_layerTheta {L k : ℕ} (kL : k ≤ L) (d : ℕ) :
    lowestLayerTheta d ≤ layerTheta L d k := by
  have h := layerTheta_anti (L := L) kL d
  rw [layerTheta_last] at h
  unfold lowestLayerTheta
  exact h

/-- The Gaussian mass decreases in its weight. -/
theorem gaussianMass_anti {b c : ℝ} (hbc : b ≤ c) (d : ℕ) :
    gaussianMass c d ≤ gaussianMass b d := by
  unfold gaussianMass
  refine lintegral_mono fun v => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have hv : 0 ≤ ‖v‖ ^ 2 := by positivity
  nlinarith

theorem lOneConstant_ne_top (d : ℕ) {beta : ℝ} (hbeta : 0 < beta) :
    lOneConstant d beta ≠ ⊤ :=
  ENNReal.mul_ne_top measure_closedBall_lt_top.ne
    (gaussianMass_ne_top (lowestLayerBeta_pos hbeta) d)

theorem lOneEpsilonZero_pos (d : ℕ) (beta : ℝ) : 0 < lOneEpsilonZero d beta := by
  have ha := lowestLayerTheta_pos d
  have hc : 0 ≤ (lOneConstant d beta).toReal := ENNReal.toReal_nonneg
  unfold lOneEpsilonZero
  refine lt_min (Real.exp_pos _) (Real.rpow_pos_of_pos ?_ _)
  positivity

/-! ## From the `Bol` bound to the `L¹` bound -/

/-- The real time `kτ` of an earlier layer lies in the solution interval. -/
theorem nativeGridTime_mem_Icc (p : Proposition325Parameters) {k : ℕ} (kL : k ≤ p.L)
    {T : ℝ} (horizon : BlueprintNativeLayerRecursion.nativeGridTime p p.L ≤ T) :
    BlueprintNativeLayerRecursion.nativeGridTime p k ∈ Set.Icc (0 : ℝ) T := by
  refine ⟨NNReal.coe_nonneg _, le_trans ?_ horizon⟩
  unfold BlueprintNativeLayerRecursion.nativeGridTime
  exact NNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr kL) zero_le)

/-- **`L¹` from `Bol` and unit mass.** If `F = G` almost everywhere, `g` is a
measurable density of unit mass and `Bol_b(F − g) ≤ bound`, then
`‖G‖_{L¹} ≤ 1 + |B(0, √d)| · gaussianMass b d · bound`. -/
theorem lintegral_ofReal_abs_le_one_add_of_bolNormReal {d : ℕ}
    {F G : Boltzmann.PhasePoint d → ℝ} (equal : F =ᵐ[volume] G)
    {g : Boltzmann.PhasePoint d → ℝ≥0∞} (gMeasurable : Measurable g)
    (gMass : ∫⁻ z, g z = 1) {b : ℝ} {bound : ℝ≥0∞}
    (bol : Kinetic.bolNormReal b (fun z => F z - (g z).toReal) ≤ bound) :
    ∫⁻ z, ENNReal.ofReal |G z| ≤
      1 + volume (Metric.closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
        (gaussianMass b d * bound) := by
  have congr : ∫⁻ z, ENNReal.ofReal |G z| = ∫⁻ z, ENNReal.ofReal |F z| := by
    apply lintegral_congr_ae
    filter_upwards [equal] with z hz
    rw [hz]
  have pointwise : ∀ z, ENNReal.ofReal |F z| ≤ ENNReal.ofReal |F z - (g z).toReal| + g z := by
    intro z
    have triangle : |F z| ≤ |F z - (g z).toReal| + (g z).toReal := by
      have h := abs_sub_abs_le_abs_sub (F z) (g z).toReal
      rw [abs_of_nonneg ENNReal.toReal_nonneg] at h
      linarith
    calc ENNReal.ofReal |F z|
        ≤ ENNReal.ofReal (|F z - (g z).toReal| + (g z).toReal) :=
          ENNReal.ofReal_le_ofReal triangle
      _ ≤ ENNReal.ofReal |F z - (g z).toReal| + ENNReal.ofReal (g z).toReal :=
          ENNReal.ofReal_add_le
      _ ≤ ENNReal.ofReal |F z - (g z).toReal| + g z :=
          add_le_add le_rfl ENNReal.ofReal_toReal_le
  have difference : ∫⁻ z, ENNReal.ofReal |F z - (g z).toReal| ≤
      volume (Metric.closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
        (gaussianMass b d * bound) := by
    refine (lintegral_le_bolNorm (beta := b) (latticeBallsCover_all_dimensions d)
      (fun z => ENNReal.ofReal |F z - (g z).toReal|)).trans ?_
    gcongr
    exact bol
  rw [congr]
  calc ∫⁻ z, ENNReal.ofReal |F z|
      ≤ ∫⁻ z, (ENNReal.ofReal |F z - (g z).toReal| + g z) := lintegral_mono pointwise
    _ = (∫⁻ z, ENNReal.ofReal |F z - (g z).toReal|) + ∫⁻ z, g z :=
        lintegral_add_right _ gMeasurable
    _ ≤ volume (Metric.closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
          (gaussianMass b d * bound) + 1 := by
        rw [gMass]
        exact add_le_add difference le_rfl
    _ = _ := add_comm _ _

/-- **Deliverable 1: the per-layer `L¹` bound.** Under the strict induction input
`Before ℓ`, for every `k < ℓ`, `‖f^A(kτ)‖_{L¹} ≤ 1 + C · ε^{θ_k}` with
`C = lOneConstant d β` (finite for `β > 0`, depending only on `d` and `β`). -/
theorem layerLOneNorm_le_one_add {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ ell, 1 ≤ ell → ell ≤ p.L → 2 ≤ p.Lambda ell)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
    {beta A T : ℝ} (hbeta : 0 < beta) {q : Kinetic.TimeDependentDensity d}
    (solution : Kinetic.FiniteIntervalClassicalBoltzmannSolution T f0 q)
    (bound : Boltzmann.Main.maxwellianEssSupBound beta A q T)
    (horizon : BlueprintNativeLayerRecursion.nativeGridTime p p.L ≤ T)
    {ell : ℕ} (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    {k : ℕ} (hk : k < ell) :
    Section15QuantitativeTreeRemoval.layerLOneNorm
        (actualMeasurableLayerApproximation p hd two f0 finite) ((k : ℝ≥0) * p.tau.1) ≤
      1 + lOneConstant d beta * ENNReal.ofReal (p.epsilon ^ layerTheta p.L d k) := by
  have kL : k ≤ p.L := hk.le.trans before.ell_le
  have timeIn := nativeGridTime_mem_Icc p kL horizon
  refine (lintegral_ofReal_abs_le_one_add_of_bolNormReal (before.actualAE k hk)
    (solution.measurable_on_interval _ timeIn)
    (Boltzmann.Main.theoremOneClassical_totalMass_eq_one f0 solution hbeta bound timeIn)
    (before.bound k hk)).trans ?_
  rw [lOneConstant, mul_assoc]
  gcongr
  exact gaussianMass_anti (lowestLayerBeta_le_layerBeta kL hbeta.le) d

/-! ## The power bound -/

/-- Below `(a / (2K))^{2/a}`: `|log ε| · ε^a ≤ 1/K`. -/
theorem abs_log_mul_rpow_le {a K ε : ℝ} (ha : 0 < a) (hK : 0 < K) (hε : 0 < ε)
    (hε1 : ε < 1) (small : ε ≤ (a / (2 * K)) ^ (2 / a)) :
    |Real.log ε| * ε ^ a ≤ 1 / K := by
  have hs : 0 < a / 2 := half_pos ha
  have habs : |Real.log ε| = Real.log ε⁻¹ := by
    rw [Real.log_inv, abs_of_neg (Real.log_neg hε hε1)]
  have hlog : Real.log ε⁻¹ ≤ ε⁻¹ ^ (a / 2) / (a / 2) :=
    Real.log_le_rpow_div (inv_nonneg.mpr hε.le) hs
  have hinv : ε⁻¹ ^ (a / 2) = (ε ^ (a / 2))⁻¹ := Real.inv_rpow hε.le _
  have hsplit : ε ^ a = ε ^ (a / 2) * ε ^ (a / 2) := by
    rw [← Real.rpow_add hε]
    congr 1
    ring
  have hpos : 0 < ε ^ (a / 2) := Real.rpow_pos_of_pos hε _
  have hbase : 0 ≤ a / (2 * K) := by positivity
  have hpow : ε ^ (a / 2) ≤ a / (2 * K) := by
    calc ε ^ (a / 2) ≤ ((a / (2 * K)) ^ (2 / a)) ^ (a / 2) :=
          Real.rpow_le_rpow hε.le small hs.le
      _ = a / (2 * K) := by
        rw [← Real.rpow_mul hbase]
        have hone : 2 / a * (a / 2) = 1 := by field_simp
        rw [hone, Real.rpow_one]
  calc |Real.log ε| * ε ^ a
      ≤ (ε ^ (a / 2))⁻¹ / (a / 2) * (ε ^ (a / 2) * ε ^ (a / 2)) := by
        rw [habs, hsplit, ← hinv]
        exact mul_le_mul_of_nonneg_right hlog (by positivity)
    _ = ε ^ (a / 2) / (a / 2) := by
        field_simp
    _ ≤ (a / (2 * K)) / (a / 2) := by gcongr
    _ = 1 / K := by
        field_simp

/-- **The power bound, general form.** For `C ≠ ⊤`, `0 < a ≤ θ` and
`0 < ε ≤ min (e^{−2}) ((a / (2 (C + 1)))^{2/a})`, every `n ≤ |log ε|` satisfies
`(1 + C ε^θ)^n ≤ |log ε|²`. -/
theorem one_add_mul_rpow_pow_le_log_sq {C : ℝ≥0∞} (hC : C ≠ ⊤) {a θ ε : ℝ}
    (ha : 0 < a) (haθ : a ≤ θ) (hε : 0 < ε)
    (small : ε ≤ min (Real.exp (-2)) ((a / (2 * (C.toReal + 1))) ^ (2 / a)))
    {n : ℕ} (hn : (n : ℝ) ≤ |Real.log ε|) :
    (1 + C * ENNReal.ofReal (ε ^ θ)) ^ n ≤ ENNReal.ofReal (|Real.log ε| ^ (2 : ℝ)) := by
  have hc : 0 ≤ C.toReal := ENNReal.toReal_nonneg
  have hx : 0 ≤ ε ^ θ := Real.rpow_nonneg hε.le _
  have expand : 1 + C * ENNReal.ofReal (ε ^ θ) = ENNReal.ofReal (1 + C.toReal * ε ^ θ) := by
    rw [ENNReal.ofReal_add zero_le_one (mul_nonneg hc hx), ENNReal.ofReal_one,
      ENNReal.ofReal_mul hc, ENNReal.ofReal_toReal hC]
  rw [expand, ← ENNReal.ofReal_pow (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hεexp : ε ≤ Real.exp (-2) := small.trans (min_le_left _ _)
  have hexp_lt : Real.exp (-2) < 1 := by
    have h := Real.exp_lt_exp.mpr (by norm_num : (-2 : ℝ) < 0)
    rwa [Real.exp_zero] at h
  have hε1 : ε < 1 := hεexp.trans_lt hexp_lt
  have hlog : Real.log ε ≤ -2 := (Real.log_le_iff_le_exp hε).mpr hεexp
  have htwo : 2 ≤ |Real.log ε| := by
    rw [abs_of_neg (by linarith)]
    linarith
  have hsmall : ε ≤ (a / (2 * (C.toReal + 1))) ^ (2 / a) := small.trans (min_le_right _ _)
  have hloga : |Real.log ε| * ε ^ a ≤ 1 / (C.toReal + 1) :=
    abs_log_mul_rpow_le ha (by positivity) hε hε1 hsmall
  have hxa : ε ^ θ ≤ ε ^ a := Real.rpow_le_rpow_of_exponent_ge hε hε1.le haθ
  have hprod : (n : ℝ) * (C.toReal * ε ^ θ) ≤ 1 := by
    calc (n : ℝ) * (C.toReal * ε ^ θ)
        ≤ |Real.log ε| * (C.toReal * ε ^ θ) :=
          mul_le_mul_of_nonneg_right hn (mul_nonneg hc hx)
      _ ≤ |Real.log ε| * (C.toReal * ε ^ a) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxa hc) (abs_nonneg _)
      _ = C.toReal * (|Real.log ε| * ε ^ a) := by ring
      _ ≤ C.toReal * (1 / (C.toReal + 1)) := mul_le_mul_of_nonneg_left hloga hc
      _ ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]
        linarith
  have hexp : (1 + C.toReal * ε ^ θ) ^ n ≤ Real.exp 1 := by
    calc (1 + C.toReal * ε ^ θ) ^ n ≤ Real.exp (C.toReal * ε ^ θ) ^ n :=
          pow_le_pow_left₀ (by positivity)
            (by linarith [Real.add_one_le_exp (C.toReal * ε ^ θ)]) n
      _ = Real.exp ((n : ℝ) * (C.toReal * ε ^ θ)) := (Real.exp_nat_mul _ n).symm
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hprod
  have hthree : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hsq : 4 ≤ |Real.log ε| ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    nlinarith
  linarith

/-- **Deliverable 2: the power bound.** For `β > 0`, every record with
`ε ≤ lOneEpsilonZero d β` (a threshold depending only on `d` and `β`), every
`k ≤ L` and every `n ≤ |log ε|`: `(1 + C ε^{θ_k})^n ≤ |log ε|²`. -/
theorem one_add_lOneConstant_pow_le_log_sq {d : ℕ} {beta : ℝ} (hbeta : 0 < beta)
    (p : Proposition325Parameters) (small : p.epsilon ≤ lOneEpsilonZero d beta)
    {k : ℕ} (kL : k ≤ p.L) {n : ℕ} (hn : (n : ℝ) ≤ |Real.log p.epsilon|) :
    (1 + lOneConstant d beta * ENNReal.ofReal (p.epsilon ^ layerTheta p.L d k)) ^ n ≤
      ENNReal.ofReal (|Real.log p.epsilon| ^ (2 : ℝ)) :=
  one_add_mul_rpow_pow_le_log_sq (lOneConstant_ne_top d hbeta) (lowestLayerTheta_pos d)
    (lowestLayerTheta_le_layerTheta kL d) p.epsilon_positive small hn

/-- Deliverable 2 in existential form: one `ε₀ > 0`, depending only on `d` and
`β`, serves every record, every layer `k ≤ L` and every `n ≤ |log ε|`. -/
theorem exists_epsilonZero_one_add_lOneConstant_pow_le_log_sq (d : ℕ) {beta : ℝ}
    (hbeta : 0 < beta) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ p : Proposition325Parameters, p.epsilon ≤ epsilon0 →
        ∀ k : ℕ, k ≤ p.L → ∀ n : ℕ, (n : ℝ) ≤ |Real.log p.epsilon| →
          (1 + lOneConstant d beta * ENNReal.ofReal (p.epsilon ^ layerTheta p.L d k)) ^ n ≤
            ENNReal.ofReal (|Real.log p.epsilon| ^ (2 : ℝ)) :=
  ⟨lOneEpsilonZero d beta, lOneEpsilonZero_pos d beta, fun p small _ kL _ hn =>
    one_add_lOneConstant_pow_le_log_sq hbeta p small kL hn⟩

/-! ## The combination -/

/-- **Deliverable 3.** Under `Before ℓ`, `ε ≤ lOneEpsilonZero d β`, `k < ℓ` and
`n ≤ |log ε|`: `‖f^A(kτ)‖_{L¹}^n ≤ |log ε|²`. -/
theorem layerLOneNorm_pow_le_log_sq {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ ell, 1 ≤ ell → ell ≤ p.L → 2 ≤ p.Lambda ell)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
    {beta A T : ℝ} (hbeta : 0 < beta) {q : Kinetic.TimeDependentDensity d}
    (solution : Kinetic.FiniteIntervalClassicalBoltzmannSolution T f0 q)
    (bound : Boltzmann.Main.maxwellianEssSupBound beta A q T)
    (horizon : BlueprintNativeLayerRecursion.nativeGridTime p p.L ≤ T)
    {ell : ℕ} (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    {k : ℕ} (hk : k < ell) (small : p.epsilon ≤ lOneEpsilonZero d beta)
    (n : ℕ) (hn : (n : ℝ) ≤ |Real.log p.epsilon|) :
    Section15QuantitativeTreeRemoval.layerLOneNorm
        (actualMeasurableLayerApproximation p hd two f0 finite) ((k : ℝ≥0) * p.tau.1) ^ n ≤
      ENNReal.ofReal (|Real.log p.epsilon| ^ (2 : ℝ)) :=
  (pow_le_pow_left₀ zero_le
      (layerLOneNorm_le_one_add p hd two f0 finite hbeta solution bound horizon before hk) n).trans
    (one_add_lOneConstant_pow_le_log_sq hbeta p small (hk.le.trans before.ell_le) hn)

/-- **Deliverable 3 at the previous layer.** For `1 ≤ ℓ`, the time
`((ℓ − 1 : ℕ) : ℝ≥0) · τ` of the page-178 identity. -/
theorem layerLOneNorm_previous_pow_le_log_sq {d : ℕ} (p : Proposition325Parameters)
    (hd : 2 ≤ d) (two : ∀ ell, 1 ≤ ell → ell ≤ p.L → 2 ≤ p.Lambda ell)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
    {beta A T : ℝ} (hbeta : 0 < beta) {q : Kinetic.TimeDependentDensity d}
    (solution : Kinetic.FiniteIntervalClassicalBoltzmannSolution T f0 q)
    (bound : Boltzmann.Main.maxwellianEssSupBound beta A q T)
    (horizon : BlueprintNativeLayerRecursion.nativeGridTime p p.L ≤ T)
    {ell : ℕ} (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (positive : 1 ≤ ell) (small : p.epsilon ≤ lOneEpsilonZero d beta)
    (n : ℕ) (hn : (n : ℝ) ≤ |Real.log p.epsilon|) :
    Section15QuantitativeTreeRemoval.layerLOneNorm
        (actualMeasurableLayerApproximation p hd two f0 finite)
        (((ell - 1 : ℕ) : ℝ≥0) * p.tau.1) ^ n ≤
      ENNReal.ofReal (|Real.log p.epsilon| ^ (2 : ℝ)) :=
  layerLOneNorm_pow_le_log_sq p hd two f0 finite hbeta solution bound horizon before
    (by omega) small n hn

/-- **Deliverable 3 at `topStartTime`.** The same bound at the start time
`(ℓ_hi − 1)τ` of a decorated source whose top layer is `ℓ`. -/
theorem layerLOneNorm_topStartTime_pow_le_log_sq {d : ℕ} (p : Proposition325Parameters)
    (hd : 2 ≤ d) (two : ∀ ell, 1 ≤ ell → ell ≤ p.L → 2 ≤ p.Lambda ell)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
    {beta A T : ℝ} (hbeta : 0 < beta) {q : Kinetic.TimeDependentDensity d}
    (solution : Kinetic.FiniteIntervalClassicalBoltzmannSolution T f0 q)
    (bound : Boltzmann.Main.maxwellianEssSupBound beta A q T)
    (horizon : BlueprintNativeLayerRecursion.nativeGridTime p p.L ≤ T)
    {ell : ℕ} (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (positive : 1 ≤ ell) (source : InitialGainMolecule)
    (top : source.molecule.data.layers.bounds.ellHi = ell)
    (small : p.epsilon ≤ lOneEpsilonZero d beta)
    (n : ℕ) (hn : (n : ℝ) ≤ |Real.log p.epsilon|) :
    Section15QuantitativeTreeRemoval.layerLOneNorm
        (actualMeasurableLayerApproximation p hd two f0 finite)
        (Section15QuantitativeTreeRemoval.topStartTime source p.tau) ^ n ≤
      ENNReal.ofReal (|Real.log p.epsilon| ^ (2 : ℝ)) := by
  unfold Section15QuantitativeTreeRemoval.topStartTime
  rw [top]
  exact layerLOneNorm_previous_pow_le_log_sq p hd two f0 finite hbeta solution bound horizon
    before positive small n hn

end

end Boltzmann.Estimates.Section15SuppliedClassRateLOne
