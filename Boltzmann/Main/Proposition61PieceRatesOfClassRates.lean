module

public import Boltzmann.Main.Proposition61ClassRateSums
public import Boltzmann.Estimates.Proposition72NaturalCapLogarithmicBounds
public import Boltzmann.Molecule.Section10.Proposition72AuxiliaryStructuralCaps

/-!
# The contextual Proposition 6.1 piece-rates from the per-class heads

Locked arXiv:2408.07818v3, Section 14.3: summing the per-class bound (14.28)
against the count `C^n |log eps|^{C* rho}` over `n` and `rho` gives
`sum ≲ eps^{upsilon/3} ≤ (4/5) eps^{theta_ell}`; the `rho = 0` part with
`|M|_p ≥ Lambda_ell` is paid by the power of `tau` and the choice of
`Lambda_ell`. Definition 1.6(2)--(3): `C` independent of `L`, `C*` depending on
`L`, `epsilon` small depending on `C*`; `A_L = |log eps|`,
`Lambda_ell = A_ell^{10 d}`, `theta_0 = 3^{-d-8}`, `upsilon = 3^{-d-1}`.

## What is proved

`coveredP61ContextualPieceRates_of_classRates`: the five heads of
`Boltzmann.Main.Proposition61ClassRateHeads` (the `rho > 0` class rate, the
`rho = 0` tree-tail rate, the `T^err` class rate and the two class counts)
imply `CoveredP61ContextualPieceRates d Gamma hd T beta A B0`, with both pieces
at `2 eps^{theta_ell} / 5`.

The layer bound is the maximum of the heads' layer bounds and
`⌈T (4 D C)^9⌉ + 1`, which makes the `n`-ratios `D C Delta^{1/9}` at the fixed
width `Delta = T / L` of the heads at most one quarter (`T ≥ 0` comes from the
horizon `L tau ≤ T`). The threshold after `L` is the minimum
of the heads' thresholds, `e^{-1}`, and five thresholds making
`|log eps|^{M} eps^{s}` small, for the log powers `M` of the heads at that `L`
and `s = upsilon/(20 Gamma)` or `s = 9 upsilon/20 - theta_0 > 0`. Then:

* the `T` class sum is at most
  `4 eps^{9 upsilon/20} |log eps|^{J+K} + 2 |log eps|^{J+K'} (1/2)^{Lambda-1}`
  (`subleadingClassSum_le`), and `(1/2)^{Lambda-1} ≤ 4 eps^{1/2}` because
  `|log eps| < A_L + 1 ≤ Lambda_ell + 1`;
* the `T^err` class sum is at most `(1 + 2D) 2 eps^{9 upsilon/20} |log eps|^{J+K}`
  (`errorClassSum_le`), and `4 (exactTAtomBound + 1) ≤ 4 (3 + Gamma)
  |log eps|^{layerSizeExponent}` (`A_mul_Lambda_sq_le`, `A_mul_Lambda_le`);
* `theta_0 = upsilon / 3^7` and `theta_ell ≤ theta_0`, so
  `eps^{9 upsilon/20} = eps^{9 upsilon/20 - theta_0} eps^{theta_0}` with
  `eps^{theta_0} ≤ eps^{theta_ell}`.

## Nonclaims

The five heads are hypotheses; none is proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Classical MeasureTheory
open Boltzmann.Kinetic Boltzmann.Estimates Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Section14ActualCompletePointwiseCoveredNativeRecursion
open Boltzmann.Estimates.BlueprintActualCoveredNativeLayerRecursion
open scoped ENNReal NNReal

noncomputable section

/-! ## Numerical facts -/

/-- `|log eps| ≥ 1` below `e^{-1}`. -/
private theorem one_le_abs_log_of_le_exp {epsilon : ℝ} (he : 0 < epsilon)
    (small : epsilon ≤ Real.exp (-1)) : 1 ≤ |Real.log epsilon| := by
  have hlog : Real.log epsilon ≤ -1 := by
    calc Real.log epsilon ≤ Real.log (Real.exp (-1)) := Real.log_le_log he small
      _ = -1 := Real.log_exp _
  rw [abs_of_neg (by linarith)]
  linarith

/-- `theta_0 = 3^{-d-8} = upsilon / 3^7`. -/
private theorem paperThetaZero_eq_upsilon_div (d : ℕ) :
    paperThetaZero d = initialLinkUpsilon d / 2187 := by
  unfold paperThetaZero initialLinkUpsilon
  have split : -((d : ℝ) + 8) = (((-(d : ℤ) - 1 : ℤ)) : ℝ) + (-7) := by
    push_cast
    ring
  rw [split, Real.rpow_add (by norm_num), Real.rpow_intCast]
  have seven : (3 : ℝ) ^ (-7 : ℝ) = 1 / 2187 := by
    rw [show (-7 : ℝ) = -((7 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    norm_num
  rw [seven]
  ring

/-- `upsilon ≤ 1`. -/
private theorem initialLinkUpsilon_le_one_aux (d : ℕ) : initialLinkUpsilon d ≤ 1 := by
  unfold initialLinkUpsilon
  exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)

/-- `(1/2)^N ≤ 4 eps^{1/2}` as soon as `|log eps| < N + 2`. -/
private theorem half_pow_le_of_abs_log_lt {epsilon : ℝ} (he : 0 < epsilon) (he1 : epsilon < 1)
    {N : ℕ} (hN : |Real.log epsilon| < (N : ℝ) + 2) :
    (2⁻¹ : ℝ) ^ N ≤ 4 * epsilon ^ ((1 : ℝ) / 2) := by
  have hlog : Real.log epsilon < 0 := Real.log_neg he he1
  have habs : |Real.log epsilon| = -Real.log epsilon := abs_of_neg hlog
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    linarith
  have lhs : (2⁻¹ : ℝ) ^ N = Real.exp (-((N : ℝ) * Real.log 2)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), Real.log_inv]
    congr 1
    ring
  have rhs : Real.exp (2 * Real.log 2 + Real.log epsilon / 2) =
      4 * epsilon ^ ((1 : ℝ) / 2) := by
    rw [Real.exp_add, Real.rpow_def_of_pos he, two_mul, Real.exp_add, Real.exp_log (by norm_num),
      show Real.log epsilon / 2 = Real.log epsilon * (1 / 2) by ring]
    norm_num
  have key : ((N : ℝ) + 2) * (1 / 2) ≤ ((N : ℝ) + 2) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog2 (by positivity)
  rw [lhs, ← rhs]
  apply Real.exp_le_exp.mpr
  linarith

/-- For `0 ≤ T` and `T Cn^9 < L`, the fixed width `Delta = T / L` satisfies
`Cn Delta^{1/9} ≤ 1`. -/
private theorem rpow_ninth_le_one_of_layers {T Cn : ℝ} (hCn : 0 ≤ Cn) (hT : 0 ≤ T) {L : ℕ}
    (hL : T * Cn ^ 9 < (L : ℝ)) :
    Cn * (T / (L : ℝ)) ^ ((1 : ℝ) / 9) ≤ 1 := by
  have hC9 : 0 ≤ Cn ^ 9 := pow_nonneg hCn 9
  have hLpos : (0 : ℝ) < L := lt_of_le_of_lt (mul_nonneg hT hC9) hL
  have hDelta : 0 ≤ T / (L : ℝ) := div_nonneg hT hLpos.le
  have key : Cn ^ 9 * (T / (L : ℝ)) < 1 := by
    rw [mul_div_assoc', div_lt_one hLpos]
    linarith
  have hpow : (Cn * (T / (L : ℝ)) ^ ((1 : ℝ) / 9)) ^ 9 = Cn ^ 9 * (T / (L : ℝ)) := by
    rw [mul_pow, ← Real.rpow_natCast ((T / (L : ℝ)) ^ ((1 : ℝ) / 9)) 9, ← Real.rpow_mul hDelta]
    norm_num
  have hnonneg : 0 ≤ Cn * (T / (L : ℝ)) ^ ((1 : ℝ) / 9) :=
    mul_nonneg hCn (Real.rpow_nonneg hDelta _)
  exact (pow_le_one_iff_of_nonneg hnonneg (n := 9) (by norm_num)).mp (by rw [hpow]; exact key.le)

/-- `exactTAtomBound + 1 ≤ (3 + Gamma) |log eps|^{layerSizeExponent}` at every
layer: `A_ell Lambda_ell^2` and `A_ell Lambda_ell` are at most
`A_L^{layerSizeExponent}` and `A_L ≤ |log eps|`. -/
private theorem exactTAtomBound_add_one_le (p : Proposition325Parameters)
    (hdim : 1 ≤ p.scaleDimension) (ell : ℕ) (positive : 1 ≤ ell) (bounded : ell ≤ p.L)
    (hlam : 1 ≤ |Real.log p.epsilon|) :
    ((p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩).exactTAtomBound : ℝ) + 1 ≤
      (3 + (p.Gamma : ℝ)) * |Real.log p.epsilon| ^ p.layerSizeExponent := by
  have h1 := p.A_mul_Lambda_sq_le hdim bounded
  have h2 := p.A_mul_Lambda_le hdim bounded
  have hnat : (p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩).exactTAtomBound ≤
      p.A p.L ^ p.layerSizeExponent * (2 + p.Gamma) := by
    show p.A ell * p.Lambda ell ^ 2 * (1 + p.Gamma) + p.A ell * p.Lambda ell ≤ _
    calc p.A ell * p.Lambda ell ^ 2 * (1 + p.Gamma) + p.A ell * p.Lambda ell
        ≤ p.A p.L ^ p.layerSizeExponent * (1 + p.Gamma) + p.A p.L ^ p.layerSizeExponent :=
          Nat.add_le_add (Nat.mul_le_mul_right _ h1) h2
      _ = p.A p.L ^ p.layerSizeExponent * (2 + p.Gamma) := by ring
  have hcast : ((p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩).exactTAtomBound : ℝ) ≤
      (p.A p.L : ℝ) ^ p.layerSizeExponent * (2 + (p.Gamma : ℝ)) := by
    exact_mod_cast hnat
  have hpow : (p.A p.L : ℝ) ^ p.layerSizeExponent ≤ |Real.log p.epsilon| ^ p.layerSizeExponent :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) p.A_terminal_cast_le_log _
  have hpowG : (p.A p.L : ℝ) ^ p.layerSizeExponent * (2 + (p.Gamma : ℝ)) ≤
      |Real.log p.epsilon| ^ p.layerSizeExponent * (2 + (p.Gamma : ℝ)) :=
    mul_le_mul_of_nonneg_right hpow (by positivity)
  have hone : 1 ≤ |Real.log p.epsilon| ^ p.layerSizeExponent := one_le_pow₀ hlam
  nlinarith

/-- `|log eps| < Lambda_ell + 1` at every layer: `|log eps| < A_L + 1` and
`A_L ≤ A_ell ≤ Lambda_ell`. -/
private theorem abs_log_lt_Lambda_add_one (p : Proposition325Parameters)
    (hdim : 1 ≤ p.scaleDimension) {ell : ℕ} (bounded : ell ≤ p.L) :
    |Real.log p.epsilon| < (p.Lambda ell : ℝ) + 1 := by
  have h1 := p.log_lt_A_terminal_succ
  have h2 : p.A p.L ≤ p.Lambda ell :=
    (p.terminal_le_A hdim bounded).trans (p.A_le_Lambda hdim bounded)
  have h3 : ((p.A p.L + 1 : ℕ) : ℝ) ≤ (p.Lambda ell : ℝ) + 1 := by
    exact_mod_cast Nat.succ_le_succ h2
  linarith

/-- The three `n`-ratios at the fixed width `Delta = T / L` are at most one half
once `4 D C Delta^{1/9} ≤ 1`, which holds for `0 ≤ T` and `L > T (4 D C)^9`. -/
private theorem nRatios_of_layers {T CS CT CE DS DE : ℝ} (hCS : 0 ≤ CS) (hCT : 0 ≤ CT)
    (hCE : 0 ≤ CE) (hDS : 0 ≤ DS) (hDE : 0 ≤ DE) (hT : 0 ≤ T) {L : ℕ}
    (hL : T * (4 * (DS + DE) * (CS + CT + CE)) ^ 9 < (L : ℝ)) :
    DS * (CS * (T / (L : ℝ)) ^ ((1 : ℝ) / 9)) ≤ 2⁻¹ ∧
      DS * (2 * CT * (T / (L : ℝ)) ^ ((1 : ℝ) / 9)) ≤ 2⁻¹ ∧
      DE * (CE * (T / (L : ℝ)) ^ ((1 : ℝ) / 9)) ≤ 2⁻¹ := by
  have hX := rpow_ninth_le_one_of_layers
    (by positivity : 0 ≤ 4 * (DS + DE) * (CS + CT + CE)) hT hL
  have ht : 0 ≤ (T / (L : ℝ)) ^ ((1 : ℝ) / 9) := Real.rpow_nonneg (div_nonneg hT (Nat.cast_nonneg L)) _
  have h1 : DS * CS ≤ (DS + DE) * (CS + CT + CE) :=
    mul_le_mul (by linarith) (by linarith) hCS (by linarith)
  have h2 : DS * CT ≤ (DS + DE) * (CS + CT + CE) :=
    mul_le_mul (by linarith) (by linarith) hCT (by linarith)
  have h3 : DE * CE ≤ (DS + DE) * (CS + CT + CE) :=
    mul_le_mul (by linarith) (by linarith) hCE (by linarith)
  have k1 := mul_le_mul_of_nonneg_right h1 ht
  have k2 := mul_le_mul_of_nonneg_right h2 ht
  have k3 := mul_le_mul_of_nonneg_right h3 ht
  have kX : (DS + DE) * (CS + CT + CE) * (T / (L : ℝ)) ^ ((1 : ℝ) / 9) ≤ 4⁻¹ := by linarith
  refine ⟨?_, ?_, ?_⟩
  · calc DS * (CS * (T / (L : ℝ)) ^ ((1 : ℝ) / 9))
        = DS * CS * (T / (L : ℝ)) ^ ((1 : ℝ) / 9) := by ring
      _ ≤ 2⁻¹ := by linarith
  · calc DS * (2 * CT * (T / (L : ℝ)) ^ ((1 : ℝ) / 9))
        = 2 * (DS * CT * (T / (L : ℝ)) ^ ((1 : ℝ) / 9)) := by ring
      _ ≤ 2⁻¹ := by linarith
  · calc DE * (CE * (T / (L : ℝ)) ^ ((1 : ℝ) / 9))
        = DE * CE * (T / (L : ℝ)) ^ ((1 : ℝ) / 9) := by ring
      _ ≤ 2⁻¹ := by linarith

/-- The `epsilon`-thresholds of the summation, for given log powers: below the
threshold, `eps ≤ e^{-1}`, the two `rho`-ratios are at most one half, and the
three remainders `|log eps|^M eps^{9 upsilon/20 - theta_0}` are small. -/
private theorem exists_numeric_threshold (d Gamma : ℕ) (hGamma : 1 ≤ Gamma) (DE : ℝ)
    (hDE : 0 ≤ DE) (M1 M2 M3 M4 : ℝ) :
    ∃ e : ℝ, 0 < e ∧ ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ e →
      epsilon ≤ Real.exp (-1) ∧
      |Real.log epsilon| ^ M1 * epsilon ^ (initialLinkUpsilon d / (20 * (Gamma : ℝ))) ≤ 2⁻¹ ∧
      |Real.log epsilon| ^ M2 * epsilon ^ (initialLinkUpsilon d / (20 * (Gamma : ℝ))) ≤ 2⁻¹ ∧
      |Real.log epsilon| ^ M1 * epsilon ^ (9 * initialLinkUpsilon d / 20 - paperThetaZero d) ≤
        1 / 20 ∧
      |Real.log epsilon| ^ M3 * epsilon ^ (9 * initialLinkUpsilon d / 20 - paperThetaZero d) ≤
        1 / 40 ∧
      |Real.log epsilon| ^ M4 * epsilon ^ (9 * initialLinkUpsilon d / 20 - paperThetaZero d) ≤
        1 / (20 * (3 + (Gamma : ℝ)) * (1 + 2 * DE)) := by
  have hu : 0 < initialLinkUpsilon d := initialLinkUpsilon_pos d
  have hGammaR : (0 : ℝ) < Gamma := by exact_mod_cast hGamma
  have hγ : 0 < initialLinkUpsilon d / (20 * (Gamma : ℝ)) := by positivity
  have hδ : 0 < 9 * initialLinkUpsilon d / 20 - paperThetaZero d := by
    rw [paperThetaZero_eq_upsilon_div d]
    linarith
  obtain ⟨e2, he2, h2⟩ := exists_abs_log_rpow_mul_rpow_le M1 _ 2⁻¹ hγ (by norm_num)
  obtain ⟨e3, he3, h3⟩ := exists_abs_log_rpow_mul_rpow_le M2 _ 2⁻¹ hγ (by norm_num)
  obtain ⟨e4, he4, h4⟩ := exists_abs_log_rpow_mul_rpow_le M1 _ (1 / 20) hδ (by norm_num)
  obtain ⟨e5, he5, h5⟩ := exists_abs_log_rpow_mul_rpow_le M3 _ (1 / 40) hδ (by norm_num)
  obtain ⟨e6, he6, h6⟩ := exists_abs_log_rpow_mul_rpow_le M4 _
    (1 / (20 * (3 + (Gamma : ℝ)) * (1 + 2 * DE))) hδ (by positivity)
  refine ⟨min (min (min (Real.exp (-1)) e2) (min e3 e4)) (min e5 e6),
    lt_min (lt_min (lt_min (Real.exp_pos _) he2) (lt_min he3 he4)) (lt_min he5 he6), ?_⟩
  intro epsilon he hle
  refine ⟨hle.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))),
    h2 epsilon he (hle.trans ((min_le_left _ _).trans ((min_le_left _ _).trans
      (min_le_right _ _)))),
    h3 epsilon he (hle.trans ((min_le_left _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))),
    h4 epsilon he (hle.trans ((min_le_left _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))),
    h5 epsilon he (hle.trans ((min_le_right _ _).trans (min_le_left _ _))),
    h6 epsilon he (hle.trans ((min_le_right _ _).trans (min_le_right _ _)))⟩

/-- `eps^{9 upsilon/20} = eps^{9 upsilon/20 - theta_0} eps^{theta_0}`. -/
private theorem rpow_split_theta {epsilon : ℝ} (he : 0 < epsilon) (d : ℕ) :
    epsilon ^ (9 * initialLinkUpsilon d / 20) =
      epsilon ^ (9 * initialLinkUpsilon d / 20 - paperThetaZero d) *
        epsilon ^ paperThetaZero d := by
  rw [← Real.rpow_add he]
  congr 1
  ring

/-- **The residual piece at one context** from the `T^err` class rate and count
at that context and the numerical facts. -/
private theorem residualPiece_of_classRate {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ ell, 1 ≤ ell → ell ≤ p.L → 2 ≤ p.Lambda ell)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
    (beta : ℝ) (ell : ℕ) (positive : 1 ≤ ell) (bounded : ell ≤ p.L) (Gamma : ℕ)
    (hGamma : 1 ≤ Gamma) (pGamma : p.Gamma = Gamma) (hdim : 1 ≤ p.scaleDimension)
    (width : ℝ) (hwidth : 0 ≤ width) (C K D J : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (rate : ∀ errorClass : ExactDefinition320TError
        (p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩),
      ∃ good : ℕ, 1 ≤ good ∧
        coveredMoleculeRho (Quotient.out errorClass).1 ≤ 10 * Gamma * good + 1 ∧
        Kinetic.bolNorm (Boltzmann.layerBeta p.L beta ell)
            (coveredErrorClassMass errorClass p.epsilon p.tau
              (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite (ell - 1)).1) ≤
          ENNReal.ofReal (coveredClassRate d C K p.epsilon width
            ((Quotient.out errorClass).1.data.incidence.atomCount - 1)
            (coveredMoleculeRho (Quotient.out errorClass).1) good))
    (count : ∀ n r : ℕ, Finite (CoveredErrorClassFiber
        (p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩) n r) ∧
      (Nat.card (CoveredErrorClassFiber
        (p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩) n r) : ℝ) ≤
        D ^ n * |Real.log p.epsilon| ^ (J * (1 + (r : ℝ))))
    (small : D * (C * width ^ ((1 : ℝ) / 9)) ≤ 2⁻¹)
    (hexp : p.epsilon ≤ Real.exp (-1))
    (ratio : |Real.log p.epsilon| ^ (J + K) *
      p.epsilon ^ (initialLinkUpsilon d / (20 * (Gamma : ℝ))) ≤ 2⁻¹)
    (fin : |Real.log p.epsilon| ^ ((p.layerSizeExponent : ℝ) + (J + K)) *
        p.epsilon ^ (9 * initialLinkUpsilon d / 20 - paperThetaZero d) ≤
      1 / (20 * (3 + (Gamma : ℝ)) * (1 + 2 * D))) :
    coveredResidualPieceBound p hd two f0 finite beta ell positive bounded := by
  have he : 0 < p.epsilon := p.epsilon_positive
  have he1 : p.epsilon < 1 := p.epsilon_lt_one
  have hlam : 1 ≤ |Real.log p.epsilon| := one_le_abs_log_of_le_exp he hexp
  have hlampos : 0 < |Real.log p.epsilon| := lt_of_lt_of_le one_pos hlam
  have sumE := errorClassSum_le (p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩)
    Gamma hGamma (Boltzmann.layerBeta p.L beta ell) p.epsilon p.tau
    (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite (ell - 1)).1
    width hwidth C K D J hC hD he he1 rate count small ratio
  apply coveredResidualPieceBound_of_le
  have hB := exactTAtomBound_add_one_le p hdim ell positive bounded hlam
  rw [pGamma] at hB
  have hconst : (4 * (((p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩).exactTAtomBound :
      ℝ≥0∞) + 1)) = ENNReal.ofReal
        (4 * (((p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩).exactTAtomBound : ℝ) +
          1)) := by
    rw [ENNReal.ofReal_mul (p := 4) (by norm_num), ENNReal.ofReal_add (by positivity) (by norm_num),
      ENNReal.ofReal_natCast, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [hconst]
  refine (mul_le_mul_of_nonneg_left sumE (by positivity)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hP : 0 ≤ p.epsilon ^ paperThetaZero d := Real.rpow_nonneg he.le _
  have htheta : p.epsilon ^ paperThetaZero d ≤ p.epsilon ^ Boltzmann.layerTheta p.L d ell :=
    Real.rpow_le_rpow_of_exponent_ge he he1.le (layerTheta_le p.L d ell)
  have hA : 0 ≤ p.epsilon ^ (9 * initialLinkUpsilon d / 20) := Real.rpow_nonneg he.le _
  have hlamJK : 0 ≤ |Real.log p.epsilon| ^ (J + K) := Real.rpow_nonneg (abs_nonneg _) _
  have hQ : 0 ≤ (1 + 2 * D) * (2 * (p.epsilon ^ (9 * initialLinkUpsilon d / 20) *
      |Real.log p.epsilon| ^ (J + K))) := by positivity
  have hpos : 0 < (3 + (Gamma : ℝ)) * (1 + 2 * D) := by positivity
  have hM : (3 + (Gamma : ℝ)) * (1 + 2 * D) *
      (|Real.log p.epsilon| ^ ((p.layerSizeExponent : ℝ) + (J + K)) *
        p.epsilon ^ (9 * initialLinkUpsilon d / 20 - paperThetaZero d)) ≤ 1 / 20 := by
    calc (3 + (Gamma : ℝ)) * (1 + 2 * D) *
          (|Real.log p.epsilon| ^ ((p.layerSizeExponent : ℝ) + (J + K)) *
            p.epsilon ^ (9 * initialLinkUpsilon d / 20 - paperThetaZero d))
        ≤ (3 + (Gamma : ℝ)) * (1 + 2 * D) * (1 / (20 * (3 + (Gamma : ℝ)) * (1 + 2 * D))) :=
          mul_le_mul_of_nonneg_left fin hpos.le
      _ = 1 / 20 := by field_simp
  have hrewrite : (3 + (Gamma : ℝ)) * |Real.log p.epsilon| ^ p.layerSizeExponent *
      ((1 + 2 * D) * (2 * (p.epsilon ^ (9 * initialLinkUpsilon d / 20) *
        |Real.log p.epsilon| ^ (J + K)))) =
      2 * ((3 + (Gamma : ℝ)) * (1 + 2 * D) *
        (|Real.log p.epsilon| ^ ((p.layerSizeExponent : ℝ) + (J + K)) *
          p.epsilon ^ (9 * initialLinkUpsilon d / 20 - paperThetaZero d))) *
        p.epsilon ^ paperThetaZero d := by
    rw [rpow_split_theta he d, Real.rpow_add hlampos (p.layerSizeExponent : ℝ) (J + K),
      Real.rpow_natCast]
    ring
  have hstep := mul_le_mul_of_nonneg_right hB hQ
  have hfinal := mul_le_mul_of_nonneg_right hM hP
  nlinarith

/-- **The sub-leading piece at one context** from the `rho > 0` class rate, the
tree-tail rate and the `T` count at that context and the numerical facts. -/
private theorem subleadingPiece_of_classRates {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ ell, 1 ≤ ell → ell ≤ p.L → 2 ≤ p.Lambda ell)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
    (beta : ℝ) (ell : ℕ) (positive : 1 ≤ ell) (bounded : ell ≤ p.L) (Gamma : ℕ)
    (hGamma : 1 ≤ Gamma) (hdim : 1 ≤ p.scaleDimension) (width : ℝ) (hwidth : 0 ≤ width)
    (CS KS CT KT D J : ℝ) (hCS : 0 ≤ CS) (hCT : 0 ≤ CT) (hD : 0 ≤ D)
    (rateS : ∀ (cls : Definition511T ⟨p.Lambda ell, p.Gamma⟩ ell)
      (supported : (Quotient.out cls).1.data.IsFull ∧
        (Quotient.out cls).1.data.incidence.linkCount = 0)
      (hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom),
      0 < coveredMoleculeRho (Quotient.out cls).1 →
      ∃ good : ℕ, 1 ≤ good ∧ coveredMoleculeRho (Quotient.out cls).1 ≤ 10 * Gamma * good ∧
        Kinetic.bolNorm (Boltzmann.layerBeta p.L beta ell)
            (coveredSubleadingClassMass ⟨p.Lambda ell, p.Gamma⟩ ell cls supported hasAtom
              p.epsilon p.tau
              (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite (ell - 1)).1) ≤
          ENNReal.ofReal (coveredClassRate d CS KS p.epsilon width
            (Quotient.out cls).1.data.incidence.atomCount
            (coveredMoleculeRho (Quotient.out cls).1) good))
    (rateT : ∀ (cls : Definition511T ⟨p.Lambda ell, p.Gamma⟩ ell)
      (supported : (Quotient.out cls).1.data.IsFull ∧
        (Quotient.out cls).1.data.incidence.linkCount = 0)
      (hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom),
      coveredMoleculeRho (Quotient.out cls).1 = 0 →
      p.Lambda ell ≤ (Quotient.out cls).1.data.incidence.lineCount →
        Kinetic.bolNorm (Boltzmann.layerBeta p.L beta ell)
            (coveredSubleadingClassMass ⟨p.Lambda ell, p.Gamma⟩ ell cls supported hasAtom
              p.epsilon p.tau
              (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite (ell - 1)).1) ≤
          ENNReal.ofReal (coveredClassRate d CT KT p.epsilon width
            (Quotient.out cls).1.data.incidence.atomCount 0 0))
    (count : ∀ n r : ℕ, Finite (CoveredSubleadingClassFiber ⟨p.Lambda ell, p.Gamma⟩ ell n r) ∧
      (Nat.card (CoveredSubleadingClassFiber ⟨p.Lambda ell, p.Gamma⟩ ell n r) : ℝ) ≤
        D ^ n * |Real.log p.epsilon| ^ (J * (1 + (r : ℝ))))
    (smallS : D * (CS * width ^ ((1 : ℝ) / 9)) ≤ 2⁻¹)
    (smallT : D * (2 * CT * width ^ ((1 : ℝ) / 9)) ≤ 2⁻¹)
    (ratio : |Real.log p.epsilon| ^ (J + KS) *
      p.epsilon ^ (initialLinkUpsilon d / (20 * (Gamma : ℝ))) ≤ 2⁻¹)
    (finS : |Real.log p.epsilon| ^ (J + KS) *
      p.epsilon ^ (9 * initialLinkUpsilon d / 20 - paperThetaZero d) ≤ 1 / 20)
    (finT : |Real.log p.epsilon| ^ (J + KT) *
      p.epsilon ^ (9 * initialLinkUpsilon d / 20 - paperThetaZero d) ≤ 1 / 40) :
    coveredSubleadingPieceBound p hd two f0 finite beta ell positive bounded := by
  have he : 0 < p.epsilon := p.epsilon_positive
  have he1 : p.epsilon < 1 := p.epsilon_lt_one
  have sumS := subleadingClassSum_le (d := d) ⟨p.Lambda ell, p.Gamma⟩ ell Gamma hGamma
    (Boltzmann.layerBeta p.L beta ell) p.epsilon p.tau
    (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite (ell - 1)).1
    width hwidth CS KS CT KT D J hCS hCT hD he he1 rateS rateT count smallS smallT ratio
  apply (coveredSubleadingPieceBound_iff p hd two f0 finite beta ell positive bounded).mpr
  refine sumS.trans ?_
  have hP : 0 ≤ p.epsilon ^ paperThetaZero d := Real.rpow_nonneg he.le _
  have htheta : p.epsilon ^ paperThetaZero d ≤ p.epsilon ^ Boltzmann.layerTheta p.L d ell :=
    Real.rpow_le_rpow_of_exponent_ge he he1.le (layerTheta_le p.L d ell)
  have hhalf : (2⁻¹ : ℝ) ^ (p.Lambda ell - 1) ≤ 4 * p.epsilon ^ ((1 : ℝ) / 2) := by
    apply half_pow_le_of_abs_log_lt he he1
    have h1 := abs_log_lt_Lambda_add_one p hdim bounded
    have h2 : (p.Lambda ell : ℝ) + 1 ≤ ((p.Lambda ell - 1 : ℕ) : ℝ) + 2 := by
      have : p.Lambda ell + 1 ≤ (p.Lambda ell - 1) + 2 := by omega
      exact_mod_cast this
    linarith
  have hu1 : initialLinkUpsilon d ≤ 1 := initialLinkUpsilon_le_one_aux d
  have hhalf' : p.epsilon ^ ((1 : ℝ) / 2) ≤ p.epsilon ^ (9 * initialLinkUpsilon d / 20) :=
    Real.rpow_le_rpow_of_exponent_ge he he1.le (by linarith)
  have hchain : (2⁻¹ : ℝ) ^ (p.Lambda ell - 1) ≤
      4 * (p.epsilon ^ (9 * initialLinkUpsilon d / 20 - paperThetaZero d) *
        p.epsilon ^ paperThetaZero d) := by
    rw [← rpow_split_theta he d]
    linarith
  have hT0 : 0 ≤ |Real.log p.epsilon| ^ (J + KT) := Real.rpow_nonneg (abs_nonneg _) _
  have k1 := mul_le_mul_of_nonneg_right finS hP
  have k2 := mul_le_mul_of_nonneg_right finT hP
  have k3 := mul_le_mul_of_nonneg_left hchain hT0
  have term1 : 4 * (p.epsilon ^ (9 * initialLinkUpsilon d / 20) *
      |Real.log p.epsilon| ^ (J + KS)) ≤ 4 * (1 / 20) * p.epsilon ^ paperThetaZero d := by
    rw [rpow_split_theta he d]
    nlinarith
  have term2 : 2 * (|Real.log p.epsilon| ^ (J + KT) * (2⁻¹ : ℝ) ^ (p.Lambda ell - 1)) ≤
      8 * (1 / 40) * p.epsilon ^ paperThetaZero d := by
    nlinarith
  have hnn1 : 0 ≤ 4 * (p.epsilon ^ (9 * initialLinkUpsilon d / 20) *
      |Real.log p.epsilon| ^ (J + KS)) := by
    have : 0 ≤ p.epsilon ^ (9 * initialLinkUpsilon d / 20) := Real.rpow_nonneg he.le _
    have : 0 ≤ |Real.log p.epsilon| ^ (J + KS) := Real.rpow_nonneg (abs_nonneg _) _
    positivity
  have hnn2 : 0 ≤ 2 * (|Real.log p.epsilon| ^ (J + KT) * (2⁻¹ : ℝ) ^ (p.Lambda ell - 1)) := by
    have : 0 ≤ (2⁻¹ : ℝ) ^ (p.Lambda ell - 1) := by positivity
    positivity
  show ENNReal.ofReal (4 * (p.epsilon ^ (9 * initialLinkUpsilon d / 20) *
      |Real.log p.epsilon| ^ (J + KS))) +
    ENNReal.ofReal (2 * (|Real.log p.epsilon| ^ (J + KT) * (2⁻¹ : ℝ) ^ (p.Lambda ell - 1))) ≤ _
  rw [← ENNReal.ofReal_add hnn1 hnn2]
  apply ENNReal.ofReal_le_ofReal
  linarith

/-! ## The assembly -/

/-- **The contextual Proposition 6.1 piece-rates from the per-class heads.**
The `rho > 0` class rate, the tree-tail rate, the `T^err` class rate and the two
class counts imply `CoveredP61ContextualPieceRates`: at every layer of every
admissible context both the residual piece and the sub-leading piece are at most
`2 eps^{theta_ell} / 5`. -/
theorem coveredP61ContextualPieceRates_of_classRates
    (d Gamma : ℕ) (hd : 2 ≤ d) (T beta A B0 : ℝ)
    (subleading : CoveredSubleadingClassRate d Gamma hd T beta A B0)
    (treeTail : CoveredTreeTailRate d Gamma hd T beta A B0)
    (error : CoveredErrorClassRate d Gamma hd T beta A B0)
    (subleadingCount : CoveredSubleadingClassCount d Gamma)
    (errorCount : CoveredErrorClassCount d Gamma) :
    CoveredP61ContextualPieceRates d Gamma hd T beta A B0 := by
  rcases Nat.eq_zero_or_pos Gamma with hG0 | hGammaPos
  · refine ⟨1, le_rfl, fun _ => 1, fun _ => one_pos, ?_⟩
    intro L p _ _ pGamma
    have := p.Gamma_positive
    omega
  have hGamma : 1 ≤ Gamma := hGammaPos
  obtain ⟨CS, hCS, LS, -, KS, -, eS, heS, rateS⟩ := subleading
  obtain ⟨CT, hCT, LT, -, KT, -, eT, heT, rateT⟩ := treeTail
  obtain ⟨CE, hCE, LE, -, KE, -, eE, heE, rateE⟩ := error
  obtain ⟨DS, hDS, MS, -, JS, -, fS, hfS, countS⟩ := subleadingCount
  obtain ⟨DE, hDE, ME, -, JE, -, fE, hfE, countE⟩ := errorCount
  obtain ⟨L1, hLS1, hLT1, hLE1, hMS1, hME1, hnum1⟩ : ∃ L1 : ℕ, LS ≤ L1 ∧ LT ≤ L1 ∧ LE ≤ L1 ∧
      MS ≤ L1 ∧ ME ≤ L1 ∧ ⌈T * (4 * (DS + DE) * (CS + CT + CE)) ^ 9⌉₊ + 1 ≤ L1 :=
    ⟨max (max (max LS LT) (max LE MS)) (max ME (⌈T * (4 * (DS + DE) * (CS + CT + CE)) ^ 9⌉₊ + 1)),
      (le_max_left LS LT).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (le_max_right LS LT).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (le_max_left LE MS).trans ((le_max_right _ _).trans (le_max_left _ _)),
      (le_max_right LE MS).trans ((le_max_right _ _).trans (le_max_left _ _)),
      (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  have numeric : ∀ L : {L : ℕ // L1 ≤ L}, ∃ e : ℝ, 0 < e ∧ ∀ epsilon : ℝ, 0 < epsilon →
      epsilon ≤ e →
      epsilon ≤ Real.exp (-1) ∧
      |Real.log epsilon| ^ (JS ⟨L.1, hMS1.trans L.2⟩ + KS ⟨L.1, hLS1.trans L.2⟩) *
          epsilon ^ (initialLinkUpsilon d / (20 * (Gamma : ℝ))) ≤ 2⁻¹ ∧
      |Real.log epsilon| ^ (JE ⟨L.1, hME1.trans L.2⟩ + KE ⟨L.1, hLE1.trans L.2⟩) *
          epsilon ^ (initialLinkUpsilon d / (20 * (Gamma : ℝ))) ≤ 2⁻¹ ∧
      |Real.log epsilon| ^ (JS ⟨L.1, hMS1.trans L.2⟩ + KS ⟨L.1, hLS1.trans L.2⟩) *
          epsilon ^ (9 * initialLinkUpsilon d / 20 - paperThetaZero d) ≤ 1 / 20 ∧
      |Real.log epsilon| ^ (JS ⟨L.1, hMS1.trans L.2⟩ + KT ⟨L.1, hLT1.trans L.2⟩) *
          epsilon ^ (9 * initialLinkUpsilon d / 20 - paperThetaZero d) ≤ 1 / 40 ∧
      |Real.log epsilon| ^ (((((10 * d) ^ 2) ^ L.1 * (1 + 20 * d) : ℕ) : ℝ) +
          (JE ⟨L.1, hME1.trans L.2⟩ + KE ⟨L.1, hLE1.trans L.2⟩)) *
          epsilon ^ (9 * initialLinkUpsilon d / 20 - paperThetaZero d) ≤
        1 / (20 * (3 + (Gamma : ℝ)) * (1 + 2 * DE)) := fun L =>
    exists_numeric_threshold d Gamma hGamma DE hDE.le
      (JS ⟨L.1, hMS1.trans L.2⟩ + KS ⟨L.1, hLS1.trans L.2⟩)
      (JE ⟨L.1, hME1.trans L.2⟩ + KE ⟨L.1, hLE1.trans L.2⟩)
      (JS ⟨L.1, hMS1.trans L.2⟩ + KT ⟨L.1, hLT1.trans L.2⟩)
      (((((10 * d) ^ 2) ^ L.1 * (1 + 20 * d) : ℕ) : ℝ) +
        (JE ⟨L.1, hME1.trans L.2⟩ + KE ⟨L.1, hLE1.trans L.2⟩))
  choose eNum heNum hNum using numeric
  refine ⟨L1, le_trans (Nat.le_add_left 1 _) hnum1, fun L =>
      min (eNum L) (min (min (eS ⟨L.1, hLS1.trans L.2⟩) (eT ⟨L.1, hLT1.trans L.2⟩))
        (min (eE ⟨L.1, hLE1.trans L.2⟩) (min (fS ⟨L.1, hMS1.trans L.2⟩)
          (fE ⟨L.1, hME1.trans L.2⟩)))),
    fun L => lt_min (heNum L) (lt_min (lt_min (heS _) (heT _))
      (lt_min (heE _) (lt_min (hfS _) (hfE _)))), ?_⟩
  intro L p compat pL pGamma small horizon two f0 finite q regular solution standing ell positive
    bounded before
  have hdim : 1 ≤ p.scaleDimension := by
    have h : p.scaleDimension = d := compat
    omega
  have hlayer : (p.layerSizeExponent : ℝ) = ((((10 * d) ^ 2) ^ L.1 * (1 + 20 * d) : ℕ) : ℝ) := by
    have h : p.scaleDimension = d := compat
    unfold Proposition325Parameters.layerSizeExponent Proposition325Parameters.maximalLayerExponent
    rw [h, pL]
  obtain ⟨hexp, ratioS, ratioE, finS, finT, finE⟩ :=
    hNum L p.epsilon p.epsilon_positive (small.trans (min_le_left _ _))
  have hL1num : T * (4 * (DS + DE) * (CS + CT + CE)) ^ 9 < (L.1 : ℝ) := by
    have h1 : T * (4 * (DS + DE) * (CS + CT + CE)) ^ 9 ≤
        (⌈T * (4 * (DS + DE) * (CS + CT + CE)) ^ 9⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : ((⌈T * (4 * (DS + DE) * (CS + CT + CE)) ^ 9⌉₊ : ℕ) : ℝ) + 1 ≤ (L.1 : ℝ) := by
      exact_mod_cast hnum1.trans L.2
    linarith
  have hT : 0 ≤ T :=
    le_trans (mul_nonneg (Nat.cast_nonneg L.1) (p.tau.2 : (0 : ℝ) < (p.tau.1 : ℝ)).le) horizon
  have hwidth : 0 ≤ T / (L.1 : ℝ) := div_nonneg hT (Nat.cast_nonneg L.1)
  obtain ⟨nS, nT, nE⟩ := nRatios_of_layers hCS.le hCT.le hCE.le hDS.le hDE.le hT hL1num
  refine ⟨?_, ?_⟩
  · exact residualPiece_of_classRate p hd two f0 finite beta ell positive bounded Gamma hGamma
      pGamma hdim (T / (L.1 : ℝ)) hwidth CE (KE ⟨L.1, hLE1.trans L.2⟩) DE
      (JE ⟨L.1, hME1.trans L.2⟩) hCE.le hDE.le
      (rateE ⟨L.1, hLE1.trans L.2⟩ p compat pL pGamma
        (small.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
        horizon two f0 finite q regular solution standing ell positive bounded before)
      (countE ⟨L.1, hME1.trans L.2⟩ p compat pL pGamma
        (small.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _))))) ell positive bounded)
      nE hexp ratioE (by rw [hlayer]; exact finE)
  · exact subleadingPiece_of_classRates p hd two f0 finite beta ell positive bounded Gamma hGamma
      hdim (T / (L.1 : ℝ)) hwidth CS (KS ⟨L.1, hLS1.trans L.2⟩) CT (KT ⟨L.1, hLT1.trans L.2⟩) DS
      (JS ⟨L.1, hMS1.trans L.2⟩) hCS.le hCT.le hDS.le
      (rateS ⟨L.1, hLS1.trans L.2⟩ p compat pL pGamma
        (small.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
        horizon two f0 finite q regular solution standing ell positive bounded before)
      (rateT ⟨L.1, hLT1.trans L.2⟩ p compat pL pGamma
        (small.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
        horizon two f0 finite q regular solution standing ell positive bounded before)
      (countS ⟨L.1, hMS1.trans L.2⟩ p compat pL pGamma
        (small.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _))))) ell positive bounded)
      nS nT ratioS finS finT

end

end Boltzmann.Main
