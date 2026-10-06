module

public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateParallel

/-!
# The per-piece numerics of the (14.28) assembly (node B5, item 4)

Locked arXiv:2408.07818v3, Section 14.3 (the sum over the gain blocks of the
per-branch bound, Proposition 9.8 with `gamma ~ beta/L` and the clock power at
the width `Delta = T/L`), Definition 1.6 (constants `C` independent of `L`;
`|log eps|` powers and the threshold depending on `L`; (1.32)).

`pieceRateNumericsStatement_holds` proves the frozen statement
`PieceRateNumericsStatement d Gamma T beta` for `1 ≤ d` and `0 < beta`.

* For `T ≤ 0` the statement is vacuous: the horizon `L tau ≤ T` is impossible.
* For `T > 0` the layer bound is `L1 = max 1 ⌈T⌉`, so the width `w = T/L` is at
  most one and `sqrt w ≤ w^{1/9}`. The constants are
  `C = max(1, mass) e^{64 G^3} A_0 (sqrt(10^5 T/beta) + 1)` (`A_0 = 4 + ` the
  ancestor constant, `G = A_0 (1 + 8 Gamma)`), `c = d + 2` and
  `K L = 7 + 4 s(L)` with `s(L) = (1 + 20d)(100 d^2)^L + 1`.
  The threshold `epsilon1 L` is the minimum of `e^{-2}`, the C/O near-event
  threshold at the width `T/L`, the tube threshold and
  `exp(-max(3, e^{32 G^3}, Gamma + 4, L/T))`.
* The gain factor `|log eps|^{(d+1) max(0, log S / log |log eps|)}` is exactly
  `S^{d+1}` (`rpow_max_log_div_eq`). Every remaining factor is absorbed into
  `|log eps|^{K(1+budget)} S^{c(1+budget)}`:
  `2 ≤ |log eps|`, `1 + 2S ≤ |log eps| S`, `e^{32 G^3} ≤ |log eps|`, and
  `max(1, L/T, n) ≤ |log eps|^{s(L)}` (`atomCount_succ_le_log_pow` and
  `L/T ≤ |log eps|`).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section14ChoiceTwoClassBolRate

open Classical MeasureTheory Kinetic
open Boltzmann.Molecule
open scoped ENNReal

noncomputable section

/-- For `lam > 1` and `S ≥ 1`, `lam^{max(0, log S / log lam)} = S`. -/
theorem rpow_max_log_div_eq {lam S : ℝ} (hlam : 1 < lam) (hS : 1 ≤ S) :
    lam ^ (max 0 (Real.log S / Real.log lam)) = S := by
  have hlog : 0 < Real.log lam := Real.log_pos hlam
  have hlogS : 0 ≤ Real.log S := Real.log_nonneg hS
  rw [max_eq_right (div_nonneg hlogS hlog.le), Real.rpow_def_of_pos (by linarith)]
  have cancel : Real.log lam * (Real.log S / Real.log lam) = Real.log S := by
    field_simp
  rw [cancel, Real.exp_log (by linarith)]

/-- The gain exponent: `lam^{(d+1) max(0, log S / log lam) + 4} = S^{d+1} lam^4`. -/
theorem gain_rpow_eq {lam S : ℝ} (d : ℕ) (hlam : 1 < lam) (hS : 1 ≤ S) :
    lam ^ (((d : ℝ) + 1) * max 0 (Real.log S / Real.log lam) + 4) = S ^ (d + 1) * lam ^ 4 := by
  have hlampos : 0 < lam := by linarith
  rw [Real.rpow_add hlampos, mul_comm ((d : ℝ) + 1), Real.rpow_mul hlampos.le,
    rpow_max_log_div_eq hlam hS]
  have hd : ((d : ℝ) + 1) = ((d + 1 : ℕ) : ℝ) := by push_cast; ring
  have h4 : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
  rw [hd, Real.rpow_natCast, h4, Real.rpow_natCast]

/-- **The real per-piece numerics.** -/
theorem pieceRate_numerics_real {d n rho card nonThree budget s : ℕ}
    {epsilon S w E1 E2 A0 B Mr : ℝ}
    (he : 0 < epsilon) (hlam : 3 ≤ |Real.log epsilon|) (hE1 : E1 ≤ |Real.log epsilon|)
    (hE1nonneg : 0 ≤ E1) (hX : max (max 1 w⁻¹) (n : ℝ) ≤ |Real.log epsilon| ^ s)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hS : 1 ≤ S) (hMr : 1 ≤ Mr) (hE2 : 0 ≤ E2) (hA0 : 0 ≤ A0)
    (hB : 0 ≤ B) (hrho : rho ≤ budget) (hcard : card ≤ budget) (hnT : nonThree ≤ budget) :
    2 ^ card * ((epsilon ^ initialLinkUpsilon d *
          |Real.log epsilon| ^ (((d : ℝ) + 1) *
            max 0 (Real.log S / Real.log |Real.log epsilon|) + 4)) ^ card *
        (Mr ^ n * ((1 + 2 * S) ^ rho * E1 ^ rho * (E2 * A0 * B * Real.sqrt w) ^ n *
          (max (max 1 w⁻¹) (n : ℝ)) ^ ((1 + 1) * ((nonThree + card : ℕ) : ℝ))))) ≤
      pieceRate d (Mr * E2 * A0 * (B + 1)) ((7 + 4 * s : ℕ) : ℝ) epsilon w (d + 2) budget n
        card S := by
  set lam := |Real.log epsilon| with hlamDef
  have hlam1 : 1 < lam := by linarith
  have hlam0 : 0 ≤ lam := by linarith
  have hlamOne : 1 ≤ lam := by linarith
  rw [gain_rpow_eq d hlam1 hS]
  set X := max (max 1 w⁻¹) (n : ℝ) with hXDef
  have hX1 : 1 ≤ X := le_trans (le_max_left _ _) (le_max_left _ _)
  have hXpow : X ^ ((1 + 1) * ((nonThree + card : ℕ) : ℝ)) = X ^ (2 * (nonThree + card)) := by
    rw [show ((1 + 1) * ((nonThree + card : ℕ) : ℝ)) = ((2 * (nonThree + card) : ℕ) : ℝ) by
      push_cast; ring, Real.rpow_natCast]
  rw [hXpow]
  unfold pieceRate
  rw [show ((7 + 4 * s : ℕ) : ℝ) * (1 + (budget : ℝ)) = (((7 + 4 * s) * (1 + budget) : ℕ) : ℝ) by
      push_cast; ring, Real.rpow_natCast,
    show epsilon ^ (initialLinkUpsilon d * (card : ℝ)) = (epsilon ^ initialLinkUpsilon d) ^ card by
      rw [Real.rpow_mul he.le, Real.rpow_natCast]]
  -- the n-th power
  have hsqrt : Real.sqrt w ≤ w ^ ((1 : ℝ) / 9) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge' hw0 hw1 (by norm_num) (by norm_num)
  have hbase : Mr * (E2 * A0 * B * Real.sqrt w) ≤ Mr * E2 * A0 * (B + 1) * w ^ ((1 : ℝ) / 9) := by
    have h1 : B * Real.sqrt w ≤ (B + 1) * w ^ ((1 : ℝ) / 9) :=
      mul_le_mul (by linarith) hsqrt (Real.sqrt_nonneg _) (by linarith)
    have h2 : 0 ≤ Mr * E2 * A0 := by positivity
    calc Mr * (E2 * A0 * B * Real.sqrt w) = (Mr * E2 * A0) * (B * Real.sqrt w) := by ring
      _ ≤ (Mr * E2 * A0) * ((B + 1) * w ^ ((1 : ℝ) / 9)) := mul_le_mul_of_nonneg_left h1 h2
      _ = Mr * E2 * A0 * (B + 1) * w ^ ((1 : ℝ) / 9) := by ring
  have hn : (Mr * (E2 * A0 * B * Real.sqrt w)) ^ n ≤
      (Mr * E2 * A0 * (B + 1) * w ^ ((1 : ℝ) / 9)) ^ n :=
    pow_le_pow_left₀ (by positivity) hbase n
  -- the log and speed powers
  have h2 : (2 : ℝ) ^ card ≤ lam ^ card := pow_le_pow_left₀ (by norm_num) (by linarith) card
  have hS3 : (1 + 2 * S) ^ rho ≤ (lam * S) ^ rho :=
    pow_le_pow_left₀ (by linarith) (by nlinarith) rho
  have hE : E1 ^ rho ≤ lam ^ rho := pow_le_pow_left₀ hE1nonneg hE1 rho
  have hXb : X ^ (2 * (nonThree + card)) ≤ (lam ^ s) ^ (2 * (nonThree + card)) :=
    pow_le_pow_left₀ (by linarith) hX _
  have expLam : card + 4 * card + rho + rho + s * (2 * (nonThree + card)) ≤
      (7 + 4 * s) * (1 + budget) := by
    have h1 : s * (2 * (nonThree + card)) ≤ s * (4 * budget) :=
      Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have expS : (d + 1) * card + rho ≤ (d + 2) * (1 + budget) := by
    have h1 : (d + 1) * card ≤ (d + 1) * budget := Nat.mul_le_mul_left _ hcard
    nlinarith
  have hmid : (2 : ℝ) ^ card * (lam ^ 4) ^ card * (S ^ (d + 1)) ^ card * (1 + 2 * S) ^ rho *
      E1 ^ rho * X ^ (2 * (nonThree + card)) ≤
      lam ^ ((7 + 4 * s) * (1 + budget)) * S ^ ((d + 2) * (1 + budget)) := by
    have hP1 : 0 ≤ (lam ^ 4) ^ card := by positivity
    have hP2 : 0 ≤ (S ^ (d + 1)) ^ card := by positivity
    calc (2 : ℝ) ^ card * (lam ^ 4) ^ card * (S ^ (d + 1)) ^ card * (1 + 2 * S) ^ rho *
          E1 ^ rho * X ^ (2 * (nonThree + card))
        ≤ lam ^ card * (lam ^ 4) ^ card * (S ^ (d + 1)) ^ card * (lam * S) ^ rho *
          lam ^ rho * (lam ^ s) ^ (2 * (nonThree + card)) := by
          gcongr
      _ = lam ^ (card + 4 * card + rho + rho + s * (2 * (nonThree + card))) *
          S ^ ((d + 1) * card + rho) := by ring
      _ ≤ lam ^ ((7 + 4 * s) * (1 + budget)) * S ^ ((d + 2) * (1 + budget)) := by
          gcongr
  have hupsilon : 0 ≤ (epsilon ^ initialLinkUpsilon d) ^ card := by positivity
  calc 2 ^ card * ((epsilon ^ initialLinkUpsilon d * (S ^ (d + 1) * lam ^ 4)) ^ card *
        (Mr ^ n * ((1 + 2 * S) ^ rho * E1 ^ rho * (E2 * A0 * B * Real.sqrt w) ^ n *
          X ^ (2 * (nonThree + card)))))
      = (epsilon ^ initialLinkUpsilon d) ^ card *
          ((2 : ℝ) ^ card * (lam ^ 4) ^ card * (S ^ (d + 1)) ^ card * (1 + 2 * S) ^ rho *
            E1 ^ rho * X ^ (2 * (nonThree + card))) *
          (Mr * (E2 * A0 * B * Real.sqrt w)) ^ n := by ring
    _ ≤ (epsilon ^ initialLinkUpsilon d) ^ card *
          (lam ^ ((7 + 4 * s) * (1 + budget)) * S ^ ((d + 2) * (1 + budget))) *
          (Mr * E2 * A0 * (B + 1) * w ^ ((1 : ℝ) / 9)) ^ n :=
        mul_le_mul (mul_le_mul_of_nonneg_left hmid hupsilon) hn (by positivity) (by positivity)
    _ = lam ^ ((7 + 4 * s) * (1 + budget)) * S ^ ((d + 2) * (1 + budget)) *
          (Mr * E2 * A0 * (B + 1) * w ^ ((1 : ℝ) / 9)) ^ n *
          (epsilon ^ initialLinkUpsilon d) ^ card := by ring

/-- **The extended per-piece numerics**, in the exact form of the conclusion of
`PieceRateNumericsStatement`. -/
theorem pieceRate_numerics_le {d n rho card nonThree budget s : ℕ}
    {epsilon S w E1 E2 A0 B : ℝ} {Mass : ℝ≥0∞} (hMass : Mass ≠ ⊤)
    (he : 0 < epsilon) (hlam : 3 ≤ |Real.log epsilon|) (hE1 : E1 ≤ |Real.log epsilon|)
    (hE1nonneg : 0 ≤ E1) (hX : max (max 1 w⁻¹) (n : ℝ) ≤ |Real.log epsilon| ^ s)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hS : 1 ≤ S) (hE2 : 0 ≤ E2) (hA0 : 0 ≤ A0) (hB : 0 ≤ B)
    (hrho : rho ≤ budget) (hcard : card ≤ budget) (hnT : nonThree ≤ budget) :
    (2 : ℝ≥0∞) ^ card *
        (ENNReal.ofReal (epsilon ^ initialLinkUpsilon d *
          |Real.log epsilon| ^ (((d : ℝ) + 1) *
            max 0 (Real.log S / Real.log |Real.log epsilon|) + 4)) ^ card *
        (max 1 Mass ^ n *
        ENNReal.ofReal ((1 + 2 * S) ^ rho * E1 ^ rho * (E2 * A0 * B * Real.sqrt w) ^ n *
          (max (max 1 w⁻¹) (n : ℝ)) ^ ((1 + 1) * ((nonThree + card : ℕ) : ℝ))))) ≤
      ENNReal.ofReal (pieceRate d ((max 1 Mass).toReal * E2 * A0 * (B + 1))
        ((7 + 4 * s : ℕ) : ℝ) epsilon w (d + 2) budget n card S) := by
  have hfin : max 1 Mass ≠ ⊤ :=
    (max_lt ENNReal.one_lt_top (lt_top_iff_ne_top.mpr hMass)).ne
  have hMr : 1 ≤ (max 1 Mass).toReal := by
    have h := ENNReal.toReal_mono hfin (le_max_left 1 Mass)
    simpa using h
  have hmax : max 1 Mass = ENNReal.ofReal (max 1 Mass).toReal := (ENNReal.ofReal_toReal hfin).symm
  set Mr := (max 1 Mass).toReal with hMrDef
  set gain := epsilon ^ initialLinkUpsilon d *
    |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 (Real.log S / Real.log |Real.log epsilon|) + 4)
    with hgainDef
  set R := (1 + 2 * S) ^ rho * E1 ^ rho * (E2 * A0 * B * Real.sqrt w) ^ n *
    (max (max 1 w⁻¹) (n : ℝ)) ^ ((1 + 1) * ((nonThree + card : ℕ) : ℝ)) with hRDef
  have hgain : 0 ≤ gain := by positivity
  have hR : 0 ≤ R := by
    have hX0 : 0 ≤ max (max 1 w⁻¹) (n : ℝ) :=
      le_trans zero_le_one (le_trans (le_max_left _ _) (le_max_left _ _))
    have : 0 ≤ (max (max 1 w⁻¹) (n : ℝ)) ^ ((1 + 1) * ((nonThree + card : ℕ) : ℝ)) :=
      Real.rpow_nonneg hX0 _
    positivity
  have hMr0 : 0 ≤ Mr := by linarith
  have hLHS : (2 : ℝ≥0∞) ^ card * (ENNReal.ofReal gain ^ card * (max 1 Mass ^ n * ENNReal.ofReal R)) =
      ENNReal.ofReal (2 ^ card * (gain ^ card * (Mr ^ n * R))) := by
    rw [hmax, ENNReal.ofReal_mul (p := (2 : ℝ) ^ card) (by positivity),
      ENNReal.ofReal_mul (p := gain ^ card) (by positivity),
      ENNReal.ofReal_mul (p := Mr ^ n) (by positivity),
      ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_pow hgain,
      ENNReal.ofReal_pow hMr0, ENNReal.ofReal_ofNat]
  rw [hLHS]
  apply ENNReal.ofReal_le_ofReal
  exact pieceRate_numerics_real he hlam hE1 hE1nonneg hX hw0 hw1 hS hMr hE2 hA0 hB hrho hcard hnT

/-- **`PieceRateNumericsStatement` holds** for `1 ≤ d` and `0 < beta`. -/
theorem pieceRateNumericsStatement_holds (d Gamma : ℕ) (hd : 1 ≤ d) (T beta : ℝ)
    (hbeta : 0 < beta) : PieceRateNumericsStatement d Gamma T beta := by
  rcases le_or_gt T 0 with hT | hT
  · refine ⟨1, one_pos, 0, 1, le_rfl, fun _ => 0, fun _ => le_rfl, fun _ => 1, fun _ => one_pos, ?_⟩
    intro L p _ _ _ _ horizon
    exfalso
    have htau : (0 : ℝ) < (p.tau.1 : ℝ) := p.tau.2
    have hL : (1 : ℝ) ≤ (L.1 : ℝ) := by exact_mod_cast L.2
    have : (0 : ℝ) < (L.1 : ℝ) * (p.tau.1 : ℝ) := mul_pos (by linarith) htau
    linarith
  have hA0 : 0 < 4 + ActualAncestorWeightSummability.ancestorWeightConstant := by
    have := ActualAncestorWeightSummability.ancestorWeightConstant_nonneg
    linarith
  have hMass : collisionLocalizationMass (beta / 8) d ≠ ⊤ :=
    collisionLocalizationMass_ne_top (by positivity)
  have hfin : max 1 (collisionLocalizationMass (beta / 8) d) ≠ ⊤ :=
    (max_lt ENNReal.one_lt_top (lt_top_iff_ne_top.mpr hMass)).ne
  have hMr : 1 ≤ (max 1 (collisionLocalizationMass (beta / 8) d)).toReal := by
    have h := ENNReal.toReal_mono hfin (le_max_left 1 (collisionLocalizationMass (beta / 8) d))
    simpa using h
  have hLpos : ∀ L : {L : ℕ // max 1 ⌈T⌉₊ ≤ L}, (0 : ℝ) < (L.1 : ℝ) := by
    intro L
    have : 1 ≤ L.1 := (le_max_left 1 ⌈T⌉₊).trans L.2
    exact_mod_cast this
  let wL : {L : ℕ // max 1 ⌈T⌉₊ ≤ L} → PositiveLayerWidth := fun L =>
    ⟨⟨T / (L.1 : ℝ), (div_pos hT (hLpos L)).le⟩, by
      rw [← NNReal.coe_pos]
      exact div_pos hT (hLpos L)⟩
  refine ⟨(max 1 (collisionLocalizationMass (beta / 8) d)).toReal *
      Real.exp (64 * ((4 + ActualAncestorWeightSummability.ancestorWeightConstant) *
        (1 + 8 * (Gamma : ℝ))) ^ 3) *
      (4 + ActualAncestorWeightSummability.ancestorWeightConstant) *
      (Real.sqrt (100000 * T / beta) + 1), by
        have := Real.exp_pos (64 * ((4 + ActualAncestorWeightSummability.ancestorWeightConstant) *
          (1 + 8 * (Gamma : ℝ))) ^ 3)
        have := Real.sqrt_nonneg (100000 * T / beta)
        positivity,
    d + 2, max 1 ⌈T⌉₊, le_max_left _ _,
    fun L => ((7 + 4 * ((1 + 20 * d) * (100 * d ^ 2) ^ L.1 + 1) : ℕ) : ℝ),
    fun _ => Nat.cast_nonneg _,
    fun L => min (min (Real.exp (-2))
        (Real.exp (-(max (ActualCompositeWeakEventGain.thresholdCoefficient d (wL L))
          (ActualOCompositeWeakEventGain.thresholdCoefficient d (wL L))))))
      (min (Section92ActualThirtyThreeATubeVolume.tubeThreshold d T)
        (Real.exp (-(max (max 3 (Real.exp (32 * ((4 + ActualAncestorWeightSummability.ancestorWeightConstant) *
          (1 + 8 * (Gamma : ℝ))) ^ 3))) (max ((Gamma : ℝ) + 4) ((L.1 : ℝ) / T)))))),
    fun L => lt_min (lt_min (Real.exp_pos _) (Real.exp_pos _))
      (lt_min (by unfold Section92ActualThirtyThreeATubeVolume.tubeThreshold; exact Real.exp_pos _)
        (Real.exp_pos _)), ?_⟩
  intro L p compat pL pGamma small horizon width hwidth
  have hL := hLpos L
  have hwidthEq : width = wL L := by
    apply Subtype.ext
    apply NNReal.eq
    exact hwidth
  have he : 0 < p.epsilon := p.epsilon_positive
  have he1 : p.epsilon < 1 := p.epsilon_lt_one
  have small2 : p.epsilon ≤ Real.exp (-2) := small.trans ((min_le_left _ _).trans (min_le_left _ _))
  have smallX : p.epsilon ≤ Real.exp (-(max (max 3 (Real.exp (32 *
      ((4 + ActualAncestorWeightSummability.ancestorWeightConstant) * (1 + 8 * (Gamma : ℝ))) ^ 3)))
      (max ((Gamma : ℝ) + 4) ((L.1 : ℝ) / T)))) :=
    small.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hXlog := log_ge_of_le_exp he he1 smallX
  refine ⟨⟨lt_of_le_of_lt small2 (Real.exp_lt_exp.mpr (by norm_num)), ?_,
    small.trans ((min_le_right _ _).trans (min_le_left _ _))⟩, ?_⟩
  · rw [hwidthEq]
    exact small.trans ((min_le_left _ _).trans (min_le_right _ _))
  intro ell positive bounded n hn rho card nonThree budget hrho hcard hnT S hS
  have hlam3 : 3 ≤ |Real.log p.epsilon| := (le_max_left _ _).trans ((le_max_left _ _).trans hXlog)
  have hE1 : Real.exp (32 * ((4 + ActualAncestorWeightSummability.ancestorWeightConstant) *
      (1 + 8 * (Gamma : ℝ))) ^ 3) ≤ |Real.log p.epsilon| :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hXlog)
  have hGam : (p.Gamma : ℝ) + 4 ≤ |Real.log p.epsilon| := by
    rw [pGamma]
    exact (le_max_left _ _).trans ((le_max_right _ _).trans hXlog)
  have hLT : (L.1 : ℝ) / T ≤ |Real.log p.epsilon| :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hXlog)
  have hn1 := atomCount_succ_le_log_pow p hd compat positive bounded hn hGam
  rw [pL] at hn1
  have hw0 : 0 ≤ T / (L.1 : ℝ) := (div_pos hT hL).le
  have hw1 : T / (L.1 : ℝ) ≤ 1 := by
    rw [div_le_one hL]
    have h1 : T ≤ (⌈T⌉₊ : ℝ) := Nat.le_ceil T
    have h2 : ((⌈T⌉₊ : ℕ) : ℝ) ≤ (L.1 : ℝ) := by
      exact_mod_cast (le_max_right 1 ⌈T⌉₊).trans L.2
    linarith
  have hXmax : max (max 1 ((T / (L.1 : ℝ))⁻¹)) (n : ℝ) ≤
      |Real.log p.epsilon| ^ ((1 + 20 * d) * (100 * d ^ 2) ^ L.1 + 1) := by
    have hlamOne : 1 ≤ |Real.log p.epsilon| := by linarith
    have hpow1 : |Real.log p.epsilon| ≤ |Real.log p.epsilon| ^ ((1 + 20 * d) * (100 * d ^ 2) ^ L.1 + 1) :=
      le_self_pow₀ hlamOne (by omega)
    refine max_le (max_le (one_le_pow₀ hlamOne) ?_) ?_
    · rw [inv_div]
      linarith
    · linarith
  exact pieceRate_numerics_le hMass he hlam3 hE1 (Real.exp_pos _).le hXmax hw0 hw1 hS
    (Real.exp_pos _).le hA0.le (Real.sqrt_nonneg _) hrho hcard hnT

end

end Boltzmann.Estimates.Section14ChoiceTwoClassBolRate
