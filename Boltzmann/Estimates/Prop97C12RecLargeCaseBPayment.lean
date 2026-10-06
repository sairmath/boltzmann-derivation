module

public import Boltzmann.Estimates.Prop97C12RecLargeChoiceTwoPayment
public import Boltzmann.Molecule.Cutting.Proposition1211

/-!
# The Case B payment by the common constants (cc, P12.11)

Locked arXiv:2408.07818v3, proof of Proposition 12.11, second case (printed
pp. 141-142, (12.18)-(12.22)), with the exceptional `{33A}` pairs of
Reduction 1 paid by Proposition 12.5 (printed pp. 132-135, (12.10)).

Let `n = N_ζ` be the marked component count of the maximal thin layer `ζ`,
`n ≥ C5^{-depth} R_{ℓ1}` with `depth + 1 ≤ L(Γ+2)` (`ζ` lies strictly below
another admissible thin layer, `caseB_depth_le`).  With the common constants
already chosen before `ε`:

* `caseB_jOne_three_way`: Choices 1, 2 and 3 on `J_1`
  (`(υ/2)X`, `(υ/2)(Y − r) − d r`, `(υ/2)(B − 2(X + ΓY)) − d X`, `r ≤ X`) give
  `υ²/(2(1+2Γ)(3υ+2d)) · B` up to the common complement debit;
* `caseB_rates`: the rate `c = υ²/(256(Γ+1)(υ+d)L)` is below the rates of all
  three kinds of leaves;
* `caseB_common`: `d · (2|H| + 3σ + 2(Γ+1)U) ≤ c/2 · n`,
  `ρ / C13 < c/2 · n` and `d C5⁻¹ ≤ υ/64`;
* `c12_nineFiftyOne_of_score`: (9.51) from `ρ/C13 ≤ υ/2 · #good − d · #bad`.

Nonclaims: scalar and order facts only; no word, leaf or count.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

noncomputable section

namespace C12ChoiceTwo

/-- **Choices 1, 2 and 3 on `J_1`** (12.10) with the common complement debit. -/
theorem caseB_jOne_three_way (u d g B X Y r S g13 g2 : ℝ) (uPos : 0 < u) (dNonneg : 0 ≤ d)
    (gNonneg : 0 ≤ g) (xNonneg : 0 ≤ X) (rLe : r ≤ X)
    (one : u / 2 * X - d * S ≤ g13)
    (three : u / 2 * (B - 2 * (X + g * Y)) - d * X - d * S ≤ g13)
    (two : u / 2 * (Y - r) - d * r - d * S ≤ g2) :
    u ^ 2 / (2 * (1 + 2 * g) * (3 * u + 2 * d)) * B - d * S ≤ max g13 g2 := by
  set M := max g13 g2 + d * S with hM
  have first : u / 2 * X ≤ M := by
    have := le_max_left g13 g2
    linarith only [this, one]
  have third : u / 2 * B - u * X - u * g * Y - d * X ≤ M := by
    have := le_max_left g13 g2
    linarith only [this, three]
  have second : u / 2 * Y - (u / 2 + d) * X ≤ M := by
    have := le_max_right g13 g2
    have rCost : (u / 2 + d) * r ≤ (u / 2 + d) * X :=
      mul_le_mul_of_nonneg_left rLe (by positivity)
    linarith only [this, two, rCost]
  have MNonneg : 0 ≤ M := le_trans (by positivity) first
  -- `u/2 B ≤ (1 + 2g) M + K X` with `K = u + d + g (u + 2d)`.
  have combined : u / 2 * B ≤ (1 + 2 * g) * M + (u + d + g * (u + 2 * d)) * X := by
    have scaled := mul_le_mul_of_nonneg_left second (by positivity : (0 : ℝ) ≤ 2 * g)
    nlinarith only [third, scaled]
  have KNonneg : 0 ≤ u + d + g * (u + 2 * d) := by positivity
  have uX : u * X ≤ 2 * M := by linarith only [first]
  have KX : (u + d + g * (u + 2 * d)) * (u * X) ≤ (u + d + g * (u + 2 * d)) * (2 * M) :=
    mul_le_mul_of_nonneg_left uX KNonneg
  have scaledB := mul_le_mul_of_nonneg_left combined uPos.le
  have cleared : u ^ 2 * B ≤ 2 * ((1 + 2 * g) * (3 * u + 2 * d)) * M := by
    have spare : (3 * u + 2 * d + 4 * g * u + 4 * g * d) * M ≤
        ((1 + 2 * g) * (3 * u + 2 * d)) * M := by
      apply mul_le_mul_of_nonneg_right _ MNonneg
      nlinarith only [gNonneg, uPos, mul_nonneg gNonneg uPos.le]
    nlinarith only [scaledB, KX, spare]
  have denominator : 0 < 2 * (1 + 2 * g) * (3 * u + 2 * d) := by positivity
  have bound : u ^ 2 / (2 * (1 + 2 * g) * (3 * u + 2 * d)) * B ≤ M := by
    rw [div_mul_eq_mul_div, div_le_iff₀ denominator]
    linarith only [cleared]
  linarith only [bound]

/-- **The rates of the three kinds of leaves** dominate the common rate. -/
theorem caseB_rates (d L Gamma : ℕ) (positiveLayers : 0 < L) :
    let u := upsilon d
    let c := u ^ 2 / (256 * ((Gamma : ℝ) + 1) * (u + (d : ℝ)) * (L : ℝ))
    0 < c ∧ c ≤ u / 32 ∧
      c ≤ u ^ 2 / (2 * (1 + 2 * (Gamma : ℝ)) * (3 * u + 2 * (d : ℝ))) / 16 ∧
      c ≤ u ^ 2 / (8 * (u * ((Gamma : ℝ) + 1) + (d : ℝ)) * (L : ℝ)) / 16 := by
  intro u c
  have uPos : 0 < u := upsilon_pos d
  have uLt : u < 1 := upsilon_lt_one d
  have dNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have gNonneg : (0 : ℝ) ≤ Gamma := Nat.cast_nonneg _
  have LOne : (1 : ℝ) ≤ L := by exact_mod_cast positiveLayers
  have X : 0 < 256 * ((Gamma : ℝ) + 1) * (u + (d : ℝ)) * (L : ℝ) := by positivity
  have squareNonneg : 0 ≤ u ^ 2 := by positivity
  refine ⟨div_pos (by positivity) X, ?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ X (by norm_num)]
    have big : 32 * u ≤ 256 * ((Gamma : ℝ) + 1) * (u + (d : ℝ)) * (L : ℝ) := by
      have step1 : u ≤ (u + (d : ℝ)) := by linarith
      have step2 : (u + (d : ℝ)) ≤ ((Gamma : ℝ) + 1) * (u + (d : ℝ)) := by nlinarith
      have step3 : ((Gamma : ℝ) + 1) * (u + (d : ℝ)) ≤
          ((Gamma : ℝ) + 1) * (u + (d : ℝ)) * (L : ℝ) := by
        have : 0 ≤ ((Gamma : ℝ) + 1) * (u + (d : ℝ)) := by positivity
        nlinarith
      nlinarith
    nlinarith
  · rw [div_div]
    apply div_le_div_of_nonneg_left squareNonneg (by positivity)
    have one : 1 + 2 * (Gamma : ℝ) ≤ 2 * ((Gamma : ℝ) + 1) := by linarith
    have three : 3 * u + 2 * (d : ℝ) ≤ 3 * (u + (d : ℝ)) := by linarith
    have product : (1 + 2 * (Gamma : ℝ)) * (3 * u + 2 * (d : ℝ)) ≤
        (2 * ((Gamma : ℝ) + 1)) * (3 * (u + (d : ℝ))) :=
      mul_le_mul one three (by positivity) (by positivity)
    have stretch : 192 * (((Gamma : ℝ) + 1) * (u + (d : ℝ))) ≤
        256 * (((Gamma : ℝ) + 1) * (u + (d : ℝ))) * (L : ℝ) := by
      have : 0 ≤ ((Gamma : ℝ) + 1) * (u + (d : ℝ)) := by positivity
      nlinarith
    nlinarith
  · rw [div_div]
    apply div_le_div_of_nonneg_left squareNonneg (by positivity)
    have h : u * ((Gamma : ℝ) + 1) + (d : ℝ) ≤ 2 * (((Gamma : ℝ) + 1) * (u + (d : ℝ))) := by
      nlinarith
    have LNonneg : (0 : ℝ) ≤ L := by linarith
    have scaled := mul_le_mul_of_nonneg_right h LNonneg
    nlinarith

/-- **A thin layer strictly below an admissible one has depth below the
number of admissible thin layers.** -/
theorem caseB_depth_le (bounds : LayerBounds) (L Gamma : ℕ)
    (lowest : bounds.ellLo = 1) (highest : bounds.ellHi ≤ L)
    (lo : AtomLayer bounds) (thin plus : ThinLayer bounds)
    (below : thin.Lt plus) (plusAdmissible : plus.index < Gamma + 2) :
    p1211ThinDepth bounds Gamma ⟨lo, 0⟩ thin + 1 ≤ L * (Gamma + 2) := by
  classical
  have layerCount : Fintype.card (AtomLayer bounds) ≤ L := by
    rw [LayerBounds.card_atomLayer, lowest]
    have nonempty := bounds.nonempty
    omega
  have total : (layerSelectionAdmissibleThin bounds Gamma).card ≤ L * (Gamma + 2) := by
    unfold layerSelectionAdmissibleThin
    calc
      _ ≤ ∑ layer : AtomLayer bounds,
          ((Finset.range (Gamma + 2)).image (fun k => ThinLayer.mk layer k)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _layer : AtomLayer bounds, (Gamma + 2) := by
        apply Finset.sum_le_sum
        intro layer _
        exact (Finset.card_image_le (s := Finset.range (Gamma + 2))
          (f := fun k => (⟨layer, k⟩ : ThinLayer bounds))).trans (by rw [Finset.card_range])
      _ = Fintype.card (AtomLayer bounds) * (Gamma + 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Nat.cast_id]
      _ ≤ _ := Nat.mul_le_mul_right _ layerCount
  have botAdmissible : (⟨lo, 0⟩ : ThinLayer bounds) ∈
      layerSelectionAdmissibleThin bounds Gamma :=
    (layerSelection_mem_admissibleThin bounds Gamma _).mpr (by
      change 0 < Gamma + 2
      omega)
  have botCount : 1 ≤ layerSelectionThinCount bounds Gamma ⟨lo, 0⟩ := by
    apply Finset.one_le_card.mpr
    exact ⟨⟨lo, 0⟩, Finset.mem_filter.mpr ⟨botAdmissible, ThinLayer.le_refl _⟩⟩
  have plusMember : plus ∈ layerSelectionAdmissibleThin bounds Gamma :=
    (layerSelection_mem_admissibleThin bounds Gamma plus).mpr plusAdmissible
  have strict : layerSelectionThinCount bounds Gamma thin <
      layerSelectionThinCount bounds Gamma plus := by
    unfold layerSelectionThinCount
    apply Finset.card_lt_card
    refine ⟨?_, ?_⟩
    · intro xi member
      obtain ⟨admissible, le⟩ := Finset.mem_filter.mp member
      exact Finset.mem_filter.mpr ⟨admissible, ThinLayer.le_trans le (ThinLayer.le_of_lt below)⟩
    · intro inside
      have plusIn : plus ∈ (layerSelectionAdmissibleThin bounds Gamma).filter
          (fun xi => xi.Le plus) :=
        Finset.mem_filter.mpr ⟨plusMember, ThinLayer.le_refl _⟩
      have plusLe := (Finset.mem_filter.mp (inside plusIn)).2
      exact ((ThinLayer.not_lt_iff_le thin plus).mpr plusLe) below
  have plusCount : layerSelectionThinCount bounds Gamma plus ≤
      (layerSelectionAdmissibleThin bounds Gamma).card := Finset.card_filter_le _ _
  unfold p1211ThinDepth
  omega

/-- `fiveDebt` cleared: `10240 (d + υ/2)(Γ+1) L ≤ υ C5`. -/
theorem caseB_rate (d L Gamma : ℕ) (positiveLayers : 0 < L) (five : ℝ)
    (fiveDebt : 8 * ((d : ℝ) + upsilon d / 2) ≤
      (upsilon d ^ 2 / (8 * (upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ))) / (160 * (L : ℝ))) * five) :
    10240 * ((d : ℝ) + upsilon d / 2) * ((Gamma : ℝ) + 1) * (L : ℝ) ≤ upsilon d * five := by
  have uPos : 0 < upsilon d := upsilon_pos d
  have dNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have gNonneg : (0 : ℝ) ≤ Gamma := Nat.cast_nonneg _
  have LPos : (0 : ℝ) < L := by exact_mod_cast positiveLayers
  have hPos : 0 < 8 * (upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ)) := by positivity
  have ePos : 0 < 160 * (L : ℝ) := by positivity
  have cleared : 8 * ((d : ℝ) + upsilon d / 2) *
      (8 * (upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ)) * (160 * (L : ℝ))) ≤ upsilon d ^ 2 * five := by
    have debt := fiveDebt
    rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (mul_pos hPos ePos)] at debt
    exact debt
  have hge : 8 * (upsilon d * ((Gamma : ℝ) + 1)) * (160 * (L : ℝ)) ≤
      8 * (upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ)) * (160 * (L : ℝ)) := by
    apply mul_le_mul_of_nonneg_right _ ePos.le
    linarith
  have scaled : (10240 * ((d : ℝ) + upsilon d / 2) * ((Gamma : ℝ) + 1) * (L : ℝ)) * upsilon d ≤
      (upsilon d * five) * upsilon d := by
    calc
      _ = 8 * ((d : ℝ) + upsilon d / 2) * (8 * (upsilon d * ((Gamma : ℝ) + 1)) * (160 * (L : ℝ))) := by
        ring
      _ ≤ 8 * ((d : ℝ) + upsilon d / 2) *
          (8 * (upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ)) * (160 * (L : ℝ))) :=
        mul_le_mul_of_nonneg_left hge (by positivity)
      _ ≤ upsilon d ^ 2 * five := cleared
      _ = (upsilon d * five) * upsilon d := by ring
  exact le_of_mul_le_mul_right scaled uPos

/-- The common capacity `40 C10 C6^L C5^{2A+1} ≤ C12` and `10 C5^{A+1} ≤ C6`,
`A = L(Γ+2)`. -/
theorem caseB_capacity (L Gamma : ℕ) (K : LayerSelectionConstants) (cEight : ℝ)
    (eightTwo : 2 ≤ cEight)
    (sixGrowth : 10 * K.cFive ^ (L * (Gamma + 2) + 1) + 1 ≤ K.cSix)
    (sevenGrowth : 2 * K.cSix ^ (Gamma + 1) * K.cFive ^ (L * (Gamma + 2) + 1) ≤ K.cSeven)
    (scale : 4 * K.cSeven ^ L * K.cSix ^ (Gamma + 1) * K.cFive ^ (L * (Gamma + 2)) ≤ cEight)
    (tenPower : K.cTen = (cEight ^ 100) ^ 100)
    (twelvePower : K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100) :
    40 * (K.cTen * K.cSix ^ L) * K.cFive ^ (2 * (L * (Gamma + 2)) + 1) ≤ K.cTwelve ∧
      10 * K.cFive ^ (L * (Gamma + 2) + 1) ≤ K.cSix := by
  let A := L * (Gamma + 2)
  have fiveOne : 1 ≤ K.cFive := K.one_le_cFive
  have fivePositive : 0 < K.cFive := zero_lt_one.trans_le fiveOne
  have sixPositive : 0 < K.cSix := zero_lt_one.trans_le K.one_le_cSix
  have tenPositive : 0 < K.cTen := zero_lt_one.trans_le K.one_le_cTen
  have eightOne : 1 ≤ cEight := by linarith
  have sixSeven : K.cSix ≤ K.cSeven := by
    have sixPower : K.cSix ≤ K.cSix ^ (Gamma + 1) := le_self_pow₀ K.one_le_cSix (by omega)
    have product : K.cSix ^ (Gamma + 1) ≤ K.cSix ^ (Gamma + 1) * K.cFive ^ (A + 1) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ fiveOne : 1 ≤ K.cFive ^ (A + 1))
        (pow_nonneg sixPositive.le (Gamma + 1))
    have doubled : K.cSix ^ (Gamma + 1) * K.cFive ^ (A + 1) ≤
        2 * K.cSix ^ (Gamma + 1) * K.cFive ^ (A + 1) := by
      have positive := mul_nonneg (pow_nonneg sixPositive.le (Gamma + 1))
        (pow_nonneg fivePositive.le (A + 1))
      nlinarith only [positive]
    exact sixPower.trans (product.trans (doubled.trans sevenGrowth))
  have sixFive : 10 * K.cFive ^ (A + 1) ≤ K.cSix := by linarith only [sixGrowth]
  have sevenPositive : 0 < K.cSeven := sixPositive.trans_le sixSeven
  have eightLower : 40 * K.cSix ^ L * K.cFive ^ (2 * A + 1) ≤ cEight := by
    have sevenPower : K.cSix ^ L ≤ K.cSeven ^ L := pow_le_pow_left₀ sixPositive.le sixSeven L
    have sixGamma : K.cSix ≤ K.cSix ^ (Gamma + 1) := le_self_pow₀ K.one_le_cSix (by omega)
    have split : K.cFive ^ (2 * A + 1) = K.cFive ^ (A + 1) * K.cFive ^ A := by
      rw [← pow_add]
      congr 1
      omega
    calc
      40 * K.cSix ^ L * K.cFive ^ (2 * A + 1) =
          4 * K.cSix ^ L * (10 * K.cFive ^ (A + 1)) * K.cFive ^ A := by rw [split]; ring
      _ ≤ 4 * K.cSix ^ L * K.cSix * K.cFive ^ A := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg fivePositive.le A)
        exact mul_le_mul_of_nonneg_left sixFive
          (mul_nonneg (by norm_num) (pow_nonneg sixPositive.le L))
      _ ≤ 4 * K.cSeven ^ L * K.cSix ^ (Gamma + 1) * K.cFive ^ A := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg fivePositive.le A)
        exact mul_le_mul (mul_le_mul_of_nonneg_left sevenPower (by norm_num)) sixGamma
          sixPositive.le (mul_nonneg (by norm_num) (pow_nonneg sevenPositive.le L))
      _ ≤ cEight := scale
  have tenEight : cEight ≤ K.cTen := by
    rw [tenPower]
    exact (le_self_pow₀ eightOne (by norm_num : (100 : ℕ) ≠ 0)).trans
      (le_self_pow₀ (one_le_pow₀ eightOne) (by norm_num : (100 : ℕ) ≠ 0))
  have twelveTen : K.cTen * K.cTen ≤ K.cTwelve := by
    rw [twelvePower, ← tenPower]
    calc
      K.cTen * K.cTen = K.cTen ^ 2 := by ring
      _ ≤ K.cTen ^ 100 := pow_le_pow_right₀ K.one_le_cTen (by norm_num)
      _ ≤ (K.cTen ^ 100) ^ 100 := le_self_pow₀ (one_le_pow₀ K.one_le_cTen) (by norm_num)
  refine ⟨?_, sixFive⟩
  calc
    40 * (K.cTen * K.cSix ^ L) * K.cFive ^ (2 * A + 1) =
        K.cTen * (40 * K.cSix ^ L * K.cFive ^ (2 * A + 1)) := by ring
    _ ≤ K.cTen * K.cTen :=
      mul_le_mul_of_nonneg_left (eightLower.trans tenEight) tenPositive.le
    _ ≤ K.cTwelve := twelveTen

/-- The prefix, upper-rank and root costs against `C5²`: with `r ≤ P n`,
`10 P C5² ≤ C6`, `40 H C5² < n` and `σ, U ≤ L C6⁻¹ r`,
`C5² (2H + 3σ + 2(Γ+1)U) ≤ (Γ+3) L n / 5`. -/
theorem caseB_cost_five (five six r n P H sigma upper g Lr : ℝ) (sixPositive : 0 < six)
    (PPos : 0 < P) (rPos : 0 < r) (nPos : 0 < n) (rUpper : r ≤ P * n)
    (sixLower : 10 * (P * five ^ 2) ≤ six) (rootN : H * 40 * five ^ 2 < n)
    (HNonneg : 0 ≤ H) (gNonneg : 0 ≤ g) (LOne : 1 ≤ Lr)
    (sigmaBound : sigma ≤ Lr * (six⁻¹ * r)) (upperBound : upper ≤ Lr * (six⁻¹ * r)) :
    five ^ 2 * (2 * H + 3 * sigma + 2 * (g + 1) * upper) ≤ (g + 3) * Lr * n / 5 := by
  have sixN : 10 * five ^ 2 * (six⁻¹ * r) ≤ n := by
    have : (10 * five ^ 2 * (six⁻¹ * r)) * P ≤ n * P := by
      calc
        (10 * five ^ 2 * (six⁻¹ * r)) * P = (10 * (P * five ^ 2)) * six⁻¹ * r := by ring
        _ ≤ six * six⁻¹ * r := by
          apply mul_le_mul_of_nonneg_right _ rPos.le
          exact mul_le_mul_of_nonneg_right sixLower (inv_nonneg.mpr sixPositive.le)
        _ = r := by rw [mul_inv_cancel₀ sixPositive.ne', one_mul]
        _ ≤ P * n := rUpper
        _ = n * P := by ring
    exact le_of_mul_le_mul_right this PPos
  have fiveNonneg : 0 ≤ 10 * five ^ 2 := by positivity
  have sigmaN : 10 * five ^ 2 * sigma ≤ Lr * n := by
    have weighted := mul_le_mul_of_nonneg_left sigmaBound fiveNonneg
    have reorder : 10 * five ^ 2 * (Lr * (six⁻¹ * r)) = Lr * (10 * five ^ 2 * (six⁻¹ * r)) := by
      ring
    have LNonneg : 0 ≤ Lr := by linarith
    have final := mul_le_mul_of_nonneg_left sixN LNonneg
    linarith only [weighted, reorder, final]
  have upperN : 10 * five ^ 2 * upper ≤ Lr * n := by
    have weighted := mul_le_mul_of_nonneg_left upperBound fiveNonneg
    have reorder : 10 * five ^ 2 * (Lr * (six⁻¹ * r)) = Lr * (10 * five ^ 2 * (six⁻¹ * r)) := by
      ring
    have LNonneg : 0 ≤ Lr := by linarith
    have final := mul_le_mul_of_nonneg_left sixN LNonneg
    linarith only [weighted, reorder, final]
  have gammaUpper := mul_le_mul_of_nonneg_left upperN (by positivity : (0 : ℝ) ≤ 2 * (g + 1))
  have Ln : n ≤ Lr * n := le_mul_of_one_le_left nPos.le LOne
  have gLn : 0 ≤ g * (Lr * n) := mul_nonneg gNonneg (by positivity)
  nlinarith only [rootN, sigmaN, gammaUpper, Ln, gLn, HNonneg]

/-- **The common Case B payment.**  The marked count `n ≥ C5^{-depth} R_{ℓ1}`
with `depth + 1 ≤ L(Γ+2)` pays the root, prefix and upper-rank costs and the
target with the common rate. -/
theorem caseB_common (source : InitialGainMolecule) (d L Gamma : ℕ) (positiveLayers : 0 < L)
    (K : LayerSelectionConstants) (cEight : ℝ) (constants : CombinationConstants)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ L)
    (eightTwo : 2 ≤ cEight)
    (sixGrowth : 10 * K.cFive ^ (L * (Gamma + 2) + 1) + 1 ≤ K.cSix)
    (sevenGrowth : 2 * K.cSix ^ (Gamma + 1) * K.cFive ^ (L * (Gamma + 2) + 1) ≤ K.cSeven)
    (scale : 4 * K.cSeven ^ L * K.cSix ^ (Gamma + 1) * K.cFive ^ (L * (Gamma + 2)) ≤ cEight)
    (tenPower : K.cTen = (cEight ^ 100) ^ 100)
    (twelvePower : K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100)
    (fiveDebt : 8 * ((d : ℝ) + upsilon d / 2) ≤
      (upsilon d ^ 2 / (8 * (upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ))) / (160 * (L : ℝ))) * K.cFive)
    (rootPayment : 9 * K.cTwelve ≤ constants.cTwelve)
    (largeRootGain : 34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve ≤ constants.cThirteen)
    (gainSmall : source.gain.ends.card < 8 * source.molecule.definition71Rho)
    (rootSmall : (source.molecule.data.layers.rootLineNumber : ℝ) <
      constants.cTwelve⁻¹ * (source.definition71Rho : ℝ))
    (one : AtomLayer source.molecule.data.layers.bounds)
    (oneLower : K.cSix⁻¹ ^ one.val * (K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ)) <
      layerR source one)
    (n : ℝ) (depth : ℕ) (depthLe : depth + 1 ≤ L * (Gamma + 2))
    (nLower : K.cFive⁻¹ ^ depth * layerR source one ≤ n)
    (sigma upper : ℕ)
    (sigmaBound : (sigma : ℝ) ≤ (L : ℝ) * (K.cSix⁻¹ * layerR source one))
    (upperBound : (upper : ℝ) ≤ (L : ℝ) * (K.cSix⁻¹ * layerR source one)) :
    0 < n ∧ (d : ℝ) * K.cFive⁻¹ ≤ upsilon d / 64 ∧
      (d : ℝ) * (2 * (source.molecule.data.layers.rootLineNumber : ℝ) + 3 * (sigma : ℝ) +
          2 * ((Gamma : ℝ) + 1) * (upper : ℝ)) ≤
        upsilon d ^ 2 / (256 * ((Gamma : ℝ) + 1) * (upsilon d + (d : ℝ)) * (L : ℝ)) / 2 * n ∧
      (source.definition71Rho : ℝ) / constants.cThirteen <
        upsilon d ^ 2 / (256 * ((Gamma : ℝ) + 1) * (upsilon d + (d : ℝ)) * (L : ℝ)) / 2 * n := by
  have uPos : 0 < upsilon d := upsilon_pos d
  have dNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have gNonneg : (0 : ℝ) ≤ Gamma := Nat.cast_nonneg _
  have LOne : (1 : ℝ) ≤ L := by exact_mod_cast positiveLayers
  have LPos : (0 : ℝ) < L := by linarith
  have fiveOne : 1 ≤ K.cFive := K.one_le_cFive
  have fivePositive : 0 < K.cFive := zero_lt_one.trans_le fiveOne
  have sixPositive : 0 < K.cSix := zero_lt_one.trans_le K.one_le_cSix
  have tenPositive : 0 < K.cTen := zero_lt_one.trans_le K.one_le_cTen
  have thirteenPositive : 0 < constants.cThirteen := constants.cThirteen_pos
  have twelvePositive : 0 < constants.cTwelve := constants.cTwelve_pos
  have rate := caseB_rate d L Gamma positiveLayers K.cFive fiveDebt
  obtain ⟨capacity, sixFive⟩ := caseB_capacity L Gamma K cEight eightTwo sixGrowth sevenGrowth
    scale tenPower twelvePower
  -- The original `ρ` facts.
  have rhoNine : (source.definition71Rho : ℝ) < 9 * (source.molecule.definition71Rho : ℝ) := by
    have natural : source.definition71Rho < 9 * source.molecule.definition71Rho := by
      rw [source.definition71Rho_eq]
      omega
    exact_mod_cast natural
  have rPos : 0 < layerR source one := by
    have positive : 0 < K.cSix⁻¹ ^ one.val * (K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ)) := by
      have natural : 0 < source.molecule.definition71Rho := by omega
      have rhoPositive : (0 : ℝ) < (source.molecule.definition71Rho : ℝ) := by exact_mod_cast natural
      have := inv_pos.mpr sixPositive
      have := inv_pos.mpr tenPositive
      positivity
    exact positive.trans oneLower
  have lowerWeighted := mul_lt_mul_of_pos_left oneLower
    (mul_pos tenPositive (pow_pos sixPositive one.val))
  rw [scale_cancel K.cSix K.cTen _ one.val sixPositive tenPositive] at lowerWeighted
  have oneLeL : one.val ≤ L := (AtomLayer.le_upper one).trans highest
  have onePower := pow_le_pow_right₀ K.one_le_cSix oneLeL
  have factorPositive : 0 < K.cTen * K.cSix ^ L := mul_pos tenPositive (pow_pos sixPositive L)
  have factorPaid : K.cTen * K.cSix ^ one.val * layerR source one ≤
      (K.cTen * K.cSix ^ L) * layerR source one :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left onePower tenPositive.le) rPos.le
  have rhoToR : (source.molecule.definition71Rho : ℝ) < (K.cTen * K.cSix ^ L) * layerR source one :=
    lowerWeighted.trans_le factorPaid
  -- `r ≤ P n`, `n > 0`, `P C5² ≤ C5^{A+1} ≤ C5^{2A+1}`.
  have PPos : 0 < K.cFive ^ depth := pow_pos fivePositive depth
  have rUpper : layerR source one ≤ K.cFive ^ depth * n := by
    have weighted := mul_le_mul_of_nonneg_left nLower PPos.le
    have cancel : K.cFive ^ depth * (K.cFive⁻¹ ^ depth * layerR source one) = layerR source one := by
      rw [inv_pow, ← mul_assoc, mul_inv_cancel₀ PPos.ne', one_mul]
    linarith only [weighted, cancel]
  have nPos : 0 < n := by
    have positive : 0 < K.cFive⁻¹ ^ depth * layerR source one :=
      mul_pos (pow_pos (inv_pos.mpr fivePositive) depth) rPos
    exact positive.trans_le nLower
  have PSquare : K.cFive ^ depth * K.cFive ^ 2 ≤ K.cFive ^ (L * (Gamma + 2) + 1) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ fiveOne (by omega)
  have PSquareTop : K.cFive ^ depth * K.cFive ^ 2 ≤ K.cFive ^ (2 * (L * (Gamma + 2)) + 1) :=
    PSquare.trans (pow_le_pow_right₀ fiveOne (by omega))
  -- The root cost: `40 H C5² < n`.
  have HNonneg : (0 : ℝ) ≤ (source.molecule.data.layers.rootLineNumber : ℝ) := Nat.cast_nonneg _
  have rootProduct : (source.molecule.data.layers.rootLineNumber : ℝ) * constants.cTwelve <
      (source.definition71Rho : ℝ) := by
    have scaled := mul_lt_mul_of_pos_right rootSmall twelvePositive
    have cancel : constants.cTwelve⁻¹ * (source.definition71Rho : ℝ) * constants.cTwelve =
        (source.definition71Rho : ℝ) := by field_simp
    rwa [cancel] at scaled
  have rootSelected := mul_le_mul_of_nonneg_left rootPayment HNonneg
  have rootBare : (source.molecule.data.layers.rootLineNumber : ℝ) * K.cTwelve <
      (source.molecule.definition71Rho : ℝ) := by
    linarith only [rootProduct, rootSelected, rhoNine]
  have rootTop : (source.molecule.data.layers.rootLineNumber : ℝ) * 40 *
      K.cFive ^ (2 * (L * (Gamma + 2)) + 1) < K.cFive ^ depth * n := by
    have capacityPaid := mul_le_mul_of_nonneg_left capacity HNonneg
    have chain := capacityPaid.trans_lt (rootBare.trans (rhoToR.trans_le
      (mul_le_mul_of_nonneg_left rUpper factorPositive.le)))
    have reorder : (source.molecule.data.layers.rootLineNumber : ℝ) *
        (40 * (K.cTen * K.cSix ^ L) * K.cFive ^ (2 * (L * (Gamma + 2)) + 1)) =
        (K.cTen * K.cSix ^ L) * ((source.molecule.data.layers.rootLineNumber : ℝ) * 40 *
          K.cFive ^ (2 * (L * (Gamma + 2)) + 1)) := by ring
    rw [reorder] at chain
    exact lt_of_mul_lt_mul_left chain factorPositive.le
  have rootN : (source.molecule.data.layers.rootLineNumber : ℝ) * 40 * K.cFive ^ 2 < n := by
    have weighted : ((source.molecule.data.layers.rootLineNumber : ℝ) * 40 * K.cFive ^ 2) *
        K.cFive ^ depth ≤ (source.molecule.data.layers.rootLineNumber : ℝ) * 40 *
          K.cFive ^ (2 * (L * (Gamma + 2)) + 1) := by
      calc
        ((source.molecule.data.layers.rootLineNumber : ℝ) * 40 * K.cFive ^ 2) * K.cFive ^ depth =
            ((source.molecule.data.layers.rootLineNumber : ℝ) * 40) *
              (K.cFive ^ depth * K.cFive ^ 2) := by ring
        _ ≤ ((source.molecule.data.layers.rootLineNumber : ℝ) * 40) *
            K.cFive ^ (2 * (L * (Gamma + 2)) + 1) :=
          mul_le_mul_of_nonneg_left PSquareTop (mul_nonneg HNonneg (by norm_num))
    have : ((source.molecule.data.layers.rootLineNumber : ℝ) * 40 * K.cFive ^ 2) *
        K.cFive ^ depth < n * K.cFive ^ depth := by
      calc
        _ ≤ _ := weighted
        _ < K.cFive ^ depth * n := rootTop
        _ = n * K.cFive ^ depth := by ring
    exact lt_of_mul_lt_mul_right this PPos.le
  have sixLower : 10 * (K.cFive ^ depth * K.cFive ^ 2) ≤ K.cSix := by
    linarith only [sixFive, PSquare]
  have costFive := caseB_cost_five K.cFive K.cSix (layerR source one) n (K.cFive ^ depth)
    (source.molecule.data.layers.rootLineNumber : ℝ) (sigma : ℝ) (upper : ℝ) (Gamma : ℝ) (L : ℝ)
    sixPositive PPos rPos nPos rUpper sixLower rootN HNonneg gNonneg LOne sigmaBound upperBound
  -- The common rate.
  have denominator : 0 < 256 * ((Gamma : ℝ) + 1) * (upsilon d + (d : ℝ)) * (L : ℝ) := by
    positivity
  refine ⟨nPos, ?_, ?_, ?_⟩
  · -- `d C5⁻¹ ≤ υ/64`
    have step : (d : ℝ) ≤ (d : ℝ) + upsilon d / 2 := by linarith
    have step2 : (d : ℝ) + upsilon d / 2 ≤ ((d : ℝ) + upsilon d / 2) * ((Gamma : ℝ) + 1) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    have step3 : ((d : ℝ) + upsilon d / 2) * ((Gamma : ℝ) + 1) ≤
        ((d : ℝ) + upsilon d / 2) * ((Gamma : ℝ) + 1) * (L : ℝ) :=
      le_mul_of_one_le_right (by positivity) LOne
    have chain : (d : ℝ) ≤ ((d : ℝ) + upsilon d / 2) * ((Gamma : ℝ) + 1) * (L : ℝ) :=
      step.trans (step2.trans step3)
    have reassoc : 10240 * ((d : ℝ) + upsilon d / 2) * ((Gamma : ℝ) + 1) * (L : ℝ) =
        10240 * (((d : ℝ) + upsilon d / 2) * ((Gamma : ℝ) + 1) * (L : ℝ)) := by ring
    have big : 64 * (d : ℝ) ≤ upsilon d * K.cFive := by
      have nn : 0 ≤ ((d : ℝ) + upsilon d / 2) * ((Gamma : ℝ) + 1) * (L : ℝ) := by positivity
      linarith only [chain, nn, rate, reassoc]
    rw [show (d : ℝ) * K.cFive⁻¹ = (d : ℝ) / K.cFive by rw [div_eq_mul_inv],
      div_le_iff₀ fivePositive]
    linarith only [big]
  · -- `d cost ≤ c/2 n`
    have core : 512 * ((d : ℝ) * ((Gamma : ℝ) + 3) * ((Gamma : ℝ) + 1) * (upsilon d + (d : ℝ))) *
        (L : ℝ) ^ 2 ≤ 5 * (upsilon d * K.cFive) ^ 2 := by
      have dδ : (d : ℝ) ≤ (d : ℝ) + upsilon d / 2 := by linarith
      have uδ : upsilon d + (d : ℝ) ≤ 2 * ((d : ℝ) + upsilon d / 2) := by linarith
      have g3 : (Gamma : ℝ) + 3 ≤ 3 * ((Gamma : ℝ) + 1) := by linarith
      have stepA : (d : ℝ) * ((Gamma : ℝ) + 3) * ((Gamma : ℝ) + 1) * (upsilon d + (d : ℝ)) ≤
          ((d : ℝ) + upsilon d / 2) * (3 * ((Gamma : ℝ) + 1)) * ((Gamma : ℝ) + 1) *
            (2 * ((d : ℝ) + upsilon d / 2)) := by
        apply mul_le_mul _ uδ (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul dδ g3 (by positivity) (by positivity)
      have rateNonneg : 0 ≤ 10240 * ((d : ℝ) + upsilon d / 2) * ((Gamma : ℝ) + 1) * (L : ℝ) := by
        positivity
      have rateSquare := pow_le_pow_left₀ rateNonneg rate 2
      have LSq : 0 ≤ (L : ℝ) ^ 2 := by positivity
      have stepA' := mul_le_mul_of_nonneg_right stepA LSq
      have expandRight : 5 * (10240 * ((d : ℝ) + upsilon d / 2) * ((Gamma : ℝ) + 1) * (L : ℝ)) ^ 2 =
          524288000 * (((d : ℝ) + upsilon d / 2) ^ 2 * ((Gamma : ℝ) + 1) ^ 2 * (L : ℝ) ^ 2) := by
        ring
      have expandLeft : ((d : ℝ) + upsilon d / 2) * (3 * ((Gamma : ℝ) + 1)) * ((Gamma : ℝ) + 1) *
            (2 * ((d : ℝ) + upsilon d / 2)) * (L : ℝ) ^ 2 =
          6 * (((d : ℝ) + upsilon d / 2) ^ 2 * ((Gamma : ℝ) + 1) ^ 2 * (L : ℝ) ^ 2) := by ring
      have Wnn : 0 ≤ ((d : ℝ) + upsilon d / 2) ^ 2 * ((Gamma : ℝ) + 1) ^ 2 * (L : ℝ) ^ 2 := by
        positivity
      have rateFive := mul_le_mul_of_nonneg_left rateSquare (by norm_num : (0 : ℝ) ≤ 5)
      linarith only [stepA', expandLeft, expandRight, Wnn, rateFive]
    have expand : upsilon d ^ 2 / (256 * ((Gamma : ℝ) + 1) * (upsilon d + (d : ℝ)) * (L : ℝ)) / 2 *
        K.cFive ^ 2 = (upsilon d * K.cFive) ^ 2 /
          (512 * ((Gamma : ℝ) + 1) * (upsilon d + (d : ℝ)) * (L : ℝ)) := by
      field_simp
      ring
    have need : (d : ℝ) * (((Gamma : ℝ) + 3) * (L : ℝ) / 5) ≤
        upsilon d ^ 2 / (256 * ((Gamma : ℝ) + 1) * (upsilon d + (d : ℝ)) * (L : ℝ)) / 2 *
          K.cFive ^ 2 := by
      rw [expand, le_div_iff₀ (by positivity)]
      have reorder : (d : ℝ) * (((Gamma : ℝ) + 3) * (L : ℝ) / 5) *
          (512 * ((Gamma : ℝ) + 1) * (upsilon d + (d : ℝ)) * (L : ℝ)) =
          (512 * ((d : ℝ) * ((Gamma : ℝ) + 3) * ((Gamma : ℝ) + 1) * (upsilon d + (d : ℝ))) *
            (L : ℝ) ^ 2) / 5 := by ring
      rw [reorder, div_le_iff₀ (by norm_num : (0 : ℝ) < 5)]
      linarith only [core]
    have five2 : 0 < K.cFive ^ 2 := by positivity
    have scaled : (d : ℝ) * (2 * (source.molecule.data.layers.rootLineNumber : ℝ) +
        3 * (sigma : ℝ) + 2 * ((Gamma : ℝ) + 1) * (upper : ℝ)) * K.cFive ^ 2 ≤
        upsilon d ^ 2 / (256 * ((Gamma : ℝ) + 1) * (upsilon d + (d : ℝ)) * (L : ℝ)) / 2 * n *
          K.cFive ^ 2 := by
      calc
        _ = (d : ℝ) * (K.cFive ^ 2 * (2 * (source.molecule.data.layers.rootLineNumber : ℝ) +
            3 * (sigma : ℝ) + 2 * ((Gamma : ℝ) + 1) * (upper : ℝ))) := by ring
        _ ≤ (d : ℝ) * (((Gamma : ℝ) + 3) * (L : ℝ) * n / 5) :=
          mul_le_mul_of_nonneg_left costFive dNonneg
        _ = (d : ℝ) * (((Gamma : ℝ) + 3) * (L : ℝ) / 5) * n := by ring
        _ ≤ (upsilon d ^ 2 / (256 * ((Gamma : ℝ) + 1) * (upsilon d + (d : ℝ)) * (L : ℝ)) / 2 *
            K.cFive ^ 2) * n := mul_le_mul_of_nonneg_right need nPos.le
        _ = _ := by ring
    exact le_of_mul_le_mul_right scaled five2
  · -- the target `ρ / C13 < c/2 n`
    have three := upsilon_mul_three_pow d
    have thirteenGain : 306 * K.cTwelve ≤ upsilon d * constants.cThirteen := by
      have weighted := mul_le_mul_of_nonneg_left largeRootGain uPos.le
      have twelveNine := mul_le_mul_of_nonneg_left rootPayment (by norm_num : (0 : ℝ) ≤ 34)
      calc
        306 * K.cTwelve = 34 * (9 * K.cTwelve) := by ring
        _ ≤ 34 * constants.cTwelve := twelveNine
        _ = (upsilon d * (3 : ℝ) ^ (d + 1)) * (34 * constants.cTwelve) := by rw [three, one_mul]
        _ = upsilon d * (34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve) := by ring
        _ ≤ _ := weighted
    have factorP : 0 ≤ (K.cTen * K.cSix ^ L) * K.cFive ^ depth := by positivity
    have thirteenScaled : 12240 * ((K.cTen * K.cSix ^ L) * (K.cFive ^ depth * K.cFive ^ 2)) ≤
        upsilon d * constants.cThirteen := by
      have step := mul_le_mul_of_nonneg_left PSquareTop
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12240) factorPositive.le)
      have capacityScaled := mul_le_mul_of_nonneg_left capacity (by norm_num : (0 : ℝ) ≤ 306)
      have reorder : 12240 * (K.cTen * K.cSix ^ L) * K.cFive ^ (2 * (L * (Gamma + 2)) + 1) =
          306 * (40 * (K.cTen * K.cSix ^ L) * K.cFive ^ (2 * (L * (Gamma + 2)) + 1)) := by ring
      have reorder2 : 12240 * ((K.cTen * K.cSix ^ L) * (K.cFive ^ depth * K.cFive ^ 2)) =
          12240 * (K.cTen * K.cSix ^ L) * (K.cFive ^ depth * K.cFive ^ 2) := by ring
      linarith only [step, capacityScaled, thirteenGain, reorder, reorder2]
    have rhoUpper : (source.definition71Rho : ℝ) <
        9 * ((K.cTen * K.cSix ^ L) * (K.cFive ^ depth * n)) := by
      have := mul_le_mul_of_nonneg_left rUpper factorPositive.le
      linarith only [rhoNine, rhoToR, this]
    have rateTarget : 9 * upsilon d ≤ 6120 * (K.cFive ^ 2 *
        (upsilon d ^ 2 / (256 * ((Gamma : ℝ) + 1) * (upsilon d + (d : ℝ)) * (L : ℝ)))) := by
      have fiveSquare : upsilon d * K.cFive ≤ upsilon d * K.cFive ^ 2 := by
        have : K.cFive ≤ K.cFive ^ 2 := by nlinarith only [fiveOne]
        exact mul_le_mul_of_nonneg_left this uPos.le
      have core : 9 * (256 * ((Gamma : ℝ) + 1) * (upsilon d + (d : ℝ)) * (L : ℝ)) ≤
          6120 * (upsilon d * K.cFive ^ 2) := by
        have uδ : upsilon d + (d : ℝ) ≤ 2 * ((d : ℝ) + upsilon d / 2) := by linarith
        have gl : 0 ≤ ((Gamma : ℝ) + 1) * (L : ℝ) := by positivity
        have step : 9 * (256 * ((Gamma : ℝ) + 1) * (upsilon d + (d : ℝ)) * (L : ℝ)) ≤
            9 * (256 * ((Gamma : ℝ) + 1) * (2 * ((d : ℝ) + upsilon d / 2)) * (L : ℝ)) := by
          have := mul_le_mul_of_nonneg_left uδ gl
          nlinarith only [this]
        have reorder : 9 * (256 * ((Gamma : ℝ) + 1) * (2 * ((d : ℝ) + upsilon d / 2)) * (L : ℝ)) =
            (4608 / 10240) * (10240 * ((d : ℝ) + upsilon d / 2) * ((Gamma : ℝ) + 1) * (L : ℝ)) := by
          ring
        have rateNonneg : 0 ≤ 10240 * ((d : ℝ) + upsilon d / 2) * ((Gamma : ℝ) + 1) * (L : ℝ) := by
          positivity
        linarith only [step, reorder, rate, fiveSquare, rateNonneg]
      rw [show 6120 * (K.cFive ^ 2 *
          (upsilon d ^ 2 / (256 * ((Gamma : ℝ) + 1) * (upsilon d + (d : ℝ)) * (L : ℝ)))) =
          6120 * (upsilon d * K.cFive ^ 2) * upsilon d /
            (256 * ((Gamma : ℝ) + 1) * (upsilon d + (d : ℝ)) * (L : ℝ)) by ring]
      rw [le_div_iff₀ denominator]
      have := mul_le_mul_of_nonneg_left core uPos.le
      linarith only [this]
    rw [div_lt_iff₀ thirteenPositive]
    have nonneg : 0 ≤ (K.cTen * K.cSix ^ L) * K.cFive ^ depth * n :=
      mul_nonneg factorP nPos.le
    have cn : 0 ≤ upsilon d ^ 2 / (256 * ((Gamma : ℝ) + 1) * (upsilon d + (d : ℝ)) * (L : ℝ)) / 2 *
        n := by positivity
    have step2 := mul_le_mul_of_nonneg_right rateTarget nonneg
    have step4 := mul_le_mul_of_nonneg_right thirteenScaled cn
    have final : 9 * ((K.cTen * K.cSix ^ L) * (K.cFive ^ depth * n)) * upsilon d ≤
        upsilon d ^ 2 / (256 * ((Gamma : ℝ) + 1) * (upsilon d + (d : ℝ)) * (L : ℝ)) / 2 * n *
          constants.cThirteen * upsilon d := by
      have eq1 : 9 * ((K.cTen * K.cSix ^ L) * (K.cFive ^ depth * n)) * upsilon d =
          (9 * upsilon d) * ((K.cTen * K.cSix ^ L) * K.cFive ^ depth * n) := by ring
      have eq3 : (6120 * (K.cFive ^ 2 *
          (upsilon d ^ 2 / (256 * ((Gamma : ℝ) + 1) * (upsilon d + (d : ℝ)) * (L : ℝ))))) *
            ((K.cTen * K.cSix ^ L) * K.cFive ^ depth * n) =
          (12240 * ((K.cTen * K.cSix ^ L) * (K.cFive ^ depth * K.cFive ^ 2))) *
            (upsilon d ^ 2 / (256 * ((Gamma : ℝ) + 1) * (upsilon d + (d : ℝ)) * (L : ℝ)) / 2 * n) := by
        ring
      have eq5 : (upsilon d * constants.cThirteen) *
          (upsilon d ^ 2 / (256 * ((Gamma : ℝ) + 1) * (upsilon d + (d : ℝ)) * (L : ℝ)) / 2 * n) =
          upsilon d ^ 2 / (256 * ((Gamma : ℝ) + 1) * (upsilon d + (d : ℝ)) * (L : ℝ)) / 2 * n *
            constants.cThirteen * upsilon d := by ring
      linarith only [eq1, step2, eq3, step4, eq5]
    have final' := le_of_mul_le_mul_right final uPos
    linarith only [rhoUpper, final']

/-- **(9.51) from the score.** -/
theorem c12_nineFiftyOne_of_score {source : InitialGainMolecule} {family : Family} {d : ℕ}
    {epsilon : ℝ} (input : QualifiedSourceInput source family d epsilon)
    (constants : CombinationConstants) (word : Word source d) (leaf : Leaf word)
    (dimension : 1 ≤ d)
    (score : (source.definition71Rho : ℝ) / constants.cThirteen ≤
      upsilon d / 2 * (goodComponentCount input word leaf : ℝ) -
        (d : ℝ) * (badCount word leaf : ℝ)) :
    NineFiftyOne constants.toConstants input word leaf := by
  have errorNonneg : 0 ≤ errorLoss constants.toConstants family source := by
    cases family with
    | regular => simp [errorLoss]
    | error =>
        simp only [errorLoss]
        exact mul_nonneg (zero_le_one.trans constants.cStar_one) (Nat.cast_nonneg _)
  have dReal : (1 : ℝ) ≤ d := by exact_mod_cast dimension
  have rootNonneg : (0 : ℝ) ≤ (rootCard source : ℝ) := Nat.cast_nonneg _
  have badNonneg : (0 : ℝ) ≤ (badCount word leaf : ℝ) := Nat.cast_nonneg _
  have uPos : 0 < upsilon d := upsilon_pos d
  have goodBound : (goodComponentCount input word leaf : ℝ) ≤
      (goodCount input word leaf : ℝ) := by
    exact_mod_cast Nat.le_add_right _ _
  unfold NineFiftyOne
  have inverse : constants.toConstants.cThirteen⁻¹ * (source.definition71Rho : ℝ) =
      (source.definition71Rho : ℝ) / constants.cThirteen := by
    rw [div_eq_inv_mul]
  rw [inverse]
  have goodScaled := mul_le_mul_of_nonneg_left goodBound (by positivity : (0 : ℝ) ≤ upsilon d / 2)
  have rootScaled : 0 ≤ ((d : ℝ) - 1) * (rootCard source : ℝ) :=
    mul_nonneg (by linarith) rootNonneg
  have badScaled : ((d : ℝ) - 1) * (badCount word leaf : ℝ) ≤
      (d : ℝ) * (badCount word leaf : ℝ) := by nlinarith only [badNonneg]
  nlinarith only [score, goodScaled, rootScaled, badScaled, errorNonneg]

end C12ChoiceTwo

end

end Boltzmann.HardSphere.Proposition97Qualified
