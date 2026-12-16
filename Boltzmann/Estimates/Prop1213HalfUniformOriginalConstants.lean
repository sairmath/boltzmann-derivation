module

public import Boltzmann.Estimates.Prop1215HalfThinNumericSource
public import Boltzmann.Estimates.Prop1213ActualHalfSelectorDensity

/-!
# Uniform original constants supply the shifted half-selector relations

The actual boundary index plus one is the selected physical layer and is
therefore at most L. Original successive powers through C10 and C12,
together with the paper's uniform C5 << C6 << C7 << C8 inequalities,
supply every numerical relation at that shifted index. The counting
constants are supplied at the same actual layer bounds as well.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private theorem admissible_card (bounds : LayerBounds) (low : bounds.ellLo = 1)
    (gamma L : ℕ) (cap : bounds.ellHi ≤ L) :
    (layerSelectionAdmissibleThin bounds gamma).card ≤ L * (gamma + 2) := by
  let encode (layer : AtomLayer bounds) : Fin L := ⟨layer.val - 1, by
    have lower := AtomLayer.lower_le layer
    have upper := AtomLayer.le_upper layer
    omega⟩
  have injective : Function.Injective encode := by
    intro first second same
    have values := congrArg Fin.val same
    have firstLow := AtomLayer.lower_le first
    have secondLow := AtomLayer.lower_le second
    apply Subtype.ext
    change first.val - 1 = second.val - 1 at values
    omega
  have layers : Fintype.card (AtomLayer bounds) ≤ L := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective encode injective
  have admissible : (layerSelectionAdmissibleThin bounds gamma).card ≤
      Fintype.card (AtomLayer bounds) * (gamma + 2) := by
    unfold layerSelectionAdmissibleThin
    simpa only [Finset.card_univ] using Finset.card_biUnion_le_card_mul
      (Finset.univ : Finset (AtomLayer bounds))
      (fun layer => (Finset.range (gamma + 2)).image (fun k => ThinLayer.mk layer k)) (gamma + 2)
      (fun _ _ => (Finset.card_image_le).trans_eq (Finset.card_range _))
  exact admissible.trans (Nat.mul_le_mul_right _ layers)

private theorem pay {five denom a : ℝ} (positiveFive : 0 < five) (positiveDenom : 0 < denom)
    (product : a * five ≤ denom) : denom⁻¹ * a ≤ five⁻¹ := by
  have bound : a ≤ denom / five := (le_div_iff₀ positiveFive).mpr product
  calc
    _ ≤ denom⁻¹ * (denom / five) := mul_le_mul_of_nonneg_left bound (inv_pos.mpr positiveDenom).le
    _ = _ := by field_simp

/-- Uniform layer bounds and the original powers supply both numerical
records at the actual corrected boundaryIndex+1. Neither record is assumed. -/
theorem q1213_half_uniform_original_constants
    {M : LabeledMolecule} {R : M.data.layers.Refinement} {gamma : ℕ} {K : LayerSelectionConstants}
    (lowest : M.data.layers.bounds.ellLo = 1) (L : ℕ) (layerCap : M.data.layers.bounds.ellHi ≤ L)
    (upper : q1213OriginalHalfUpper M R gamma K) (choice : q1213OriginalHalfLower upper)
    (six : 2 ≤ K.cSix)
    (fiveThin : 10 * ((L * (gamma + 2) : ℕ) : ℝ) ≤ K.cFive)
    (sixGrowth : 10 * K.cFive ^ (L * (gamma + 2) + 1) + 1 ≤ K.cSix)
    (sevenGrowth : 2 * K.cSix ^ (gamma + 1) * K.cFive ^ (L * (gamma + 2) + 1) ≤ K.cSeven)
    (hierarchy : (3 * (gamma : ℝ) + 14) * K.cFive ≤ K.cSix)
    (cEight : ℝ) (eightOrder : K.cFive ≤ cEight)
    (scale : 4 * K.cSeven ^ L * K.cSix ^ (gamma + 1) * K.cFive ^ (L * (gamma + 2)) ≤ cEight)
    (tenPower : K.cTen = (cEight ^ 100) ^ 100)
    (twelvePower : K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100) :
    b1213ConstantRelations K (q1213BoundaryIndex upper.boundary + 1)
      upper.thinIndex choice.exponent gamma ∧ C1215Constants M.data.layers.bounds gamma K := by
  let A := L * (gamma + 2)
  have cardBound := admissible_card M.data.layers.bounds lowest gamma L layerCap
  have exponent : choice.exponent ≤ A := by
    cases selected : choice.zetaD with
    | none => simp [q1213OriginalHalfLower.exponent, selected, A]
    | some z =>
      have count : layerSelectionThinCount M.data.layers.bounds gamma z ≤
          (layerSelectionAdmissibleThin M.data.layers.bounds gamma).card := Finset.card_filter_le _ _
      simpa only [q1213OriginalHalfLower.exponent, selected, Option.elim_some] using count.trans cardBound
  have boundary : q1213BoundaryIndex upper.boundary + 1 ≤ L := by
    rw [upper.adjacent]
    exact (AtomLayer.le_upper upper.layerOne).trans layerCap
  have fivePositive : 0 < K.cFive := zero_lt_one.trans_le K.one_le_cFive
  have sixPositive : 0 < K.cSix := zero_lt_one.trans_le K.one_le_cSix
  have sevenPositive : 0 < K.cSeven := zero_lt_one.trans_le K.one_le_cSeven
  have eightOne : 1 ≤ cEight := K.one_le_cFive.trans eightOrder
  have eightPositive : 0 < cEight := zero_lt_one.trans_le eightOne
  have fivePow := pow_le_pow_right₀ K.one_le_cFive exponent
  have sixPow := pow_le_pow_right₀ K.one_le_cSix upper.thinIndex_le
  have sevenPow := pow_le_pow_right₀ K.one_le_cSeven boundary
  have prime : b1213ScalePrime K upper.thinIndex choice.exponent ≤ 2 * K.cSix ^ (gamma + 1) * K.cFive ^ A := by
    unfold b1213ScalePrime b1213ScaleSecond
    exact mul_le_mul (mul_le_mul_of_nonneg_left sixPow (by norm_num)) fivePow (by positivity) (by positivity)
  have total : b1213Scale K (q1213BoundaryIndex upper.boundary + 1) upper.thinIndex choice.exponent ≤ cEight := by
    have bound := mul_le_mul sevenPow prime (by unfold b1213ScalePrime b1213ScaleSecond; positivity)
      (by positivity : 0 ≤ K.cSeven ^ L)
    unfold b1213Scale
    have nonnegative : 0 ≤ K.cSeven ^ L * K.cSix ^ (gamma + 1) * K.cFive ^ A := by positivity
    change 4 * K.cSeven ^ L * K.cSix ^ (gamma + 1) * K.cFive ^ A ≤ cEight at scale
    nlinarith only [bound, scale, nonnegative]
  have sixEight : K.cSix ≤ cEight := by
    have pFive : 1 ≤ K.cFive ^ A := one_le_pow₀ K.one_le_cFive
    have pSeven : 1 ≤ K.cSeven ^ L := one_le_pow₀ K.one_le_cSeven
    have pSix : K.cSix ≤ K.cSix ^ (gamma + 1) := le_self_pow₀ K.one_le_cSix (by omega)
    have oneStep := le_mul_of_one_le_right (pow_nonneg sixPositive.le (gamma + 1)) pFive
    have twoStep : K.cSix ^ (gamma + 1) * K.cFive ^ A ≤ K.cSeven ^ L *
        (K.cSix ^ (gamma + 1) * K.cFive ^ A) :=
      le_mul_of_one_le_left (mul_nonneg (pow_nonneg sixPositive.le (gamma + 1)) (pow_nonneg fivePositive.le A)) pSeven
    change 4 * K.cSeven ^ L * K.cSix ^ (gamma + 1) * K.cFive ^ A ≤ cEight at scale
    nlinarith only [oneStep, twoStep, pSix, scale, sixPositive]
  have weightedGamma : (((2 * gamma + 4 : ℕ) : ℝ)) * K.cFive ≤ cEight := by
    have gammaNonnegative : (0 : ℝ) ≤ gamma := Nat.cast_nonneg _
    norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at *
    nlinarith [hierarchy.trans sixEight]
  have squareTen : cEight ^ 2 ≤ K.cTen := by
    rw [tenPower]
    exact (pow_le_pow_right₀ eightOne (by norm_num : 2 ≤ 100)).trans
      (le_self_pow₀ (one_le_pow₀ eightOne) (by norm_num))
  have squareTwelve : cEight ^ 2 ≤ K.cTwelve := by
    rw [twelvePower]
    have step : cEight ^ 2 ≤ (cEight ^ 100) ^ 100 := by rwa [tenPower] at squareTen
    exact step.trans ((le_self_pow₀ (one_le_pow₀ (one_le_pow₀ eightOne)) (by norm_num)).trans
      (le_self_pow₀ (one_le_pow₀ (one_le_pow₀ (one_le_pow₀ eightOne))) (by norm_num)))
  have totalNonnegative : 0 ≤ b1213Scale K (q1213BoundaryIndex upper.boundary + 1) upper.thinIndex choice.exponent := by
    unfold b1213Scale b1213ScalePrime b1213ScaleSecond
    positivity
  have rootProduct : b1213Scale K (q1213BoundaryIndex upper.boundary + 1) upper.thinIndex choice.exponent * K.cFive ≤ K.cTwelve := by
    have bound := mul_le_mul total eightOrder fivePositive.le eightPositive.le
    nlinarith only [bound, squareTwelve]
  have rProduct : ((((2 * gamma + 4 : ℕ) : ℝ)) *
      b1213Scale K (q1213BoundaryIndex upper.boundary + 1) upper.thinIndex choice.exponent) * K.cFive ≤ K.cTen := by
    have bound := mul_le_mul weightedGamma total totalNonnegative eightPositive.le
    nlinarith only [bound, squareTen]
  have rBound := pay fivePositive (zero_lt_one.trans_le K.one_le_cTen) rProduct
  have crossProduct : b1213ScalePrime K upper.thinIndex choice.exponent * K.cFive ≤ K.cSeven := by
    have bound := mul_le_mul_of_nonneg_right prime fivePositive.le
    have growth := sevenGrowth
    change 2 * K.cSix ^ (gamma + 1) * K.cFive ^ (A + 1) ≤ K.cSeven at growth
    rw [pow_succ K.cFive] at growth
    nlinarith only [bound, growth]
  have shiftProduct : (2 * b1213ScaleSecond K choice.exponent) * K.cFive ≤ K.cSix := by
    have bound := mul_le_mul_of_nonneg_right fivePow fivePositive.le
    have growth := sixGrowth
    change 10 * K.cFive ^ (A + 1) + 1 ≤ K.cSix at growth
    rw [pow_succ K.cFive] at growth
    have p : 0 ≤ K.cFive ^ A * K.cFive := by positivity
    unfold b1213ScaleSecond
    nlinarith only [bound, growth, p]
  refine ⟨⟨six, pay fivePositive (zero_lt_one.trans_le K.one_le_cTwelve) rootProduct, ?_, ?_,
    pay fivePositive sevenPositive crossProduct, ?_⟩, ?_⟩
  · simpa only [mul_assoc, mul_comm, mul_left_comm] using rBound
  · have order : (((gamma + 2 : ℕ) : ℝ)) ≤ (((2 * gamma + 4 : ℕ) : ℝ)) := by exact_mod_cast (show gamma + 2 ≤ 2 * gamma + 4 by omega)
    have bound := mul_le_mul_of_nonneg_right order
      (mul_nonneg (inv_pos.mpr (zero_lt_one.trans_le K.one_le_cTen)).le totalNonnegative)
    have finalR : (((2 * gamma + 4 : ℕ) : ℝ)) * K.cTen⁻¹ *
        b1213Scale K (q1213BoundaryIndex upper.boundary + 1) upper.thinIndex choice.exponent ≤ K.cFive⁻¹ := by
      simpa only [mul_assoc, mul_comm, mul_left_comm] using rBound
    apply le_trans ?_ finalR
    simpa only [mul_assoc] using bound
  · simpa only [mul_assoc, mul_comm, mul_left_comm] using pay fivePositive sixPositive shiftProduct
  · constructor
    · exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr cardBound) (by norm_num)).trans fiveThin
    · have bound := pow_le_pow_right₀ K.one_le_cFive (Nat.add_le_add_right cardBound 1)
      have count := mul_le_mul_of_nonneg_left bound (by norm_num : (0 : ℝ) ≤ 10)
      linarith

end Boltzmann.HardSphere
