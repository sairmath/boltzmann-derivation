module

public import Boltzmann.Estimates.Section14ActualTreeSeries

/-! # Proposition 14.4 and the P14.5 tail: Bol-norm control of the actual original tree series -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory Kinetic
open scoped ENNReal BigOperators
noncomputable section

private theorem bol_tsum_le {I : Type*} [Countable I] {d : ℕ}
    (beta : ℝ) (f : I → PhasePoint d → ℝ≥0∞) :
    bolNorm beta (fun phase => ∑' index, f index phase) ≤ ∑' index, bolNorm beta (f index) := by
  calc
    _ ≤ ∑' cell : Fin d → ℤ, ∑' index, bolLocalSup beta (f index) cell := by
      apply ENNReal.tsum_le_tsum
      intro cell
      apply iSup_le
      intro phase
      change maxwellianWeight beta phase.1 * (∑' index, f index phase.1) ≤ _
      rw [← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro index
      exact le_iSup (fun point : {z : PhasePoint d //
        ‖z.1 - latticePosition cell‖ ≤ Real.sqrt (d : ℝ)} => bolIntegrand beta (f index) point.1) phase
    _ = _ := ENNReal.tsum_comm

private theorem signed_bol_tsum_le {I : Type*} [Countable I] {d : ℕ}
    (beta : ℝ) (f : I → PhasePoint d → ℝ) :
    bolNormReal beta (fun phase => ∑' index, f index phase) ≤ ∑' index, bolNormReal beta (f index) := by
  refine (bolNorm_mono (fun phase => ?_)).trans (bol_tsum_le beta (fun index phase => ENNReal.ofReal |f index phase|))
  simpa only [Real.enorm_eq_ofReal_abs] using (enorm_tsum_le_tsum_enorm (f := fun index => f index phase))

private theorem signed_bol_sum_le {I : Type*} [Fintype I] {d : ℕ}
    (beta : ℝ) (f : I → PhasePoint d → ℝ) :
    bolNormReal beta (fun phase => ∑ index, f index phase) ≤ ∑ index, bolNormReal beta (f index) := by
  simpa only [tsum_fintype] using signed_bol_tsum_le beta f

variable {d L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
  (largeLayers : beta ≤ 40 * (L : ℝ)) (tau : PositiveLayerWidth) {T : ℝ}
  (timeBudget : (L : ℝ) * (tau.val : ℝ) ≤ T)
  (previous : ℕ) (inRange : previous + 1 ≤ L) (time : ℝ)
  (input : PhasePoint d → ℝ) (measurable : Measurable input)
  (spatial : ∀ velocity, Continuous (fun position : Position d => input (position, velocity)))
  (finite : bolNormReal (Boltzmann.layerBeta L beta previous) input ≠ ⊤)

local notation "H" => ENNReal.toReal (bolNormReal (Boltzmann.layerBeta L beta previous) input)
local notation "K" => section14FirstLayerTreeConstant d T beta * Real.sqrt (tau.val : ℝ)
local notation "sigma" => section14IntermediateBeta L beta previous

include hd positiveLayers betaPositive largeLayers timeBudget inRange measurable spatial finite

/-- The actual original class coefficient satisfies a geometric Bol-norm
bound, including the paper's original final free-transport shift. This is
used to control the series tail in P14.5 and then P6.1/Theorem1. -/
theorem section14TreeClassIntegralCoefficient_bol_bound (n : ℕ) :
    bolNormReal sigma (fun phase => section14TreeClassIntegralCoefficient n tau time input
      (freeTransport (-(tau.val : ℝ)) phase)) ≤ ENNReal.ofReal (H * (4096 * K * H) ^ n) := by
  letI := section14DescendantTreeClass_finite n
  letI : Fintype (Section14DescendantTreeClass n) := Fintype.ofFinite _
  have kNonnegative : 0 ≤ K := by
    have ancestor := ActualAncestorWeightSummability.ancestorWeightConstant_nonneg
    unfold section14FirstLayerTreeConstant Estimates.section14FirstLayerSpatialConstant
    positivity
  have hNonnegative : 0 ≤ H := ENNReal.toReal_nonneg
  have normValue : bolNormReal (Boltzmann.layerBeta L beta previous) input = ENNReal.ofReal H :=
    (ENNReal.ofReal_toReal finite).symm
  have one (treeClass : Section14DescendantTreeClass n) :
      bolNormReal sigma (fun phase => section14TreeClassSignedInput treeClass tau time input
        (freeTransport (-(tau.val : ℝ)) phase)) ≤ ENNReal.ofReal (K ^ n * H ^ (n + 1)) := by
    have bound := treeClass.out.2.canonicalSignedZeroInput_bol_bound hd positiveLayers betaPositive largeLayers tau timeBudget
      previous inRange time input measurable spatial finite
    rw [normValue, ← ENNReal.ofReal_pow hNonnegative,
      ← ENNReal.ofReal_mul (pow_nonneg kNonnegative n)] at bound
    exact bound
  have count : (Nat.card (Section14DescendantTreeClass n) : ℝ) ≤ (4096 : ℝ) ^ n := by
    exact_mod_cast section14OriginalTreeClass_card_le_exponential n
  calc
    _ ≤ ∑ treeClass : Section14DescendantTreeClass n,
        bolNormReal sigma (fun phase => section14TreeClassSignedInput treeClass tau time input
          (freeTransport (-(tau.val : ℝ)) phase)) :=
      signed_bol_sum_le sigma _
    _ ≤ ∑ _ : Section14DescendantTreeClass n, ENNReal.ofReal (K ^ n * H ^ (n + 1)) :=
      Finset.sum_le_sum (fun treeClass _ => one treeClass)
    _ = ENNReal.ofReal ((Nat.card (Section14DescendantTreeClass n) : ℝ) * (K ^ n * H ^ (n + 1))) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    _ ≤ ENNReal.ofReal ((4096 : ℝ) ^ n * (K ^ n * H ^ (n + 1))) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right count (by positivity))
    _ = _ := by congr 1; rw [pow_succ, mul_pow, mul_pow]; ring

/-- Every tail of the actual original positive-order class series has the
explicit geometric Bol-norm bound. Pointwise absolute convergence is
already proved for this same series; no summability premise or alternate
series is substituted. This is the tail control needed for P14.5/P6.1. -/
theorem section14_actual_tree_series_tail_bol_bound (smallTime : 4096 * K * H < 1) (offset : ℕ) :
    bolNormReal sigma (fun phase => ∑' n : ℕ, section14TreeClassIntegralCoefficient (n + offset + 1) tau time input
      (freeTransport (-(tau.val : ℝ)) phase)) ≤
        ENNReal.ofReal (H * (4096 * K * H) ^ (offset + 1) / (1 - 4096 * K * H)) := by
  let ratio := 4096 * K * H
  have ratioNonnegative : 0 ≤ ratio := by
    have ancestor := ActualAncestorWeightSummability.ancestorWeightConstant_nonneg
    dsimp only [ratio]
    unfold section14FirstLayerTreeConstant Estimates.section14FirstLayerSpatialConstant
    positivity
  have hNonnegative : 0 ≤ H := ENNReal.toReal_nonneg
  have series : HasSum (fun n : ℕ => H * ratio ^ (n + offset + 1))
      (H * ratio ^ (offset + 1) / (1 - ratio)) := by
    have expression : (fun n : ℕ => H * ratio ^ (n + offset + 1)) =
        fun n : ℕ => H * ratio ^ (offset + 1) * ratio ^ n := by
      funext n
      rw [show n + offset + 1 = (offset + 1) + n by omega, pow_add]
      ring
    rw [expression, div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one ratioNonnegative smallTime).mul_left (H * ratio ^ (offset + 1))
  calc
    _ ≤ ∑' n : ℕ, bolNormReal sigma (fun phase => section14TreeClassIntegralCoefficient (n + offset + 1) tau time input
        (freeTransport (-(tau.val : ℝ)) phase)) := signed_bol_tsum_le sigma _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (H * ratio ^ (n + offset + 1)) :=
      ENNReal.tsum_le_tsum (fun n => section14TreeClassIntegralCoefficient_bol_bound hd positiveLayers betaPositive
        largeLayers tau timeBudget previous inRange time input measurable spatial finite (n + offset + 1))
    _ = _ := by rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) series.summable, series.tsum_eq]

/-- The actual original tree tail tends to zero in the paper's shifted
Bol norm, as needed when passing from a finite tree cutoff to the full
P14.4 series in the P14.5/P6.1 approximation. -/
theorem section14_actual_tree_series_tail_bol_tendsto (smallTime : 4096 * K * H < 1) :
    Filter.Tendsto (fun offset : ℕ => bolNormReal sigma (fun phase => ∑' n : ℕ,
      section14TreeClassIntegralCoefficient (n + offset + 1) tau time input
        (freeTransport (-(tau.val : ℝ)) phase))) Filter.atTop (nhds 0) := by
  let ratio := 4096 * K * H
  have ratioNonnegative : 0 ≤ ratio := by
    have ancestor := ActualAncestorWeightSummability.ancestorWeightConstant_nonneg
    dsimp only [ratio]
    unfold section14FirstLayerTreeConstant Estimates.section14FirstLayerSpatialConstant
    positivity
  have powers := tendsto_pow_atTop_nhds_zero_of_lt_one ratioNonnegative smallTime
  have realLimit : Filter.Tendsto (fun offset : ℕ => H * ratio ^ (offset + 1) / (1 - ratio))
      Filter.atTop (nhds 0) := by
    simpa only [pow_succ, mul_zero, zero_mul, zero_div] using
      ((tendsto_const_nhds.mul (powers.mul_const ratio)).div_const (1 - ratio))
  have upperLimit := (ENNReal.continuous_ofReal.tendsto 0).comp realLimit
  simp only [ENNReal.ofReal_zero] at upperLimit
  exact tendsto_const_nhds.squeeze upperLimit (fun _ => zero_le) (fun offset =>
    section14_actual_tree_series_tail_bol_bound hd positiveLayers betaPositive largeLayers tau timeBudget
      previous inRange time input measurable spatial finite smallTime offset)

end
end Boltzmann.Molecule
