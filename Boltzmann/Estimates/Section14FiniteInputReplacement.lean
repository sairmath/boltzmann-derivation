module

public import Boltzmann.Estimates.Section14ActualClassInputReplacement
public import Boltzmann.Estimates.Section14FiniteApproximationDiameter
public import Boltzmann.Estimates.FreeTransportBolNorm

/-! # Equation (14.13): the full finite leading input replacement, including free transport -/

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


private theorem finite_geometric_tail_le_one {r : ℝ} (nonnegative : 0 ≤ r) (small : r ≤ 1/2) (count : ℕ) :
    (∑ i : Fin count, r^(i.val+1)) ≤ 1 := by
  induction count with
  | zero => simp
  | succ count ih =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, zero_add, pow_one, Fin.val_succ]
      have shifted : (∑ i : Fin count, r^(i.val+1+1)) = r*(∑ i : Fin count, r^(i.val+1)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [pow_succ]
        ring
      rw [shifted]
      have := mul_le_mul_of_nonneg_left ih nonnegative
      linarith

private theorem section14_bolNormReal_add_le
    {d : ℕ} (beta : ℝ) (f g : Boltzmann.PhasePoint d → ℝ) :
    bolNormReal beta (fun z => f z + g z) ≤
      bolNormReal beta f + bolNormReal beta g := by
  have hcell (k : Fin d → ℤ) :
      bolLocalSup beta (fun z => ENNReal.ofReal |f z + g z|) k ≤
        bolLocalSup beta (fun z => ENNReal.ofReal |f z|) k +
          bolLocalSup beta (fun z => ENNReal.ofReal |g z|) k := by
    apply iSup_le
    intro z
    calc
      bolIntegrand beta (fun w => ENNReal.ofReal |f w + g w|) z.1 ≤
          maxwellianWeight beta z.1 *
            (ENNReal.ofReal |f z.1| + ENNReal.ofReal |g z.1|) := by
          unfold bolIntegrand
          apply mul_le_mul' le_rfl
          rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)
      _ = bolIntegrand beta (fun w => ENNReal.ofReal |f w|) z.1 +
            bolIntegrand beta (fun w => ENNReal.ofReal |g w|) z.1 := by
          simp only [bolIntegrand, mul_add]
      _ ≤ _ := add_le_add
          (le_iSup (fun w : {w : Boltzmann.PhasePoint d //
            ‖w.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ)} =>
              bolIntegrand beta (fun q => ENNReal.ofReal |f q|) w.1) z)
          (le_iSup (fun w : {w : Boltzmann.PhasePoint d //
            ‖w.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ)} =>
              bolIntegrand beta (fun q => ENNReal.ofReal |g q|) w.1) z)
  unfold bolNormReal bolNorm
  calc
    (∑' k : Fin d → ℤ,
        bolLocalSup beta (fun z => ENNReal.ofReal |f z + g z|) k) ≤
        ∑' k : Fin d → ℤ,
          (bolLocalSup beta (fun z => ENNReal.ofReal |f z|) k +
            bolLocalSup beta (fun z => ENNReal.ofReal |g z|) k) :=
      ENNReal.tsum_le_tsum hcell
    _ = (∑' k : Fin d → ℤ,
          bolLocalSup beta (fun z => ENNReal.ofReal |f z|) k) +
        ∑' k : Fin d → ℤ,
          bolLocalSup beta (fun z => ENNReal.ofReal |g z|) k :=
      ENNReal.tsum_add



/-- The existing ordinary Bol free-transport coefficient with a fixed
numerical gap rate, independent of layer count, diameter and inputs. -/
def section14FreeInputCoefficient (d : ℕ) (T beta : ℝ) : ℝ≥0∞ :=
  let U := max 1 T
  let c := beta/(40*U)
  ENNReal.ofReal (Real.exp (c/(8*U))) * Estimates.dyadicBolLocalizationCoefficient (c/(8*U)) d

/-- The coefficient used for the order-zero term in (14.13) is finite. -/
theorem section14FreeInputCoefficient_ne_top (d : ℕ) (T : ℝ) {beta : ℝ} (hbeta : 0 < beta) :
    section14FreeInputCoefficient d T beta ≠ ⊤ := by
  have hU : 0 < max (1 : ℝ) T := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  exact Estimates.freeTransport_bolNorm_coefficient_ne_top (by positivity : 0 < beta/(40*max (1 : ℝ) T)) hU

private theorem free_input_bound {d L : ℕ} (positiveLayers : 0 < L) {beta : ℝ}
    (betaPositive : 0 < beta) (tau : PositiveLayerWidth) {T : ℝ}
    (timeBudget : (L : ℝ)*(tau.val : ℝ) ≤ T) (previous : ℕ) (f : PhasePoint d → ℝ) :
    bolNormReal (section14IntermediateBeta L beta previous) (fun z => f (freeTransport (-(tau.val : ℝ)) z)) ≤
      section14FreeInputCoefficient d T beta * bolNormReal (Boltzmann.layerBeta L beta previous) f := by
  let U := max (1 : ℝ) T
  have hU : 0 < U := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hL : (0 : ℝ) < L := by exact_mod_cast positiveLayers
  have step : (tau.val : ℝ) ≤ T := by
    have one : (1 : ℝ) ≤ L := by exact_mod_cast positiveLayers
    exact (by nlinarith [NNReal.coe_nonneg tau.val] : (tau.val : ℝ) ≤ (L : ℝ)*(tau.val : ℝ)).trans timeBudget
  have decay : section14IntermediateBeta L beta previous-Boltzmann.layerBeta L beta previous ≤
      -(beta/(40*U)*(tau.val : ℝ)) := by
    rw [section14IntermediateBeta_eq_previous_sub positiveLayers]
    have budget : (L : ℝ)*(tau.val : ℝ) ≤ U := timeBudget.trans (le_max_right _ _)
    have scaled : beta/(40*U)*(tau.val : ℝ) ≤ beta/(40*(L : ℝ)) := by
      apply (le_div_iff₀ (by positivity : 0 < 40*(L : ℝ))).mpr
      calc
        _ = beta*((L : ℝ)*(tau.val : ℝ))/U := by field_simp
        _ ≤ beta := (div_le_iff₀ hU).mpr (mul_le_mul_of_nonneg_left budget betaPositive.le)
    linarith
  exact Estimates.bolNorm_freeTransport_le (Estimates.latticeBallsCover_all_dimensions d)
    (by positivity : 0 < beta/(40*U)) tau.property (step.trans (le_max_right _ _)) decay
    (fun z => ENNReal.ofReal |f z|)

/-- The actual finite positive-radius sum, including its order-zero free
input, is Lipschitz with a numerical coefficient independent of the
cutoff and epsilon. Original classes and signed terms are unchanged.
Consumer: (14.13) with the preceding-layer remainder bound, then P6.1. -/
theorem section14_finite_input_replacement_bol_bound (offset : ℕ)
    {d L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
    (largeLayers : beta ≤ 40*(L : ℝ)) (tau : PositiveLayerWidth) {T : ℝ}
    (timeBudget : (L : ℝ)*(tau.val : ℝ) ≤ T) (previous : ℕ) (inRange : previous+1 ≤ L)
    {epsilon : ℝ} (positive : 0 < epsilon) (time : ℝ)
    (f g : PhasePoint d → ℝ) (mf : Measurable f) (mg : Measurable g)
    (R D : ℝ≥0∞) (finite : R ≠ ⊤)
    (bf : bolNormReal (Boltzmann.layerBeta L beta previous) f ≤ R)
    (bg : bolNormReal (Boltzmann.layerBeta L beta previous) g ≤ R)
    (bd : bolNormReal (Boltzmann.layerBeta L beta previous) (fun z => f z-g z) ≤ D)
    (smallTime : 16384*R.toReal*section14FirstLayerTreeConstant d T beta * Real.sqrt (tau.val : ℝ) ≤ 1/2) :
    bolNormReal (section14IntermediateBeta L beta previous) (fun phase =>
      section14FinitePositiveTreeApproximation offset epsilon tau time f (freeTransport (-(tau.val : ℝ)) phase) -
      section14FinitePositiveTreeApproximation offset epsilon tau time g (freeTransport (-(tau.val : ℝ)) phase)) ≤
      (section14FreeInputCoefficient d T beta+1)*D := by
  let ratio := 16384*R.toReal*section14FirstLayerTreeConstant d T beta * Real.sqrt (tau.val : ℝ)
  have nonnegative : 0 ≤ ratio := by
    have ancestor := ActualAncestorWeightSummability.ancestorWeightConstant_nonneg
    dsimp only [ratio]
    unfold section14FirstLayerTreeConstant Estimates.section14FirstLayerSpatialConstant
    positivity
  let terms := fun (i : Fin offset) (phase : PhasePoint d) =>
    section14PositiveTreeClassIntegralCoefficient (i.val+1) epsilon tau time f (freeTransport (-(tau.val : ℝ)) phase) -
    section14PositiveTreeClassIntegralCoefficient (i.val+1) epsilon tau time g (freeTransport (-(tau.val : ℝ)) phase)
  have each (i : Fin offset) := section14_actual_class_coefficient_input_replacement (i.val+1) hd positiveLayers betaPositive
    largeLayers tau timeBudget previous inRange positive time f g mf mg R D finite bf bg bd
  have sumBound : bolNormReal (section14IntermediateBeta L beta previous) (fun phase => ∑ i : Fin offset, terms i phase) ≤ D := by
    apply (signed_bol_sum_le _ terms).trans
    calc
      _ ≤ ∑ i : Fin offset, D*ENNReal.ofReal (ratio^(i.val+1)) := Finset.sum_le_sum (fun i _ => each i)
      _ = D*ENNReal.ofReal (∑ i : Fin offset, ratio^(i.val+1)) := by
        rw [← Finset.mul_sum,← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      _ ≤ D*1 := mul_le_mul' le_rfl (by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (finite_geometric_tail_le_one nonnegative smallTime offset))
      _ = _ := mul_one D
  have freeBound := (free_input_bound positiveLayers betaPositive tau timeBudget previous (fun z => f z-g z)).trans
    (mul_le_mul' le_rfl bd)
  have triangle := section14_bolNormReal_add_le (section14IntermediateBeta L beta previous)
    (fun phase => f (freeTransport (-(tau.val : ℝ)) phase)-g (freeTransport (-(tau.val : ℝ)) phase))
    (fun phase => ∑ i : Fin offset, terms i phase)
  have joined := triangle.trans (add_le_add freeBound sumBound)
  have identity (phase : PhasePoint d) :
      section14FinitePositiveTreeApproximation offset epsilon tau time f (freeTransport (-(tau.val : ℝ)) phase) -
      section14FinitePositiveTreeApproximation offset epsilon tau time g (freeTransport (-(tau.val : ℝ)) phase) =
      (f (freeTransport (-(tau.val : ℝ)) phase)-g (freeTransport (-(tau.val : ℝ)) phase)) + ∑ i : Fin offset, terms i phase := by
    unfold section14FinitePositiveTreeApproximation
    dsimp only [terms]
    rw [Finset.sum_sub_distrib]
    ring
  simp_rw [identity]
  exact joined.trans_eq (by ring)

end
end Boltzmann.Molecule
