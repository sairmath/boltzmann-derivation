module

public import Boltzmann.Estimates.Section14ActualClassDiameterRate

/-! # P14.5: the finite original leading approximation has a uniform diameter error -/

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

/-- The literal input plus the first `offset` positive-order original
positive-radius coefficients; this is the finite sum used in P14.5. -/
def section14FinitePositiveTreeApproximation {d : ℕ} (offset : ℕ) (epsilon : ℝ)
    (tau : PositiveLayerWidth) (time : ℝ) (input : PhasePoint d → ℝ) (root : PhasePoint d) : ℝ :=
  input root + ∑ i : Fin offset,
    section14PositiveTreeClassIntegralCoefficient (i.val+1) epsilon tau time input root

/-- The SAME finite order sum of the existing original zero-tree
coefficients, including the actual order-zero input from P14.4. -/
def section14FiniteZeroTreeApproximation {d : ℕ} (offset : ℕ)
    (tau : PositiveLayerWidth) (time : ℝ) (input : PhasePoint d → ℝ) (root : PhasePoint d) : ℝ :=
  input root + ∑ i : Fin offset, section14TreeClassIntegralCoefficient (i.val+1) tau time input root

/-- Summation over all retained orders costs no additional diameter power:
when the numerical class ratio is at most 1/2, the actual finite positive
approximation differs from the actual finite zero approximation by at
most sqrt(epsilon). Consumer: the leading P14.5/P6.1 approximation. -/
theorem section14_finite_actual_diameter_rate (offset : ℕ)
    {d L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
    (largeLayers : beta ≤ 40*(L : ℝ)) (tau : PositiveLayerWidth) {T : ℝ}
    (timeBudget : (L : ℝ)*(tau.val : ℝ) ≤ T) (previous : ℕ) (inRange : previous+1 ≤ L)
    {epsilon : ℝ} (positive : 0 < epsilon) (smallDiameter : (offset : ℝ)*epsilon ≤ 1)
    (input : PhasePoint d → ℝ) (measurable : Measurable input)
    (differentiable : ∀ v : Velocity d, Differentiable ℝ (fun x : Position d => input (x,v)))
    (R : ℝ≥0∞) (finite : R ≠ ⊤)
    (inputBound : bolNormReal (Boltzmann.layerBeta L beta previous) input ≤ R)
    (gradientBound : bolNormReal (Boltzmann.layerBeta L beta previous)
      (fun z : PhasePoint d => ‖fderiv ℝ (fun x : Position d => input (x,z.2)) z.1‖) ≤ R)
    (smallTime : 4096*section14DiameterTreeConstant d T beta R * Real.sqrt (tau.val : ℝ) ≤ 1/2)
    (time : ℝ) :
    bolNormReal (section14IntermediateBeta L beta previous) (fun phase =>
      section14FinitePositiveTreeApproximation offset epsilon tau time input (freeTransport (-(tau.val : ℝ)) phase) -
      section14FiniteZeroTreeApproximation offset tau time input (freeTransport (-(tau.val : ℝ)) phase)) ≤
      ENNReal.ofReal (Real.sqrt epsilon) := by
  let ratio := 4096*section14DiameterTreeConstant d T beta R * Real.sqrt (tau.val : ℝ)
  have nonnegative : 0 ≤ ratio := by
    have ancestor := ActualAncestorWeightSummability.ancestorWeightConstant_nonneg
    dsimp only [ratio]
    unfold section14DiameterTreeConstant section14FirstLayerTreeConstant Estimates.section14FirstLayerSpatialConstant
    positivity
  have one (i : Fin offset) := section14_actual_class_coefficient_diameter_rate (i.val+1)
    hd positiveLayers betaPositive largeLayers tau timeBudget previous inRange positive
    (le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt i.isLt) positive.le) smallDiameter)
    input measurable differentiable R finite inputBound gradientBound time
  calc
    _ = bolNormReal (section14IntermediateBeta L beta previous) (fun phase => ∑ i : Fin offset,
        (section14PositiveTreeClassIntegralCoefficient (i.val+1) epsilon tau time input (freeTransport (-(tau.val : ℝ)) phase) -
          section14TreeClassIntegralCoefficient (i.val+1) tau time input (freeTransport (-(tau.val : ℝ)) phase))) := by
      congr 1
      funext phase
      unfold section14FinitePositiveTreeApproximation section14FiniteZeroTreeApproximation
      rw [Finset.sum_sub_distrib]
      ring
    _ ≤ ∑ i : Fin offset, bolNormReal (section14IntermediateBeta L beta previous) (fun phase =>
        section14PositiveTreeClassIntegralCoefficient (i.val+1) epsilon tau time input (freeTransport (-(tau.val : ℝ)) phase) -
          section14TreeClassIntegralCoefficient (i.val+1) tau time input (freeTransport (-(tau.val : ℝ)) phase)) :=
      signed_bol_sum_le _ _
    _ ≤ ∑ i : Fin offset, ENNReal.ofReal (Real.sqrt epsilon*ratio^(i.val+1)) :=
      Finset.sum_le_sum (fun i _ => one i)
    _ = ENNReal.ofReal (Real.sqrt epsilon*(∑ i : Fin offset, ratio^(i.val+1))) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), Finset.mul_sum]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      have := mul_le_mul_of_nonneg_left (finite_geometric_tail_le_one nonnegative smallTime offset)
        (Real.sqrt_nonneg epsilon)
      simpa only [mul_one] using this)

end
end Boltzmann.Molecule
