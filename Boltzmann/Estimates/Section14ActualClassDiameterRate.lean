module

public import Boltzmann.Estimates.Section14SignedTreeDiameterRate
public import Boltzmann.Estimates.Section14ActualTreeSeries

/-! # P14.5: sum the diameter error over the actual original tree classes -/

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


/-- The literal signed positive-radius original-class coefficient, using
exactly the same quotient family as the proved zero-radius series. -/
def section14PositiveTreeClassIntegralCoefficient {d : ℕ} (n : ℕ) (epsilon : ℝ)
    (tau : PositiveLayerWidth) (time : ℝ) (input : PhasePoint d → ℝ) (root : PhasePoint d) : ℝ :=
  section14TreeClassSum n (fun treeClass => section14TreeClassSignedPositiveInput treeClass epsilon tau time input root)

/-- The actual finite original-class sum costs the already proved 4096^n
class count. Both the positive and zero coefficients retain all overlap
signs, original representatives and root coordinates. Consumer: the finite
leading approximation in P14.5, then P6.1/Theorem 1. -/
theorem section14_actual_class_coefficient_diameter_rate (n : ℕ)
    {d L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
    (largeLayers : beta ≤ 40*(L : ℝ)) (tau : PositiveLayerWidth) {T : ℝ}
    (timeBudget : (L : ℝ)*(tau.val : ℝ) ≤ T) (previous : ℕ) (inRange : previous+1 ≤ L)
    {epsilon : ℝ} (positive : 0 < epsilon) (smallDiameter : (n : ℝ)*epsilon ≤ 1)
    (input : PhasePoint d → ℝ) (measurable : Measurable input)
    (differentiable : ∀ v : Velocity d, Differentiable ℝ (fun x : Position d => input (x,v)))
    (R : ℝ≥0∞) (finite : R ≠ ⊤)
    (inputBound : bolNormReal (Boltzmann.layerBeta L beta previous) input ≤ R)
    (gradientBound : bolNormReal (Boltzmann.layerBeta L beta previous)
      (fun z : PhasePoint d => ‖fderiv ℝ (fun x : Position d => input (x,z.2)) z.1‖) ≤ R)
    (time : ℝ) :
    bolNormReal (section14IntermediateBeta L beta previous) (fun phase =>
      section14PositiveTreeClassIntegralCoefficient n epsilon tau time input (freeTransport (-(tau.val : ℝ)) phase) -
      section14TreeClassIntegralCoefficient n tau time input (freeTransport (-(tau.val : ℝ)) phase)) ≤
      ENNReal.ofReal (Real.sqrt epsilon *
        (4096*section14DiameterTreeConstant d T beta R * Real.sqrt (tau.val : ℝ))^n) := by
  letI := section14DescendantTreeClass_finite n
  letI : Fintype (Section14DescendantTreeClass n) := Fintype.ofFinite _
  let K := section14DiameterTreeConstant d T beta R * Real.sqrt (tau.val : ℝ)
  have kNonnegative : 0 ≤ K := by
    have ancestor := ActualAncestorWeightSummability.ancestorWeightConstant_nonneg
    dsimp only [K]
    unfold section14DiameterTreeConstant section14FirstLayerTreeConstant Estimates.section14FirstLayerSpatialConstant
    positivity
  have one (treeClass : Section14DescendantTreeClass n) :=
    treeClass.out.2.canonicalSignedInput_diameter_rate hd positiveLayers betaPositive largeLayers
      tau timeBudget previous inRange positive smallDiameter input measurable differentiable R finite inputBound gradientBound time
  have count : (Nat.card (Section14DescendantTreeClass n) : ℝ) ≤ (4096 : ℝ)^n := by
    exact_mod_cast section14OriginalTreeClass_card_le_exponential n
  calc
    _ = bolNormReal (section14IntermediateBeta L beta previous) (fun phase =>
        ∑ treeClass : Section14DescendantTreeClass n,
          (section14TreeClassSignedPositiveInput treeClass epsilon tau time input (freeTransport (-(tau.val : ℝ)) phase) -
            section14TreeClassSignedInput treeClass tau time input (freeTransport (-(tau.val : ℝ)) phase))) := by
      congr 1
      funext phase
      exact (Finset.sum_sub_distrib _ _).symm
    _ ≤ ∑ treeClass : Section14DescendantTreeClass n,
        bolNormReal (section14IntermediateBeta L beta previous) (fun phase =>
          section14TreeClassSignedPositiveInput treeClass epsilon tau time input (freeTransport (-(tau.val : ℝ)) phase) -
            section14TreeClassSignedInput treeClass tau time input (freeTransport (-(tau.val : ℝ)) phase)) :=
      signed_bol_sum_le _ _
    _ ≤ ∑ _ : Section14DescendantTreeClass n, ENNReal.ofReal (Real.sqrt epsilon*K^n) :=
      Finset.sum_le_sum (fun treeClass _ => one treeClass)
    _ = ENNReal.ofReal ((Nat.card (Section14DescendantTreeClass n) : ℝ)*(Real.sqrt epsilon*K^n)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    _ ≤ ENNReal.ofReal ((4096 : ℝ)^n*(Real.sqrt epsilon*K^n)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right count (by positivity))
    _ = _ := by
      congr 1
      dsimp only [K]
      rw [mul_pow, mul_pow, mul_pow]
      ring

end
end Boltzmann.Molecule
