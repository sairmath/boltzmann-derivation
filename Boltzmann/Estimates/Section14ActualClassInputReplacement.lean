module

public import Boltzmann.Estimates.Section14SignedTreeInputReplacement
public import Boltzmann.Estimates.Section14ActualClassDiameterRate

/-! # Equation (14.13): input replacement over the actual original tree classes -/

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



/-- The existing original-class count and the actual n+1 input slots
produce an exponential factor independent of the cutoff. The literal
input difference occurs once, retaining its full Bol norm. Consumer:
the finite leading input replacement (14.13), then P6.1/Theorem 1. -/
theorem section14_actual_class_coefficient_input_replacement (n : ℕ)
    {d L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
    (largeLayers : beta ≤ 40*(L : ℝ)) (tau : PositiveLayerWidth) {T : ℝ}
    (timeBudget : (L : ℝ)*(tau.val : ℝ) ≤ T) (previous : ℕ) (inRange : previous+1 ≤ L)
    {epsilon : ℝ} (positive : 0 < epsilon) (time : ℝ)
    (f g : PhasePoint d → ℝ) (mf : Measurable f) (mg : Measurable g)
    (R D : ℝ≥0∞) (finite : R ≠ ⊤)
    (bf : bolNormReal (Boltzmann.layerBeta L beta previous) f ≤ R)
    (bg : bolNormReal (Boltzmann.layerBeta L beta previous) g ≤ R)
    (bd : bolNormReal (Boltzmann.layerBeta L beta previous) (fun z => f z-g z) ≤ D) :
    bolNormReal (section14IntermediateBeta L beta previous) (fun phase =>
      section14PositiveTreeClassIntegralCoefficient n epsilon tau time f (freeTransport (-(tau.val : ℝ)) phase) -
      section14PositiveTreeClassIntegralCoefficient n epsilon tau time g (freeTransport (-(tau.val : ℝ)) phase)) ≤
      D * ENNReal.ofReal ((16384*R.toReal*section14FirstLayerTreeConstant d T beta * Real.sqrt (tau.val : ℝ))^n) := by
  letI := section14DescendantTreeClass_finite n
  letI : Fintype (Section14DescendantTreeClass n) := Fintype.ofFinite _
  let K := section14FirstLayerTreeConstant d T beta * Real.sqrt (tau.val : ℝ)
  have hK : 0 ≤ K := by
    have ancestor := ActualAncestorWeightSummability.ancestorWeightConstant_nonneg
    dsimp only [K]
    unfold section14FirstLayerTreeConstant Estimates.section14FirstLayerSpatialConstant
    positivity
  have slots : ((n+1 : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal ((2 : ℝ)^n) := by
    rw [ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat]
    exact_mod_cast Nat.succ_le_of_lt (show n < 2^n from Nat.lt_two_pow_self)
  have normSum : R+R = ENNReal.ofReal (2*R.toReal) := by
    rw [two_mul,ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,ENNReal.ofReal_toReal finite]
  have one (treeClass : Section14DescendantTreeClass n) :
      bolNormReal (section14IntermediateBeta L beta previous) (fun phase =>
        section14TreeClassSignedPositiveInput treeClass epsilon tau time f (freeTransport (-(tau.val : ℝ)) phase) -
        section14TreeClassSignedPositiveInput treeClass epsilon tau time g (freeTransport (-(tau.val : ℝ)) phase)) ≤
        D*ENNReal.ofReal ((4*R.toReal*K)^n) := by
    have raw := treeClass.out.2.canonicalSignedPositiveInput_difference_bol_bound hd positiveLayers betaPositive largeLayers
      tau timeBudget previous inRange positive time f g mf mg R D finite bf bg bd
    apply raw.trans
    calc
      _ ≤ ENNReal.ofReal (K^n)*ENNReal.ofReal ((2 : ℝ)^n)*D*(R+R)^n := by gcongr
      _ = D*ENNReal.ofReal ((4*R.toReal*K)^n) := by
        rw [normSum,← ENNReal.ofReal_pow (by positivity : 0 ≤ 2*R.toReal)]
        calc
          _ = D*(ENNReal.ofReal (K^n)*ENNReal.ofReal ((2 : ℝ)^n)*ENNReal.ofReal ((2*R.toReal)^n)) := by ring
          _ = D*ENNReal.ofReal ((K^n*(2 : ℝ)^n)*(2*R.toReal)^n) := by
            rw [ENNReal.ofReal_mul (by positivity : 0 ≤ K^n*(2 : ℝ)^n),ENNReal.ofReal_mul (by positivity : 0 ≤ K^n)]
          _ = _ := by
            rw [← mul_pow,← mul_pow]
            congr 2
            congr 1
            ring
  have count : (Nat.card (Section14DescendantTreeClass n) : ℝ≥0∞) ≤ ENNReal.ofReal ((4096 : ℝ)^n) := by
    rw [ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat]
    exact_mod_cast section14OriginalTreeClass_card_le_exponential n
  calc
    _ = bolNormReal (section14IntermediateBeta L beta previous) (fun phase =>
        ∑ treeClass : Section14DescendantTreeClass n,
          (section14TreeClassSignedPositiveInput treeClass epsilon tau time f (freeTransport (-(tau.val : ℝ)) phase) -
            section14TreeClassSignedPositiveInput treeClass epsilon tau time g (freeTransport (-(tau.val : ℝ)) phase))) := by
      congr 1
      funext phase
      exact (Finset.sum_sub_distrib _ _).symm
    _ ≤ ∑ treeClass : Section14DescendantTreeClass n, bolNormReal (section14IntermediateBeta L beta previous) (fun phase =>
        section14TreeClassSignedPositiveInput treeClass epsilon tau time f (freeTransport (-(tau.val : ℝ)) phase) -
        section14TreeClassSignedPositiveInput treeClass epsilon tau time g (freeTransport (-(tau.val : ℝ)) phase)) := signed_bol_sum_le _ _
    _ ≤ ∑ _ : Section14DescendantTreeClass n, D*ENNReal.ofReal ((4*R.toReal*K)^n) :=
      Finset.sum_le_sum (fun treeClass _ => one treeClass)
    _ = (Nat.card (Section14DescendantTreeClass n) : ℝ≥0∞)*(D*ENNReal.ofReal ((4*R.toReal*K)^n)) := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
    _ ≤ ENNReal.ofReal ((4096 : ℝ)^n)*(D*ENNReal.ofReal ((4*R.toReal*K)^n)) := mul_le_mul' count le_rfl
    _ = _ := by
      rw [mul_left_comm,← ENNReal.ofReal_mul (by positivity : 0 ≤ (4096 : ℝ)^n),← mul_pow]
      congr 2
      congr 1
      dsimp only [K]
      ring

end
end Boltzmann.Molecule
