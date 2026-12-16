module

public import Boltzmann.Estimates.Section14FiniteZeroRemainder
public import Boltzmann.Estimates.Section14SameRepresentativeFiniteApproximation
public import Boltzmann.Estimates.Section14ActualCutoffTailBudget
public import Boltzmann.Estimates.Section14DiameterLayerBudget
public import Boltzmann.Estimates.Section14LayerTimeChoice

/-! # P14.4--P14.5: uniform actual finite leading approximation of the SAME solution -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory Kinetic
open scoped ENNReal BigOperators
noncomputable section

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


private theorem geometric_cap {H R r : ℝ} (hH : 0 ≤ H) (hHR : H ≤ R)
    (hr : 0 ≤ r) (small : r ≤ 1/2) (N : ℕ) :
    H*r^N/(1-r) ≤ 2*R*(1/2 : ℝ)^N := by
  have hR : 0 ≤ R := hH.trans hHR
  have numerator : H*r^N ≤ R*(1/2 : ℝ)^N :=
    mul_le_mul hHR (pow_le_pow_left₀ hr small N) (pow_nonneg hr N) hR
  calc
    _ ≤ R*(1/2 : ℝ)^N/(1-r) := div_le_div_of_nonneg_right numerator (by linarith)
    _ ≤ R*(1/2 : ℝ)^N/(1/2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    _ = _ := by ring

/-- Numerical L0 and epsilon0 are selected before the target time, initial
data, solution and layer. The actual positive-radius finite tree sum uses
precisely 1<=n<Lambda_current-1 and the SAME q's actual previous slice.
Its shifted Bol distance from q at the current layer is <=sqrt(epsilon)+epsilon.
All series identities, finite comparisons and tail estimates are produced
from the genuine q fields supplied by the original-source theorem.
Consumer: leading comparison (14.27), then P6.1/Theorem 1. -/
theorem section14_exists_uniform_sameRepresentative_finite_approximation
    (d : ℕ) (hd : 0 < d) (T beta : ℝ) (betaPositive : 0 < beta)
    (R : ℝ≥0∞) (finite : R ≠ ⊤) :
    ∃ L₀ : ℕ, 0 < L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∃ epsilon₀ : ℝ, 0 < epsilon₀ ∧ ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilon₀ →
      ∀ tau : PositiveLayerWidth, (L : ℝ)*(tau.val : ℝ) ≤ T →
      ∀ (initial : NonnegativePhaseDensity d) (q : TimeDependentDensity d),
      FiniteIntervalClassicalBoltzmannSolution T initial q →
      Measurable (fun p : {s : ℝ // s ∈ paperSolutionTimeInterval T} × PhasePoint d => q p.1.val p.2) →
      (∀ s ∈ paperSolutionTimeInterval T, ∀ v : Velocity d, Continuous (fun x : Position d => q s (x,v))) →
      (∀ s ∈ paperSolutionTimeInterval T, ∀ z : PhasePoint d,
        DifferentiableAt ℝ (fun x : Position d => (q s (x,z.2)).toReal) z.1) →
      (∀ s ∈ paperSolutionTimeInterval T,
        bolNorm beta (q s) + bolNorm beta (fun z : PhasePoint d => ENNReal.ofReal
          ‖gradient (fun x : Position d => (q s (x,z.2)).toReal) z.1‖) ≤ R) →
      ∀ previous : ℕ, previous+1 ≤ L →
      let Lambda := (Section10.RealScaleSequence.ofParameters d L epsilon).Lambda (previous+1)
      let count := section14PaperTreeOrderCount Lambda
      let input := fun z : PhasePoint d => (q ((previous : ℝ)*(tau.val : ℝ)) z).toReal
      bolNormReal (section14IntermediateBeta L beta previous) (fun phase =>
        section14FinitePositiveTreeApproximation count epsilon tau (tau.val : ℝ) input (freeTransport (-(tau.val : ℝ)) phase) -
        (q (((previous+1 : ℕ) : ℝ)*(tau.val : ℝ)) phase).toReal) ≤
        ENNReal.ofReal (Real.sqrt epsilon+epsilon) := by
  obtain ⟨L₁,hL₁,seriesBudget⟩ := section14_exists_large_layer_budget d T betaPositive R.toReal
  obtain ⟨L₂,_hL₂,diameterBudget⟩ := section14_exists_large_diameter_layer_budget d T beta R
  refine ⟨max L₁ L₂,hL₁.trans_le (le_max_left _ _),?_⟩
  intro L hL
  have first : L₁ ≤ L := (le_max_left _ _).trans hL
  have second : L₂ ≤ L := (le_max_right _ _).trans hL
  have positiveLayers : 0 < L := hL₁.trans_le first
  obtain ⟨epsilon₁,hε₁,displacementBudget⟩ := section14_exists_actualScale_diameter_budget d L hd
  obtain ⟨epsilon₂,hε₂,tailBudget⟩ := section14_exists_actual_cutoff_tail_budget d L hd R.toReal ENNReal.toReal_nonneg
  refine ⟨min epsilon₁ (min epsilon₂ (Real.exp (-2))),
    lt_min hε₁ (lt_min hε₂ (Real.exp_pos _)),?_⟩
  intro epsilon positive small tau timeBudget initial q solution joint spatial differentiable jointBound previous inRange Lambda count input
  have eps₁ := small.trans (min_le_left _ _)
  have eps₂ : epsilon ≤ epsilon₂ := (small.trans (min_le_right _ _)).trans (min_le_left _ _)
  have epsExp : epsilon ≤ Real.exp (-2) := (small.trans (min_le_right _ _)).trans (min_le_right _ _)
  have lambdaLarge : 1 < Lambda := section14_actualLambda_gt_one d L hd positive epsExp (previous+1) inRange
  have countBound : (count : ℝ) ≤ Lambda := (section14PaperTreeOrderCount_lt lambdaLarge).le.trans (by linarith)
  have displacement := displacementBudget epsilon positive eps₁ (previous+1) inRange count countBound
  obtain ⟨largeLayers,timeConditions⟩ := seriesBudget L first
  obtain ⟨unitTime,weightTime,treeTime,comparisonTime⟩ := timeConditions tau timeBudget
  obtain ⟨measurable,derivative,inputBound,gradientBound⟩ := section14_sameRepresentative_input_bounds
    betaPositive.le tau timeBudget previous inRange solution differentiable jointBound
  have inputFinite := ne_top_of_le_ne_top finite inputBound
  let H := (bolNormReal (Boltzmann.layerBeta L beta previous) input).toReal
  let K := section14FirstLayerTreeConstant d T beta * Real.sqrt (tau.val : ℝ)
  let r := 4096*K*H
  have hH : 0 ≤ H := ENNReal.toReal_nonneg
  have hHR : H ≤ R.toReal := ENNReal.toReal_mono finite inputBound
  have hK : 0 ≤ K := by
    have ancestor := ActualAncestorWeightSummability.ancestorWeightConstant_nonneg
    dsimp only [K]
    unfold section14FirstLayerTreeConstant Estimates.section14FirstLayerSpatialConstant
    positivity
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have rHalf : r ≤ 1/2 := (mul_le_mul_of_nonneg_left hHR (by positivity : 0 ≤ 4096*K)).trans treeTime
  have rSmall : r < 1 := by linarith
  have finiteDifference := section14_finite_actual_diameter_rate count hd positiveLayers betaPositive largeLayers tau timeBudget
    previous inRange positive displacement input measurable derivative R finite inputBound gradientBound
    (diameterBudget L second tau timeBudget) (tau.val : ℝ)
  have zeroRemainder := section14_finite_zero_remainder_bol_bound hd positiveLayers betaPositive largeLayers tau timeBudget
    previous inRange (tau.val : ℝ) input measurable (fun v => (derivative v).continuous) inputFinite rSmall count
  have countEq : count+1 = ⌈Lambda-1⌉₊ := by
    have positiveCeil : 0 < ⌈Lambda-1⌉₊ := Nat.ceil_pos.mpr (by linarith)
    dsimp only [count,section14PaperTreeOrderCount]
    omega
  have tailScalar := geometric_cap hH hHR hr rHalf (count+1)
  rw [countEq] at tailScalar zeroRemainder
  have tailSmall := tailScalar.trans (tailBudget epsilon positive eps₂ (previous+1) inRange)
  have tailNorm := zeroRemainder.trans (ENNReal.ofReal_le_ofReal tailSmall)
  have normBound (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T) : bolNorm beta (q s) ≤ ENNReal.ofReal R.toReal := by
    rw [ENNReal.ofReal_toReal finite]
    exact (le_add_right le_rfl).trans (jointBound s hs)
  have identity (phase : PhasePoint d) : section14ActualTreeSeries tau (tau.val : ℝ) input
      (freeTransport (-(tau.val : ℝ)) phase) = (q (((previous+1 : ℕ) : ℝ)*(tau.val : ℝ)) phase).toReal := by
    have actual := section14ActualTreeSeries_eq_sameRepresentativeLayer hd positiveLayers betaPositive largeLayers tau timeBudget
      previous inRange solution joint spatial ENNReal.toReal_nonneg normBound unitTime weightTime treeTime comparisonTime
      (tau.val : ℝ) ⟨NNReal.coe_nonneg _,le_rfl⟩ (freeTransport (-(tau.val : ℝ)) phase)
    have timeEq : (previous : ℝ)*(tau.val : ℝ)+(tau.val : ℝ) = ((previous+1 : ℕ) : ℝ)*(tau.val : ℝ) := by push_cast; ring
    simpa only [← freeTransport_add, add_neg_cancel, freeTransport_zero,timeEq] using actual
  have triangle := section14_bolNormReal_add_le (section14IntermediateBeta L beta previous)
    (fun phase => section14FinitePositiveTreeApproximation count epsilon tau (tau.val : ℝ) input (freeTransport (-(tau.val : ℝ)) phase) -
      section14FiniteZeroTreeApproximation count tau (tau.val : ℝ) input (freeTransport (-(tau.val : ℝ)) phase))
    (fun phase => section14FiniteZeroTreeApproximation count tau (tau.val : ℝ) input (freeTransport (-(tau.val : ℝ)) phase) -
      section14ActualTreeSeries tau (tau.val : ℝ) input (freeTransport (-(tau.val : ℝ)) phase))
  simp only [sub_add_sub_cancel, identity] at triangle
  simp only [identity] at tailNorm
  exact triangle.trans ((add_le_add finiteDifference tailNorm).trans_eq
    (ENNReal.ofReal_add (Real.sqrt_nonneg epsilon) positive.le).symm)

end
end Boltzmann.Molecule
