module

public import Boltzmann.Estimates.Section14ActualNativeLayerCaps
public import Boltzmann.Estimates.Section14UniformLeadingComparison

/-!
# The actual natural source's SAME-q leading comparison

The finite cutoff is read from the original Proposition 3.25 parameter
record. Its cap is never identified with the unrounded real scale.
The real scale supplies an upper diameter bound, while the independently
proved natural cutoff tail pays the omitted orders. The original arbitrary
finite-order diameter, series tail and input replacement estimates are
used without changing their coefficients or the preceding-layer error.
All numerical thresholds precede the original physical parameter record,
its width, the common solution representative, and the previous input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Kinetic
open scoped ENNReal BigOperators

noncomputable section

private theorem native_bolNormReal_add_le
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

private theorem uniform_actualNative_finite_approximation
    (d : ℕ) (hd : 2 ≤ d) (T beta : ℝ) (betaPositive : 0 < beta)
    (R : ℝ≥0∞) (finite : R ≠ ⊤) :
    ∃ L₀ : ℕ, 0 < L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∃ epsilon₀ : ℝ, 0 < epsilon₀ ∧
      ∀ (parameters : Proposition325Parameters), parameters.DimensionCompatible d →
      parameters.L = L → parameters.epsilon ≤ epsilon₀ →
      (L : ℝ) * (parameters.tau.val : ℝ) ≤ T →
      ∀ (initial : NonnegativePhaseDensity d) (q : TimeDependentDensity d),
      FiniteIntervalClassicalBoltzmannSolution T initial q →
      Measurable (fun p : {s : ℝ // s ∈ paperSolutionTimeInterval T} × PhasePoint d => q p.1.val p.2) →
      (∀ s ∈ paperSolutionTimeInterval T, ∀ v : Velocity d, Continuous (fun x : Position d => q s (x,v))) →
      (∀ s ∈ paperSolutionTimeInterval T, ∀ z : PhasePoint d,
        DifferentiableAt ℝ (fun x : Position d => (q s (x,z.2)).toReal) z.1) →
      (∀ s ∈ paperSolutionTimeInterval T,
        bolNorm beta (q s) + bolNorm beta (fun z : PhasePoint d => ENNReal.ofReal
          ‖gradient (fun x : Position d => (q s (x,z.2)).toReal) z.1‖) ≤ R) →
      ∀ previous : ℕ, previous + 1 ≤ L →
      let epsilon := parameters.epsilon
      let tau := parameters.tau
      let count := section14PaperTreeOrderCount (parameters.Lambda (previous + 1) : ℝ)
      let input := fun z : PhasePoint d => (q ((previous : ℝ) * (tau.val : ℝ)) z).toReal
      bolNormReal (section14IntermediateBeta L beta previous) (fun phase =>
        section14FinitePositiveTreeApproximation count epsilon tau (tau.val : ℝ) input
          (freeTransport (-(tau.val : ℝ)) phase) -
        (q (((previous + 1 : ℕ) : ℝ) * (tau.val : ℝ)) phase).toReal) ≤
        ENNReal.ofReal (Real.sqrt epsilon + epsilon) := by
  obtain ⟨L₁,hL₁,seriesBudget⟩ := section14_exists_large_layer_budget d T betaPositive R.toReal
  obtain ⟨L₂,_hL₂,diameterBudget⟩ := section14_exists_large_diameter_layer_budget d T beta R
  refine ⟨max L₁ L₂,hL₁.trans_le (le_max_left _ _),?_⟩
  intro L hL
  have first : L₁ ≤ L := (le_max_left _ _).trans hL
  have second : L₂ ≤ L := (le_max_right _ _).trans hL
  have positiveLayers : 0 < L := hL₁.trans_le first
  obtain ⟨epsilon₁,hε₁,displacementBudget⟩ := section14_exists_actualScale_diameter_budget d L (by omega : 1 ≤ d)
  obtain ⟨epsilon₂,hε₂,tailBudget⟩ := section14_exists_actualNative_cutoff_tail_budget d L hd R.toReal ENNReal.toReal_nonneg
  refine ⟨min epsilon₁ (min epsilon₂ (Real.exp (-2))),
    lt_min hε₁ (lt_min hε₂ (Real.exp_pos _)),?_⟩
  intro parameters compatible sameLayers small timeBudget initial q solution joint spatial differentiable jointBound
    previous inRange epsilon tau count input
  have positive : 0 < epsilon := parameters.epsilon_positive
  have hdPositive : 0 < d := by omega
  have sourceIndex : previous + 1 ≤ parameters.L := by simpa only [sameLayers] using inRange
  have eps₁ := small.trans (min_le_left _ _)
  have eps₂ : epsilon ≤ epsilon₂ := (small.trans (min_le_right _ _)).trans (min_le_left _ _)
  have countLe : count ≤ parameters.Lambda (previous + 1) := by
    dsimp only [count, section14PaperTreeOrderCount]
    exact (Nat.sub_le _ _).trans (Nat.ceil_le.mpr (by linarith))
  have capBound := section14_actualNativeLambda_le_real parameters compatible sourceIndex
  have countBound : (count : ℝ) ≤
      (Section10.RealScaleSequence.ofParameters d L epsilon).Lambda (previous + 1) := by
    have natural : (count : ℝ) ≤ (parameters.Lambda (previous + 1) : ℝ) := by exact_mod_cast countLe
    exact natural.trans (by simpa only [sameLayers] using capBound)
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
  have finiteDifference := section14_finite_actual_diameter_rate count hdPositive positiveLayers betaPositive largeLayers tau timeBudget
    previous inRange positive displacement input measurable derivative R finite inputBound gradientBound
    (diameterBudget L second tau timeBudget) (tau.val : ℝ)
  have zeroRemainder := section14_finite_zero_remainder_bol_bound hdPositive positiveLayers betaPositive largeLayers tau timeBudget
    previous inRange (tau.val : ℝ) input measurable (fun v => (derivative v).continuous) inputFinite rSmall count
  have tailScalar := geometric_cap hH hHR hr rHalf (count+1)
  have tailSmall := tailScalar.trans
    (tailBudget parameters compatible sameLayers eps₂ (previous + 1) inRange)
  have tailNorm := zeroRemainder.trans (ENNReal.ofReal_le_ofReal tailSmall)
  have normBound (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T) : bolNorm beta (q s) ≤ ENNReal.ofReal R.toReal := by
    rw [ENNReal.ofReal_toReal finite]
    exact (le_add_right le_rfl).trans (jointBound s hs)
  have identity (phase : PhasePoint d) : section14ActualTreeSeries tau (tau.val : ℝ) input
      (freeTransport (-(tau.val : ℝ)) phase) = (q (((previous+1 : ℕ) : ℝ)*(tau.val : ℝ)) phase).toReal := by
    have actual := section14ActualTreeSeries_eq_sameRepresentativeLayer hdPositive positiveLayers betaPositive largeLayers tau timeBudget
      previous inRange solution joint spatial ENNReal.toReal_nonneg normBound unitTime weightTime treeTime comparisonTime
      (tau.val : ℝ) ⟨NNReal.coe_nonneg _,le_rfl⟩ (freeTransport (-(tau.val : ℝ)) phase)
    have timeEq : (previous : ℝ)*(tau.val : ℝ)+(tau.val : ℝ) = ((previous+1 : ℕ) : ℝ)*(tau.val : ℝ) := by push_cast; ring
    simpa only [← freeTransport_add, add_neg_cancel, freeTransport_zero,timeEq] using actual
  have triangle := native_bolNormReal_add_le (section14IntermediateBeta L beta previous)
    (fun phase => section14FinitePositiveTreeApproximation count epsilon tau (tau.val : ℝ) input (freeTransport (-(tau.val : ℝ)) phase) -
      section14FiniteZeroTreeApproximation count tau (tau.val : ℝ) input (freeTransport (-(tau.val : ℝ)) phase))
    (fun phase => section14FiniteZeroTreeApproximation count tau (tau.val : ℝ) input (freeTransport (-(tau.val : ℝ)) phase) -
      section14ActualTreeSeries tau (tau.val : ℝ) input (freeTransport (-(tau.val : ℝ)) phase))
  simp only [sub_add_sub_cancel, identity] at triangle
  simp only [identity] at tailNorm
  exact triangle.trans ((add_le_add finiteDifference tailNorm).trans_eq
    (ENNReal.ofReal_add (Real.sqrt_nonneg epsilon) positive.le).symm)


/-- The same original parameter record's natural-cutoff finite leading
expression is within the one-fifth current-layer budget of the SAME q.
All thresholds precede the physical parameters and time. Only the strictly
previous-layer input error is consumed; no cutoff, tail, realization or
current-layer error bound is supplied as a premise. -/
theorem section14_exists_uniform_actualNative_leading_comparison
    (d : ℕ) (hd : 2 ≤ d) (T beta : ℝ) (betaPositive : 0 < beta)
    (R : ℝ≥0∞) (finite : R ≠ ⊤) :
    ∃ L₀ : ℕ, 0 < L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∃ epsilon₀ : ℝ, 0 < epsilon₀ ∧
      ∀ (parameters : Proposition325Parameters), parameters.DimensionCompatible d →
      parameters.L = L → parameters.epsilon ≤ epsilon₀ →
      (L : ℝ) * (parameters.tau.val : ℝ) ≤ T →
      ∀ (initial : NonnegativePhaseDensity d) (q : TimeDependentDensity d),
      FiniteIntervalClassicalBoltzmannSolution T initial q →
      Measurable (fun p : {s : ℝ // s ∈ paperSolutionTimeInterval T} × PhasePoint d => q p.1.val p.2) →
      (∀ s ∈ paperSolutionTimeInterval T, ∀ v : Velocity d, Continuous (fun x : Position d => q s (x,v))) →
      (∀ s ∈ paperSolutionTimeInterval T, ∀ z : PhasePoint d,
        DifferentiableAt ℝ (fun x : Position d => (q s (x,z.2)).toReal) z.1) →
      (∀ s ∈ paperSolutionTimeInterval T,
        bolNorm beta (q s) + bolNorm beta (fun z : PhasePoint d => ENNReal.ofReal
          ‖gradient (fun x : Position d => (q s (x,z.2)).toReal) z.1‖) ≤ R) →
      ∀ previous : ℕ, previous + 1 ≤ L →
      ∀ g : PhasePoint d → ℝ, Measurable g →
      bolNormReal (Boltzmann.layerBeta L beta previous) (fun z =>
        g z - (q ((previous : ℝ) * (parameters.tau.val : ℝ)) z).toReal) ≤
        ENNReal.ofReal (parameters.epsilon ^ (Boltzmann.layerTheta L d previous)) →
      let epsilon := parameters.epsilon
      let tau := parameters.tau
      let count := section14PaperTreeOrderCount (parameters.Lambda (previous + 1) : ℝ)
      bolNormReal (Boltzmann.layerBeta L beta (previous + 1)) (fun phase =>
        section14FinitePositiveTreeApproximation count epsilon tau (tau.val : ℝ) g
          (freeTransport (-(tau.val : ℝ)) phase) -
        (q (((previous + 1 : ℕ) : ℝ) * (tau.val : ℝ)) phase).toReal) ≤
        ENNReal.ofReal (epsilon ^ (Boltzmann.layerTheta L d (previous + 1)) / 5) := by
  let totalR := R+1
  have totalFinite : totalR ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨finite,by simp⟩
  let C := section14FreeInputCoefficient d T beta+1
  have finiteC : C ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨section14FreeInputCoefficient_ne_top d T betaPositive,by simp⟩
  obtain ⟨L₁,hL₁,approximationBudget⟩ := uniform_actualNative_finite_approximation d hd T beta betaPositive R finite
  obtain ⟨L₂,_hL₂,replacementBudget⟩ := section14_exists_large_layer_budget d T betaPositive (4*totalR.toReal)
  refine ⟨max L₁ L₂,hL₁.trans_le (le_max_left _ _),?_⟩
  intro L hL
  have first : L₁ ≤ L := (le_max_left _ _).trans hL
  have second : L₂ ≤ L := (le_max_right _ _).trans hL
  have positiveLayers : 0 < L := hL₁.trans_le first
  obtain ⟨epsilon₁,positive₁,approximation⟩ := approximationBudget L first
  obtain ⟨epsilon₂,positive₂,allocation⟩ := section14_exists_leading_error_budget d L positiveLayers C.toReal
  refine ⟨min epsilon₁ (min epsilon₂ 1),lt_min positive₁ (lt_min positive₂ (by norm_num)),?_⟩
  intro parameters compatible sameLayers small timeBudget initial q solution joint spatial differentiable jointBound
    previous inRange g mg error epsilon tau count
  have positive : 0 < epsilon := parameters.epsilon_positive
  have hdPositive : 0 < d := by omega
  have eps₁ := small.trans (min_le_left _ _)
  have eps₂ : epsilon ≤ epsilon₂ := (small.trans (min_le_right _ _)).trans (min_le_left _ _)
  have epsOne : epsilon ≤ 1 := (small.trans (min_le_right _ _)).trans (min_le_right _ _)
  let input := fun z : PhasePoint d => (q ((previous : ℝ)*(tau.val : ℝ)) z).toReal
  obtain ⟨measurable,_derivative,inputBound,_gradientBound⟩ := section14_sameRepresentative_input_bounds
    betaPositive.le tau timeBudget previous inRange solution differentiable jointBound
  have powerSmall : epsilon^(Boltzmann.layerTheta L d previous) ≤ 1 :=
    Real.rpow_le_one positive.le epsOne (Boltzmann.layerTheta_pos (by omega : previous ≤ L) d).le
  have gBound : bolNormReal (Boltzmann.layerBeta L beta previous) g ≤ totalR := by
    have triangle := native_bolNormReal_add_le (Boltzmann.layerBeta L beta previous) (fun z => g z-input z) input
    simp only [sub_add_cancel] at triangle
    have bound := triangle.trans (add_le_add error inputBound)
    apply bound.trans
    have one : ENNReal.ofReal (epsilon^(Boltzmann.layerTheta L d previous)) ≤ 1 := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal powerSmall
    exact (add_le_add one (le_rfl : R ≤ R)).trans_eq (add_comm 1 R)
  have qBound : bolNormReal (Boltzmann.layerBeta L beta previous) input ≤ totalR := inputBound.trans (le_add_right le_rfl)
  obtain ⟨largeLayers,timeConditions⟩ := replacementBudget L second
  obtain ⟨_unitTime,_weightTime,treeTime,_comparisonTime⟩ := timeConditions tau timeBudget
  have ratioSmall : 16384*totalR.toReal*section14FirstLayerTreeConstant d T beta*Real.sqrt (tau.val : ℝ) ≤ 1/2 := by
    nlinarith [treeTime]
  have replacement := section14_finite_input_replacement_bol_bound count hdPositive positiveLayers betaPositive largeLayers tau timeBudget
    previous inRange positive (tau.val : ℝ) g input mg measurable totalR
    (ENNReal.ofReal (epsilon^(Boltzmann.layerTheta L d previous))) totalFinite gBound qBound error ratioSmall
  have approximationBound := approximation parameters compatible sameLayers eps₁ timeBudget initial q solution joint spatial differentiable jointBound previous inRange
  have triangle := native_bolNormReal_add_le (section14IntermediateBeta L beta previous)
    (fun phase => section14FinitePositiveTreeApproximation count epsilon tau (tau.val : ℝ) g (freeTransport (-(tau.val : ℝ)) phase) -
      section14FinitePositiveTreeApproximation count epsilon tau (tau.val : ℝ) input (freeTransport (-(tau.val : ℝ)) phase))
    (fun phase => section14FinitePositiveTreeApproximation count epsilon tau (tau.val : ℝ) input (freeTransport (-(tau.val : ℝ)) phase) -
      (q (((previous+1 : ℕ) : ℝ)*(tau.val : ℝ)) phase).toReal)
  simp only [sub_add_sub_cancel] at triangle
  have joined := triangle.trans (add_le_add replacement approximationBound)
  have budget : C*ENNReal.ofReal (epsilon^(Boltzmann.layerTheta L d previous)) + ENNReal.ofReal (Real.sqrt epsilon+epsilon) ≤
      ENNReal.ofReal (epsilon^(Boltzmann.layerTheta L d (previous+1))/5) := by
    rw [← ENNReal.ofReal_toReal finiteC,← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_add (by positivity : 0 ≤ C.toReal*epsilon^(Boltzmann.layerTheta L d previous))
        (by positivity : 0 ≤ Real.sqrt epsilon+epsilon)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [add_assoc] using allocation epsilon positive eps₂ previous inRange
  have currentWeight : Boltzmann.layerBeta L beta (previous+1) ≤ section14IntermediateBeta L beta previous := by
    have ordered := Boltzmann.layerBeta_anti (L := L) (Nat.le_succ previous) betaPositive.le
    unfold section14IntermediateBeta
    linarith
  exact (bolNorm_mono_beta currentWeight _).trans (joined.trans budget)


end

end Boltzmann.Molecule
