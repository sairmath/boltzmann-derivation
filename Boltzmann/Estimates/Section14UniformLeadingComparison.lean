module

public import Boltzmann.Estimates.Section14UniformSameRepresentativeApproximation
public import Boltzmann.Estimates.Section14FiniteInputReplacement
public import Boltzmann.Estimates.Section14LeadingErrorBudget

/-! # Equation (14.27): the actual finite leading comparison from the preceding-layer error -/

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



/-- Numerical thresholds precede all target times, inputs and solution
representatives. From the preceding-layer error for the actual input g,
the SAME q and the exact current-cutoff original finite tree expression
satisfy the paper's leading one-fifth budget at the CURRENT beta weight.
The input replacement and finite/tail errors are proved, not premises.
Consumer: (14.27), physical leading identification, then P6.1/Theorem 1. -/
theorem section14_exists_uniform_leading_comparison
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
      ∀ g : PhasePoint d → ℝ, Measurable g →
      bolNormReal (Boltzmann.layerBeta L beta previous) (fun z =>
        g z-(q ((previous : ℝ)*(tau.val : ℝ)) z).toReal) ≤
        ENNReal.ofReal (epsilon^(Boltzmann.layerTheta L d previous)) →
      let Lambda := (Section10.RealScaleSequence.ofParameters d L epsilon).Lambda (previous+1)
      let count := section14PaperTreeOrderCount Lambda
      bolNormReal (Boltzmann.layerBeta L beta (previous+1)) (fun phase =>
        section14FinitePositiveTreeApproximation count epsilon tau (tau.val : ℝ) g (freeTransport (-(tau.val : ℝ)) phase) -
        (q (((previous+1 : ℕ) : ℝ)*(tau.val : ℝ)) phase).toReal) ≤
        ENNReal.ofReal (epsilon^(Boltzmann.layerTheta L d (previous+1))/5) := by
  let totalR := R+1
  have totalFinite : totalR ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨finite,by simp⟩
  let C := section14FreeInputCoefficient d T beta+1
  have finiteC : C ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨section14FreeInputCoefficient_ne_top d T betaPositive,by simp⟩
  obtain ⟨L₁,hL₁,approximationBudget⟩ := section14_exists_uniform_sameRepresentative_finite_approximation d hd T beta betaPositive R finite
  obtain ⟨L₂,_hL₂,replacementBudget⟩ := section14_exists_large_layer_budget d T betaPositive (4*totalR.toReal)
  refine ⟨max L₁ L₂,hL₁.trans_le (le_max_left _ _),?_⟩
  intro L hL
  have first : L₁ ≤ L := (le_max_left _ _).trans hL
  have second : L₂ ≤ L := (le_max_right _ _).trans hL
  have positiveLayers : 0 < L := hL₁.trans_le first
  obtain ⟨epsilon₁,positive₁,approximation⟩ := approximationBudget L first
  obtain ⟨epsilon₂,positive₂,allocation⟩ := section14_exists_leading_error_budget d L positiveLayers C.toReal
  refine ⟨min epsilon₁ (min epsilon₂ 1),lt_min positive₁ (lt_min positive₂ (by norm_num)),?_⟩
  intro epsilon positive small tau timeBudget initial q solution joint spatial differentiable jointBound previous inRange g mg error Lambda count
  have eps₁ := small.trans (min_le_left _ _)
  have eps₂ : epsilon ≤ epsilon₂ := (small.trans (min_le_right _ _)).trans (min_le_left _ _)
  have epsOne : epsilon ≤ 1 := (small.trans (min_le_right _ _)).trans (min_le_right _ _)
  let input := fun z : PhasePoint d => (q ((previous : ℝ)*(tau.val : ℝ)) z).toReal
  obtain ⟨measurable,_derivative,inputBound,_gradientBound⟩ := section14_sameRepresentative_input_bounds
    betaPositive.le tau timeBudget previous inRange solution differentiable jointBound
  have powerSmall : epsilon^(Boltzmann.layerTheta L d previous) ≤ 1 :=
    Real.rpow_le_one positive.le epsOne (Boltzmann.layerTheta_pos (by omega : previous ≤ L) d).le
  have gBound : bolNormReal (Boltzmann.layerBeta L beta previous) g ≤ totalR := by
    have triangle := section14_bolNormReal_add_le (Boltzmann.layerBeta L beta previous) (fun z => g z-input z) input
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
  have replacement := section14_finite_input_replacement_bol_bound count hd positiveLayers betaPositive largeLayers tau timeBudget
    previous inRange positive (tau.val : ℝ) g input mg measurable totalR
    (ENNReal.ofReal (epsilon^(Boltzmann.layerTheta L d previous))) totalFinite gBound qBound error ratioSmall
  have approximationBound := approximation epsilon positive eps₁ tau timeBudget initial q solution joint spatial differentiable jointBound previous inRange
  have triangle := section14_bolNormReal_add_le (section14IntermediateBeta L beta previous)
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
