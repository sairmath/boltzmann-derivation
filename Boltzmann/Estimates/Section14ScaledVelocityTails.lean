module

public import Boltzmann.Estimates.ActualOriginalEdgeEnergy
public import Boltzmann.Estimates.ActualEndDyadicGaussian
public import Boltzmann.Molecule.Definition73FixedTopContactSupport

/-!
# Proposition 14.4: the Gaussian-scale velocity decomposition

The first velocity radius is the inverse square root of the reserved
Gaussian loss. Thus the original two low dyadic terms remain, without
accumulating an artificial logarithm in the layer count. The existing
EVERY-fixed contact source and original-edge energy estimate are reused.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory RetainedFixedTopDisintegration FixedTopContactSupport
open scoped ENNReal BigOperators

noncomputable section

/-- The actual retained input splits at the Gaussian velocity scale,
with coefficients independent of the layer-dependent Gaussian loss. -/
theorem section14_retained_velocity_scaled_dyadic_bound {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (he : 0 < epsilon) (fixed : FixedTopPhase d M)
    {gamma : ℝ} (positive : 0 < gamma)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞) (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂retainedFixedTopKernel schedule path presentations epsilon fixed) ≤
      ∑' index : ℕ, ENNReal.ofReal (Real.exp (-((1 : ℝ) / 8) * ((2 : ℝ) ^ index) ^ 2)) *
        ∫⁻ state, (if ∀ edge, ‖(state.1 edge).2‖ ≤ (2 : ℝ) ^ index / Real.sqrt gamma then
          ENNReal.ofReal (Real.exp ((gamma / 2) * ∑ edge ∈ M.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)) * Q state
          else 0) ∂retainedFixedTopKernel schedule path presentations epsilon fixed := by
  let energy := fun state : Definition73AllEdgeRealAssociatedVariables d M =>
    ∑ edge ∈ M.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2
  let raised := fun state => ENNReal.ofReal (Real.exp ((gamma / 2) * energy state)) * Q state
  let weight := fun index : ℕ => ENNReal.ofReal (Real.exp (-((1 : ℝ) / 8) * ((2 : ℝ) ^ index) ^ 2))
  let cutoff := fun index (state : Definition73AllEdgeRealAssociatedVariables d M) =>
    if ∀ edge, ‖(state.1 edge).2‖ ≤ (2 : ℝ) ^ index / Real.sqrt gamma then raised state else 0
  have hcutoff (index) : Measurable (cutoff index) := by
    have region : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M |
        ∀ edge, ‖(state.1 edge).2‖ ≤ (2 : ℝ) ^ index / Real.sqrt gamma} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter (fun edge => measurableSet_le (by fun_prop) measurable_const)
    have hr : Measurable raised :=
      (show Measurable (fun state => ENNReal.ofReal (Real.exp ((gamma / 2) * energy state))) by
        dsimp only [energy]; fun_prop).mul hQ
    exact hr.piecewise region measurable_const
  have domination : ∀ᵐ state ∂retainedFixedTopKernel schedule path presentations epsilon fixed,
      Q state ≤ ∑' index : ℕ, weight index * cutoff index state := by
    filter_upwards [retainedFixedTopKernel_ae_contact schedule path presentations he fixed] with state regular
    have nonnegative : 0 ≤ energy state := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have square : (Real.sqrt (energy state)) ^ 2 = energy state := Real.sq_sqrt nonnegative
    have decomposition := ActualEndDyadicGaussian.gaussian_le_tsum_dyadicCutoff
      (gamma := 1) (by norm_num) (by norm_num)
      (mul_nonneg (Real.sqrt_nonneg gamma) (Real.sqrt_nonneg (energy state)))
    have exponent : -((1 : ℝ) / 2) * (Real.sqrt gamma * Real.sqrt (energy state)) ^ 2 =
        -(gamma / 2) * energy state := by
      rw [mul_pow, Real.sq_sqrt positive.le, square]
      ring
    rw [exponent] at decomposition
    have product : ENNReal.ofReal (Real.exp (-(gamma / 2) * energy state)) * raised state = Q state := by
      dsimp only [raised]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      have exponent : -(gamma / 2) * energy state + (gamma / 2) * energy state = 0 := by ring
      rw [exponent, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    calc
      _ = ENNReal.ofReal (Real.exp (-(gamma / 2) * energy state)) * raised state := product.symm
      _ ≤ (∑' index : ℕ, {r : ℝ | r ≤ (2 : ℝ) ^ index}.indicator (fun _ => weight index)
          (Real.sqrt gamma * Real.sqrt (energy state))) * raised state := mul_le_mul_left decomposition _
      _ = ∑' index : ℕ, ({r : ℝ | r ≤ (2 : ℝ) ^ index}.indicator (fun _ => weight index)
          (Real.sqrt gamma * Real.sqrt (energy state))) * raised state := ENNReal.tsum_mul_right.symm
      _ ≤ _ := by
        apply ENNReal.tsum_le_tsum
        intro index
        by_cases member : Real.sqrt gamma * Real.sqrt (energy state) ≤ (2 : ℝ) ^ index
        · rw [Set.indicator_of_mem (show Real.sqrt gamma * Real.sqrt (energy state) ∈ {r : ℝ | r ≤ (2 : ℝ) ^ index} from member)]
          have scaledMember : Real.sqrt (energy state) ≤ (2 : ℝ) ^ index / Real.sqrt gamma :=
            (le_div_iff₀ (Real.sqrt_pos.mpr positive)).mpr (by simpa only [mul_comm] using member)
          have bottom : energy state ≤ ((2 : ℝ) ^ index / Real.sqrt gamma) ^ 2 := by
            rw [← square]
            exact pow_le_pow_left₀ (Real.sqrt_nonneg _) scaledMember 2
          have velocities := ActualOriginalEdgeEnergy.original_edge_velocity_le_of_regularContact
            M schedule path presentations epsilon state regular ((2 : ℝ) ^ index / Real.sqrt gamma) (by positivity) bottom
          exact le_of_eq (congrArg (fun value => weight index * value) (ite_eq_left velocities).symm)
        · rw [Set.indicator_of_notMem (show Real.sqrt gamma * Real.sqrt (energy state) ∉ {r : ℝ | r ≤ (2 : ℝ) ^ index} from member), zero_mul]
          exact zero_le
  calc
    _ ≤ ∫⁻ state, ∑' index : ℕ, weight index * cutoff index state
        ∂retainedFixedTopKernel schedule path presentations epsilon fixed := lintegral_mono_ae domination
    _ = ∑' index : ℕ, ∫⁻ state, weight index * cutoff index state
        ∂retainedFixedTopKernel schedule path presentations epsilon fixed :=
      lintegral_tsum (fun index => (measurable_const.mul (hcutoff index)).aemeasurable)
    _ = _ := tsum_congr (fun index => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)

end

end Boltzmann.Molecule
