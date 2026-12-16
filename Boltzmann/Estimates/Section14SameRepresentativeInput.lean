module

public import Boltzmann.Estimates.Section14SameRepresentativeLayer
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-! # The same genuine representative supplies the literal P14.5 input -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Kinetic MeasureTheory
open scoped ENNReal
noncomputable section

/-- The original-beta joint density/true-gradient bound of the SAME q
supplies the actual shifted input, its genuine derivative, measurability
and both previous-layer norms required by the diameter estimate (14.22).
Consumer: P14.5 for the representative in P14.4, then P6.1/Theorem 1. -/
theorem section14_sameRepresentative_input_bounds {d L : ℕ} {beta T : ℝ}
    (betaNonnegative : 0 ≤ beta) (tau : PositiveLayerWidth)
    (timeBudget : (L : ℝ)*(tau.val : ℝ) ≤ T)
    (previous : ℕ) (inRange : previous+1 ≤ L)
    {initial : NonnegativePhaseDensity d} {q : TimeDependentDensity d}
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial q)
    (differentiable : ∀ s ∈ paperSolutionTimeInterval T, ∀ z : PhasePoint d,
      DifferentiableAt ℝ (fun x : Position d => (q s (x,z.2)).toReal) z.1)
    {R : ℝ≥0∞}
    (jointBound : ∀ s ∈ paperSolutionTimeInterval T,
      bolNorm beta (q s) + bolNorm beta (fun z : PhasePoint d => ENNReal.ofReal
        ‖gradient (fun x : Position d => (q s (x,z.2)).toReal) z.1‖) ≤ R) :
    let input := fun z : PhasePoint d => (q ((previous : ℝ)*(tau.val : ℝ)) z).toReal
    Measurable input ∧
      (∀ v : Velocity d, Differentiable ℝ (fun x : Position d => input (x,v))) ∧
      bolNormReal (Boltzmann.layerBeta L beta previous) input ≤ R ∧
      bolNormReal (Boltzmann.layerBeta L beta previous)
        (fun z : PhasePoint d => ‖fderiv ℝ (fun x : Position d => input (x,z.2)) z.1‖) ≤ R := by
  intro input
  let a := (previous : ℝ)*(tau.val : ℝ)
  have member : a ∈ paperSolutionTimeInterval T := by
    refine ⟨mul_nonneg (Nat.cast_nonneg _) (NNReal.coe_nonneg _), ?_⟩
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (show previous ≤ L by omega))
      (NNReal.coe_nonneg tau.val)).trans timeBudget
  have weightBound : Boltzmann.layerBeta L beta previous ≤ beta :=
    (Boltzmann.layerBeta_le betaNonnegative).trans (by linarith)
  refine ⟨solution.measurable_toReal a member, fun v x => differentiable a member (x,v), ?_, ?_⟩
  · have same : (fun z => ENNReal.ofReal |input z|) = q a := by
      funext z
      exact (by rw [abs_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (solution.finite_on_interval a member z)])
    change bolNorm _ (fun z => ENNReal.ofReal |input z|) ≤ R
    rw [same]
    exact (bolNorm_mono_beta weightBound _).trans ((le_add_right le_rfl).trans (jointBound a member))
  · have same : (fun z : PhasePoint d => ENNReal.ofReal
        |‖fderiv ℝ (fun x : Position d => input (x,z.2)) z.1‖|) =
        (fun z : PhasePoint d => ENNReal.ofReal
          ‖gradient (fun x : Position d => (q a (x,z.2)).toReal) z.1‖) := by
      funext z
      simp only [abs_of_nonneg (norm_nonneg _), gradient, LinearIsometryEquiv.norm_map]
      rfl
    change bolNorm _ (fun z => ENNReal.ofReal |‖fderiv ℝ (fun x : Position d => input (x,z.2)) z.1‖|) ≤ R
    rw [same]
    exact (bolNorm_mono_beta weightBound _).trans ((le_add_left le_rfl).trans (jointBound a member))

end
end Boltzmann.Molecule
