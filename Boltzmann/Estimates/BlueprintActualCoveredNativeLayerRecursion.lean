module

public import Boltzmann.Main.Section14ActualCompletePointwiseCoveredNativeRecursion
public import Boltzmann.Estimates.BlueprintNativeLayerRecursion

/-!
# Strict induction interfaces for the actual covered native factors

These interfaces use the same explicit covered source at every layer,
including its original complete classes, permutation slots and residual.
Its measurable factors and whole-grid AE readback are already proved.
The nonzero-layer numerical bounds remain explicit induction inputs.

The zero-layer estimate is produced from the actual classical solution's
literal initial equality and the pointwise formula g0 = f0.toReal. No
whole-measure AE equality is used to change a pointwise Bol norm.

Consumer: the same-q strict previous-layer input to the covered leading
comparison and the subsequent Proposition 6.1 layer induction. The old
frozen native interfaces and their separate obligations remain unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.BlueprintActualCoveredNativeLayerRecursion

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Boltzmann.Main.Section14ActualCompletePointwiseCoveredNativeRecursion
open Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualMeasurableLayerApproximation
open scoped ENNReal NNReal

noncomputable section

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ ell, 1 ≤ ell → ell ≤ p.L → 2 ≤ p.Lambda ell)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)

/-- The pointwise Proposition 6.1 information through a used prefix of
the same actual covered factors and the same solution q. -/
structure ActualCoveredProposition61Through (beta : ℝ) (q : Kinetic.TimeDependentDensity d)
    (early : ℕ) : Prop where
  early_le : early ≤ p.L
  measurable : ∀ k, k ≤ early →
    Measurable (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite k).1
  actualAE : ∀ k, k ≤ early →
    (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite k).1 =ᵐ[volume]
      actualMeasurableLayerApproximation p hd two f0 finite ((k : ℝ≥0) * p.tau.1)
  bound : ∀ k, k ≤ early →
    Kinetic.bolNormReal (layerBeta p.L beta k)
      (fun phase => (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite k).1 phase -
        (q (BlueprintNativeLayerRecursion.nativeGridTime p k) phase).toReal) ≤
      ENNReal.ofReal (p.epsilon ^ layerTheta p.L d k)

/-- Only strictly preceding layers are admitted to the induction input.
In particular Before 1 contains the genuine zero-layer estimate. -/
structure ActualCoveredProposition61Before (beta : ℝ) (q : Kinetic.TimeDependentDensity d)
    (ell : ℕ) : Prop where
  ell_le : ell ≤ p.L
  measurable : ∀ k, k < ell →
    Measurable (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite k).1
  actualAE : ∀ k, k < ell →
    (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite k).1 =ᵐ[volume]
      actualMeasurableLayerApproximation p hd two f0 finite ((k : ℝ≥0) * p.tau.1)
  bound : ∀ k, k < ell →
    Kinetic.bolNormReal (layerBeta p.L beta k)
      (fun phase => (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite k).1 phase -
        (q (BlueprintNativeLayerRecursion.nativeGridTime p k) phase).toReal) ≤
      ENNReal.ofReal (p.epsilon ^ layerTheta p.L d k)

/-- Assemble the proved measurable/AE fields with the explicitly supplied
numerical induction bounds. This is not a producer of those bounds. -/
theorem through_of_bounds (beta : ℝ) (q : Kinetic.TimeDependentDensity d)
    (early : ℕ) (bounded : early ≤ p.L)
    (bounds : ∀ k, k ≤ early →
      Kinetic.bolNormReal (layerBeta p.L beta k)
        (fun phase => (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite k).1 phase -
          (q (BlueprintNativeLayerRecursion.nativeGridTime p k) phase).toReal) ≤
        ENNReal.ofReal (p.epsilon ^ layerTheta p.L d k)) :
    ActualCoveredProposition61Through p hd two f0 finite beta q early where
  early_le := bounded
  measurable k inRange :=
    (actualCompletePointwiseCoveredNativeLayerFactors_spec p hd two f0 finite k
      (inRange.trans bounded)).1
  actualAE k inRange :=
    (actualCompletePointwiseCoveredNativeLayerFactors_spec p hd two f0 finite k
      (inRange.trans bounded)).2.2
  bound := bounds

/-- Passing from the preceding through-prefix never imports the current
layer's estimate into its strict induction hypothesis. -/
theorem before_of_through (beta : ℝ) (q : Kinetic.TimeDependentDensity d)
    (ell : ℕ) (bounded : ell ≤ p.L)
    (previous : ActualCoveredProposition61Through p hd two f0 finite beta q (ell - 1)) :
    ActualCoveredProposition61Before p hd two f0 finite beta q ell where
  ell_le := bounded
  measurable k earlier := previous.measurable k (by omega)
  actualAE k earlier := previous.actualAE k (by omega)
  bound k earlier := previous.bound k (by omega)

/-- The genuine numerical zero-layer base uses the same initial density
of the admitted actual finite classical solution, pointwise. -/
theorem through_zero_of_solution (beta : ℝ) (q : Kinetic.TimeDependentDensity d)
    {T : ℝ} (solution : Kinetic.FiniteIntervalClassicalBoltzmannSolution T f0.toFun q) :
    ActualCoveredProposition61Through p hd two f0 finite beta q 0 := by
  apply through_of_bounds p hd two f0 finite beta q 0 (Nat.zero_le p.L)
  intro k atZero
  have kZero : k = 0 := Nat.eq_zero_of_le_zero atZero
  subst k
  have factorZero := (actualCompletePointwiseCoveredNativeLayerFactors_recursion p hd two f0 finite).1
  have timeZero : BlueprintNativeLayerRecursion.nativeGridTime p 0 = 0 := by
    simp [BlueprintNativeLayerRecursion.nativeGridTime]
  have errorZero :
      (fun phase => (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite 0).1 phase -
        (q (BlueprintNativeLayerRecursion.nativeGridTime p 0) phase).toReal) =
      (fun _ : PhasePoint d => (0 : ℝ)) := by
    funext phase
    rw [factorZero, timeZero, solution.equation.initial_eq]
    exact sub_self _
  rw [errorZero]
  have normZero : Kinetic.bolNormReal (layerBeta p.L beta 0)
      (fun _ : PhasePoint d => (0 : ℝ)) = 0 := by
    simp [Kinetic.bolNormReal, Kinetic.bolNorm, Kinetic.bolLocalSup, Kinetic.bolIntegrand]
  rw [normZero]
  exact bot_le

/-- The first strict induction input includes k=0 and follows from the
actual initial condition, not an assumed numerical error estimate. -/
theorem before_one_of_solution (beta : ℝ) (q : Kinetic.TimeDependentDensity d)
    {T : ℝ} (solution : Kinetic.FiniteIntervalClassicalBoltzmannSolution T f0.toFun q) :
    ActualCoveredProposition61Before p hd two f0 finite beta q 1 :=
  before_of_through p hd two f0 finite beta q 1 p.L_positive
    (through_zero_of_solution p hd two f0 finite beta q solution)

end
end Boltzmann.Estimates.BlueprintActualCoveredNativeLayerRecursion
