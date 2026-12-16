module

public import Boltzmann.Estimates.Section14ActualFNativePaperStep
public import Boltzmann.HardSphere.Section5ActualMeasurableLayerApproximation
public import Boltzmann.Basic.Definition16Sequences
public import Boltzmann.Kinetic.BolNorm
public import Boltzmann.Kinetic.IntervalClassicalSolution

/-!
# I3: the pinned native recursion and its actual AE readback

The factor is the explicit full F class/orbit native-kernel recursion,
not an arbitrary measurable function. The actual F geometry is constructed
in the imported step module, together with native step measurability.
Native step readback and Proposition 6.1 remain producer obligations.

FRONT and the shared analysis producer use `NativeProposition61Before ell`,
whose estimates only concern strictly earlier layers. The final consumer
uses `NativeProposition61Through parameters.L`. AE readback is for genuine
integrals; it never asserts pointwise evaluation equality on contacts.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.BlueprintNativeLayerRecursion

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5ActualMeasurableLayerApproximation Section14ActualFNativePaperStep
open scoped ENNReal NNReal

noncomputable section

variable {d : ℕ} (parameters : Proposition325Parameters)
  (geometry : NativeRecursionGeometry parameters) (hd : 2 ≤ d)
  (two : ∀ ell, 1 ≤ ell → ell ≤ parameters.L → 2 ≤ parameters.Lambda ell)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)

/-- The real solution grid used by the final classical theorem. -/
def nativeGridTime (ell : ℕ) : ℝ := ((ell : ℝ≥0) * parameters.tau.1 : ℝ≥0)

/-- NATIVE's (14.2) obligation on the actual one-root F family. Its input
is the same measurable previous factor and its output is only an AE law. -/
def NativeStepAEReadback : Prop :=
  ∀ ell (positive : 1 ≤ ell) (bounded : ell ≤ parameters.L)
    (g : PhasePoint d → ℝ), Measurable g → Integrable g →
      actualFNativePaperStep ⟨parameters.Lambda ell, parameters.Gamma⟩ ell
        (geometry.layer ell positive bounded) parameters.epsilon parameters.tau g =ᵐ[volume]
      actualNextLayerFactor ⟨parameters.Lambda ell, parameters.Gamma⟩ ell
        (two ell positive bounded) hd parameters.epsilon_positive parameters.tau g

/-- The native kernel's measurable integral producer, separate from AE
measurability of the original geometric operator. -/
def NativeStepMeasurable : Prop :=
  ∀ ell (positive : 1 ≤ ell) (bounded : ell ≤ parameters.L)
    (g : PhasePoint d → ℝ), Measurable g →
      Measurable (actualFNativePaperStep ⟨parameters.Lambda ell, parameters.Gamma⟩ ell
        (geometry.layer ell positive bounded) parameters.epsilon parameters.tau g)

/-- The actual retained-kernel and complete orbit formula produces the
native step's measurability without an operator-readback assumption. -/
theorem nativeStepMeasurable : NativeStepMeasurable (d := d) parameters geometry := by
  intro ell positive bounded g hg
  exact actualFNativePaperStep_measurable ⟨parameters.Lambda ell, parameters.Gamma⟩ ell
    (geometry.layer ell positive bounded) parameters.epsilon parameters.tau g hg

/-- Exact same-parameters readback and measurability through a used prefix.
The zero/successor equations are theorems of `nativeLayerFactors` itself. -/
structure NativeLayerRecursionThrough (early : ℕ) : Prop where
  early_le : early ≤ parameters.L
  measurable : ∀ ell, ell ≤ early →
    Measurable (nativeLayerFactors parameters geometry f0 ell)
  actualAE : ∀ ell, ell ≤ early →
    nativeLayerFactors parameters geometry f0 ell =ᵐ[volume]
      actualMeasurableLayerApproximation parameters hd two f0 finite
        ((ell : ℝ≥0) * parameters.tau.1)

/-- The pointwise Proposition 6.1 estimate through a finite prefix. The
solution is the final consumer's same q, with the original beta/theta. -/
structure NativeProposition61Through (beta : ℝ) (q : Kinetic.TimeDependentDensity d)
    (early : ℕ) : Prop extends
      NativeLayerRecursionThrough parameters geometry hd two f0 finite early where
  bound : ∀ ell, ell ≤ early →
    Kinetic.bolNormReal (layerBeta parameters.L beta ell)
      (fun phase => nativeLayerFactors parameters geometry f0 ell phase -
        (q (nativeGridTime parameters ell) phase).toReal) ≤
      ENNReal.ofReal (parameters.epsilon ^ layerTheta parameters.L d ell)

/-- The usable induction hypothesis at layer ell contains no estimate at
ell. There is no implicit full-layer Proposition 6.1 premise. -/
structure NativeProposition61Before (beta : ℝ) (q : Kinetic.TimeDependentDensity d)
    (ell : ℕ) : Prop where
  ell_le : ell ≤ parameters.L
  measurable : ∀ k, k < ell → Measurable (nativeLayerFactors parameters geometry f0 k)
  actualAE : ∀ k, k < ell →
    nativeLayerFactors parameters geometry f0 k =ᵐ[volume]
      actualMeasurableLayerApproximation parameters hd two f0 finite
        ((k : ℝ≥0) * parameters.tau.1)
  bound : ∀ k, k < ell →
    Kinetic.bolNormReal (layerBeta parameters.L beta k)
      (fun phase => nativeLayerFactors parameters geometry f0 k phase -
        (q (nativeGridTime parameters k) phase).toReal) ≤
      ENNReal.ofReal (parameters.epsilon ^ layerTheta parameters.L d k)

/-- The two named step producers suffice for measurable native recursion
and actual AE readback. Factor congruence transports the whole original
operator; no input AE statement is evaluated on a contact surface. -/
theorem nativeLayerRecursionThrough_of_stepProducers
    (measurableStep : NativeStepMeasurable (d := d) parameters geometry)
    (readback : NativeStepAEReadback parameters geometry hd two)
    (early : ℕ) (early_le : early ≤ parameters.L) :
    NativeLayerRecursionThrough parameters geometry hd two f0 finite early := by
  have each : ∀ n, n ≤ parameters.L →
      Measurable (nativeLayerFactors parameters geometry f0 n) ∧
        nativeLayerFactors parameters geometry f0 n =ᵐ[volume]
          actualMeasurableLayerApproximation parameters hd two f0 finite
            ((n : ℝ≥0) * parameters.tau.1) := by
    intro n
    induction n with
    | zero =>
        intro _
        constructor
        · exact f0.measurable_toFun.ennreal_toReal
        · have atZero :=
            (actualMeasurableLayerApproximation_spec parameters hd two f0 finite).1
          simp only [nativeLayerFactors_zero, Nat.cast_zero, zero_mul, atZero]
          exact Filter.EventuallyEq.rfl
    | succ n previous =>
        intro bounded
        have old := previous ((Nat.le_succ n).trans bounded)
        rw [nativeLayerFactors_succ parameters geometry f0 n bounded]
        constructor
        · exact measurableStep (n + 1) (by omega) bounded _ old.1
        · have oldBounded : n ≤ parameters.L := (Nat.le_succ n).trans bounded
          have actualIntegrable :=
            ((actualMeasurableLayerApproximation_spec parameters hd two f0 finite).2
              n oldBounded).2.1
          have nativeIntegrable := actualIntegrable.congr old.2.symm
          have native := readback (n + 1) (by omega) bounded _ old.1 nativeIntegrable
          have congruence := ae_actualNextLayerFactor_congr
            ⟨parameters.Lambda (n + 1), parameters.Gamma⟩ (n + 1)
            (two (n + 1) (by omega) bounded) hd parameters.epsilon_positive parameters.tau
            (nativeLayerFactors parameters geometry f0 n)
            (actualMeasurableLayerApproximation parameters hd two f0 finite
              ((n : ℝ≥0) * parameters.tau.1)) old.2
          have actual :=
            (actualMeasurableLayerApproximation_step_spec parameters hd two f0 finite n bounded).2
          exact native.trans (congruence.trans actual.symm)
  exact ⟨early_le, fun n bounded => (each n (bounded.trans early_le)).1,
    fun n bounded => (each n (bounded.trans early_le)).2⟩

/-- Only the preceding prefix is consumed to form the strict induction
hypothesis at the next layer. -/
theorem before_of_through (beta : ℝ) (q : Kinetic.TimeDependentDensity d)
    (ell : ℕ) (bounded : ell ≤ parameters.L)
    (previous : NativeProposition61Through parameters geometry hd two f0 finite beta q (ell - 1)) :
    NativeProposition61Before parameters geometry hd two f0 finite beta q ell where
  ell_le := bounded
  measurable k earlier := previous.measurable k (by omega)
  actualAE k earlier := previous.actualAE k (by omega)
  bound k earlier := previous.bound k (by omega)

end
end Boltzmann.Estimates.BlueprintNativeLayerRecursion
