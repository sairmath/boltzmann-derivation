module

public import Boltzmann.HardSphere.Section5ActualMeasurableLayerApproximation

/-!
# The complete actual native layer recursion

Every effective successor uses the original `actualNextLayerFactor`: the
whole Definition 5.11 T-class sum, its actual nonroot orbits and factorials,
and the complete native BODY, ordered-contact and allowed-link weights.
The allowed-link multiplier is retained. The output's proved L1
supplies a measurable representative of that same complete actual source.

The initial factor is exactly `f0.toReal`. Genuine whole-operator AE
congruence transports the preceding factor to the actual measurable layer
approximation, without evaluating an ambient AE law on a fixed fiber.
This proves measurable integrable recursion and its actual AE identity.
It does not supply the extra-O residual's (5.85) estimate or a pointwise
`bolNormReal` bound; those budgets require their separate source estimates.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.Section14ActualCompleteNativeRecursion

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5ActualMeasurableLayerApproximation
open scoped NNReal ENNReal

noncomputable section

variable {d : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ ell, 1 ≤ ell → ell ≤ parameters.L → 2 ≤ parameters.Lambda ell)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)

private abbrev QualifiedFactor (d : ℕ) :=
  {g : PhasePoint d → ℝ // Measurable g ∧ Integrable g volume}

private def completeNext (n : ℕ) (bounded : n + 1 ≤ parameters.L)
    (previous : QualifiedFactor d) : QualifiedFactor d :=
  let output := actualNextLayerFactor ⟨parameters.Lambda (n + 1), parameters.Gamma⟩ (n + 1)
    (two (n + 1) (by omega) bounded) hd parameters.epsilon_positive parameters.tau previous.1
  let outputL1 : Integrable output volume :=
    actualNextLayerFactor_integrable ⟨parameters.Lambda (n + 1), parameters.Gamma⟩ (n + 1)
      (two (n + 1) (by omega) bounded) hd parameters.epsilon_positive parameters.tau
      f0 finite previous.1 previous.2.2
  ⟨outputL1.aestronglyMeasurable.mk output,
    ⟨outputL1.aestronglyMeasurable.measurable_mk,
      outputL1.congr outputL1.aestronglyMeasurable.ae_eq_mk⟩⟩

private theorem completeNext_ae (n : ℕ) (bounded : n + 1 ≤ parameters.L)
    (previous : QualifiedFactor d) :
    (completeNext parameters hd two f0 finite n bounded previous).1 =ᵐ[volume]
      actualNextLayerFactor ⟨parameters.Lambda (n + 1), parameters.Gamma⟩ (n + 1)
        (two (n + 1) (by omega) bounded) hd parameters.epsilon_positive parameters.tau previous.1 := by
  exact (actualNextLayerFactor_integrable ⟨parameters.Lambda (n + 1), parameters.Gamma⟩ (n + 1)
    (two (n + 1) (by omega) bounded) hd parameters.epsilon_positive parameters.tau
    f0 finite previous.1 previous.2.2).aestronglyMeasurable.ae_eq_mk.symm

/-- The complete actual source recursion, carrying its own genuine Meas/L1
qualification. Values after the final layer are held constant. -/
def actualCompleteNativeLayerFactors :
    ℕ → {g : PhasePoint d → ℝ // Measurable g ∧ Integrable g volume}
  | 0 => ⟨(fun phase => (f0 phase).toReal),
      ⟨f0.measurable_toFun.ennreal_toReal,
        (actualInitialCoherentCumulant_spec hd parameters.epsilon_positive f0 finite).1⟩⟩
  | n + 1 => if bounded : n + 1 ≤ parameters.L then
      completeNext parameters hd two f0 finite n bounded
        (actualCompleteNativeLayerFactors n)
    else actualCompleteNativeLayerFactors n

/-- The zero factor is the original density. Each effective successor is
AE the complete actual T-class/orbit source on its own preceding factor. -/
theorem actualCompleteNativeLayerFactors_recursion :
    (actualCompleteNativeLayerFactors parameters hd two f0 finite 0).1 =
        (fun phase => (f0 phase).toReal) ∧
      ∀ n (bounded : n + 1 ≤ parameters.L),
        (actualCompleteNativeLayerFactors parameters hd two f0 finite (n + 1)).1 =ᵐ[volume]
          actualNextLayerFactor ⟨parameters.Lambda (n + 1), parameters.Gamma⟩ (n + 1)
            (two (n + 1) (by omega) bounded) hd parameters.epsilon_positive parameters.tau
            (actualCompleteNativeLayerFactors parameters hd two f0 finite n).1 := by
  constructor
  · rfl
  · intro n bounded
    change (if active : n + 1 ≤ parameters.L then
        completeNext parameters hd two f0 finite n active
          (actualCompleteNativeLayerFactors parameters hd two f0 finite n)
        else actualCompleteNativeLayerFactors parameters hd two f0 finite n).1 =ᵐ[volume] _
    rw [dite_eq_left bounded]
    exact completeNext_ae parameters hd two f0 finite n bounded
      (actualCompleteNativeLayerFactors parameters hd two f0 finite n)

/-- The complete native factors are pointwise measurable and L1, and agree
with the same actual layer approximation on every used physical grid. -/
theorem actualCompleteNativeLayerFactors_spec (ell : ℕ) (bounded : ell ≤ parameters.L) :
    Measurable (actualCompleteNativeLayerFactors parameters hd two f0 finite ell).1 ∧
      Integrable (actualCompleteNativeLayerFactors parameters hd two f0 finite ell).1 volume ∧
      (actualCompleteNativeLayerFactors parameters hd two f0 finite ell).1 =ᵐ[volume]
        actualMeasurableLayerApproximation parameters hd two f0 finite
          ((ell : ℝ≥0) * parameters.tau.1) := by
  refine ⟨(actualCompleteNativeLayerFactors parameters hd two f0 finite ell).2.1,
    (actualCompleteNativeLayerFactors parameters hd two f0 finite ell).2.2, ?_⟩
  have each : ∀ n, n ≤ parameters.L →
      (actualCompleteNativeLayerFactors parameters hd two f0 finite n).1 =ᵐ[volume]
        actualMeasurableLayerApproximation parameters hd two f0 finite
          ((n : ℝ≥0) * parameters.tau.1) := by
    intro n
    induction n with
    | zero =>
        intro _
        have atZero := (actualMeasurableLayerApproximation_spec parameters hd two f0 finite).1
        simp only [Nat.cast_zero, zero_mul, atZero]
        exact Filter.EventuallyEq.rfl
    | succ n previous =>
        intro nextBounded
        have same := previous ((Nat.le_succ n).trans nextBounded)
        have native := (actualCompleteNativeLayerFactors_recursion parameters hd two f0 finite).2
          n nextBounded
        have congruence := ae_actualNextLayerFactor_congr
          ⟨parameters.Lambda (n + 1), parameters.Gamma⟩ (n + 1)
          (two (n + 1) (by omega) nextBounded) hd parameters.epsilon_positive parameters.tau
          (actualCompleteNativeLayerFactors parameters hd two f0 finite n).1
          (actualMeasurableLayerApproximation parameters hd two f0 finite
            ((n : ℝ≥0) * parameters.tau.1)) same
        have actual := (actualMeasurableLayerApproximation_step_spec parameters hd two f0 finite
          n nextBounded).2
        exact native.trans (congruence.trans actual.symm)
  exact each ell bounded

end
end Boltzmann.Main.Section14ActualCompleteNativeRecursion
