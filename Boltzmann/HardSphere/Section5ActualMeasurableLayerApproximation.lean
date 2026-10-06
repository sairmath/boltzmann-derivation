module

public import Boltzmann.HardSphere.Section5ActualInitialCoherentCumulant
public import Boltzmann.HardSphere.Section5ActualFactorAECongruence

/-!
# A measurable approximation from the actual constructed layer factors

The PAPER history integrals require a phase-measurable one-particle density.
At each positive layer grid we take a measurable representative of the same
factor already constructed by the actual residual iteration. At zero the
value is exactly the original density. The actual coherent cumulants and
residual family are preserved, including the zero-particle sector.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualMeasurableLayerApproximation

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Section4ActualAE
open Section5ActualResidualFamilyIteration
open scoped NNReal ENNReal BigOperators

noncomputable section

variable {d : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ ell, 1 ≤ ell → ell ≤ parameters.L → 2 ≤ parameters.Lambda ell)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)

private def state (ell : ℕ) :=
  actualConstructedLayerState parameters hd two (fun point => (f0 point).toReal)
    (actualInitialCoherentCumulant hd parameters.epsilon_positive f0 finite) ell

private theorem state_spec (ell : ℕ) (bounded : ell ≤ parameters.L) :
    Integrable (state parameters hd two f0 finite ell).1 ∧
      (∀ H, Integrable ((state parameters hd two f0 finite ell).2.coherent.value H)) ∧
      (∀ N, Integrable (actualLayerResidualFamily parameters hd two f0 ell N)) ∧
      ∀ N, ∀ᵐ initial : Configuration d N ∂volume,
        actualSignedCorrelation parameters.epsilon
            (actualTruncatedInitialSector hd parameters.epsilon_positive parameters.Lambda
              parameters.Gamma parameters.tau.1 ell f0) N initial =
          actualCoherentTensorDensity N (state parameters hd two f0 finite ell).1
            (state parameters hd two f0 finite ell).2
            ((paperConfigurationMeasurableEquiv d N).symm initial) +
              actualLayerResidualFamily parameters hd two f0 ell N initial := by
  have initial := actualInitialCoherentCumulant_spec hd parameters.epsilon_positive f0 finite
  exact actualConstructedLayerState_spec parameters hd two f0 finite
    (fun point => (f0 point).toReal) initial.1
    (actualInitialCoherentCumulant hd parameters.epsilon_positive f0 finite) initial.2.1
    (fun N => by simpa only [add_zero] using
      initial.2.2 parameters.Lambda parameters.Gamma parameters.tau.1 N) ell bounded

private theorem grid_index (ell : ℕ) :
    Nat.floor (((ell : ℝ≥0) * parameters.tau.1) / parameters.tau.1) = ell := by
  rw [mul_div_cancel_right₀ _ (ne_of_gt parameters.tau.2), Nat.floor_natCast]

private def representative (ell : ℕ) (bounded : ell ≤ parameters.L) : PhasePoint d → ℝ :=
  ((state_spec parameters hd two f0 finite ell bounded).1.aestronglyMeasurable).mk
    (state parameters hd two f0 finite ell).1

/-- The actual factors, with measurable representatives at the layer grids
and the exact original one-particle density at time zero. -/
def actualMeasurableLayerApproximation : ApproximateOneParticleDensity d where
  toFun t := if t = 0 then fun point => (f0 point).toReal else
    if active : Nat.floor (t / parameters.tau.1) ≤ parameters.L then
      representative parameters hd two f0 finite (Nat.floor (t / parameters.tau.1)) active
    else fun _ => 0
  measurable_phase t := by
    split
    · exact f0.measurable_toFun.ennreal_toReal
    · split
      · exact AEStronglyMeasurable.measurable_mk _
      · exact measurable_const

private theorem approximation_zero :
    actualMeasurableLayerApproximation parameters hd two f0 finite 0 =
      fun point => (f0 point).toReal := by
  change (if (0 : ℝ≥0) = 0 then (fun point => (f0 point).toReal) else _) = _
  rw [ite_eq_left rfl]

private theorem approximation_grid (ell : ℕ) (bounded : ell ≤ parameters.L) :
    actualMeasurableLayerApproximation parameters hd two f0 finite
        ((ell : ℝ≥0) * parameters.tau.1) =ᵐ[volume]
      (state parameters hd two f0 finite ell).1 := by
  by_cases zero : ell = 0
  · subst ell
    simp only [Nat.cast_zero, zero_mul]
    rw [approximation_zero]
    change (fun point => (f0 point).toReal) =ᵐ[volume] (fun point => (f0 point).toReal)
    exact Filter.EventuallyEq.rfl
  · have nonzero : (ell : ℝ≥0) * parameters.tau.1 ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr zero) (ne_of_gt parameters.tau.2)
    change (if ((ell : ℝ≥0) * parameters.tau.1) = 0 then _ else
      if active : Nat.floor (((ell : ℝ≥0) * parameters.tau.1) / parameters.tau.1) ≤ parameters.L then
        representative parameters hd two f0 finite _ active else _) =ᵐ[volume] _
    rw [ite_eq_right nonzero, grid_index, dite_eq_left bounded]
    exact (state_spec parameters hd two f0 finite ell bounded).1.aestronglyMeasurable.ae_eq_mk.symm

private theorem tensor_factor_congr (N : ℕ) (factor other : PhasePoint d → ℝ)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (same : factor =ᵐ[volume] other) :
    actualCoherentTensorDensity N factor cumulant =ᵐ[volume]
      actualCoherentTensorDensity N other cumulant := by
  have coordinates := ae_all_iff.mpr (fun label : Definition46ParticleLabel N =>
    (Measure.quasiMeasurePreserving_eval
      (fun _ : Definition46ParticleLabel N => (volume : Measure (PhasePoint d))) label).ae same)
  filter_upwards [coordinates] with initial each
  unfold actualCoherentTensorDensity
  apply tsum_congr
  intro H
  apply congrArg (fun value => value * cumulant.coherent.value H.val
    (fun label => initial ⟨label.val, H.property label.property⟩))
  apply Finset.prod_congr rfl
  intro label _
  split
  · rfl
  · exact each label

/-- The measurable PAPER input agrees with the same actual constructed
state at every used layer. Its tensor expansion uses the unchanged actual
correlation, coherent cumulant and residual, with genuine L1 throughout. -/
theorem actualMeasurableLayerApproximation_spec :
    actualMeasurableLayerApproximation parameters hd two f0 finite 0 =
        (fun point => (f0 point).toReal) ∧
      ∀ ell, ell ≤ parameters.L →
        let actual := actualConstructedLayerState parameters hd two
          (fun point => (f0 point).toReal)
          (actualInitialCoherentCumulant hd parameters.epsilon_positive f0 finite) ell
        let factor := actualMeasurableLayerApproximation parameters hd two f0 finite
          ((ell : ℝ≥0) * parameters.tau.1)
        factor =ᵐ[volume] actual.1 ∧ Integrable factor ∧
          (∀ H, Integrable (actual.2.coherent.value H)) ∧
          (∀ N, Integrable (actualLayerResidualFamily parameters hd two f0 ell N)) ∧
          ∀ N, ∀ᵐ initial : Configuration d N ∂volume,
            actualSignedCorrelation parameters.epsilon
                (actualTruncatedInitialSector hd parameters.epsilon_positive parameters.Lambda
                  parameters.Gamma parameters.tau.1 ell f0) N initial =
              actualCoherentTensorDensity N factor actual.2
                ((paperConfigurationMeasurableEquiv d N).symm initial) +
                  actualLayerResidualFamily parameters hd two f0 ell N initial := by
  refine ⟨approximation_zero parameters hd two f0 finite, ?_⟩
  intro ell bounded
  have old := state_spec parameters hd two f0 finite ell bounded
  have same := approximation_grid parameters hd two f0 finite ell bounded
  refine ⟨same, old.1.congr same.symm, old.2.1, old.2.2.1, ?_⟩
  intro N
  have tensor := tensor_factor_congr N
    (actualMeasurableLayerApproximation parameters hd two f0 finite
      ((ell : ℝ≥0) * parameters.tau.1))
    (state parameters hd two f0 finite ell).1
    (state parameters hd two f0 finite ell).2 same
  have pulled := ((measurePreserving_paperConfigurationToConfiguration d N).symm
    (paperConfigurationMeasurableEquiv d N)).quasiMeasurePreserving.ae tensor
  filter_upwards [old.2.2.2 N, pulled] with initial expansion equal
  exact expansion.trans (congrArg
    (fun value => value + actualLayerResidualFamily parameters hd two f0 ell N initial) equal.symm)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualMeasurableLayerApproximation

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualMeasurableLayerApproximation

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Section4ActualAE
open Section5ActualResidualFamilyIteration
open scoped NNReal ENNReal BigOperators

noncomputable section

variable {d : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ ell, 1 ≤ ell → ell ≤ parameters.L → 2 ≤ parameters.Lambda ell)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)

private theorem state_succ (n : ℕ) (bounded : n + 1 ≤ parameters.L) :
    state parameters hd two f0 finite (n + 1) =
      (actualNextLayerFactor ⟨parameters.Lambda (n + 1), parameters.Gamma⟩ (n + 1)
          (two (n + 1) (by omega) bounded) hd parameters.epsilon_positive parameters.tau
          (state parameters hd two f0 finite n).1,
        actualNextLayerCoherentCumulant
          (parameters := ⟨parameters.Lambda (n + 1), parameters.Gamma⟩) (ell := n + 1)
          (two (n + 1) (by omega) bounded) hd parameters.epsilon_positive parameters.tau
          (state parameters hd two f0 finite n).1
          (state parameters hd two f0 finite n).2) := by
  change (if active : n + 1 ≤ parameters.L then
      (actualNextLayerFactor ⟨parameters.Lambda (n + 1), parameters.Gamma⟩ (n + 1)
          (two (n + 1) (by omega) active) hd parameters.epsilon_positive parameters.tau
          (state parameters hd two f0 finite n).1,
        actualNextLayerCoherentCumulant
          (parameters := ⟨parameters.Lambda (n + 1), parameters.Gamma⟩) (ell := n + 1)
          (two (n + 1) (by omega) active) hd parameters.epsilon_positive parameters.tau
          (state parameters hd two f0 finite n).1
          (state parameters hd two f0 finite n).2)
    else state parameters hd two f0 finite n) = _
  rw [dite_eq_left bounded]

/-- The same constructed state satisfies the original next-layer formulas
when their input factor is replaced by its measurable representative at the
previous grid. The prior coherent cumulant is the original state itself. -/
theorem actualMeasurableLayerApproximation_step_spec
    (n : ℕ) (bounded : n + 1 ≤ parameters.L) :
    let previous := actualConstructedLayerState parameters hd two
      (fun point => (f0 point).toReal)
      (actualInitialCoherentCumulant hd parameters.epsilon_positive f0 finite) n
    let next := actualConstructedLayerState parameters hd two
      (fun point => (f0 point).toReal)
      (actualInitialCoherentCumulant hd parameters.epsilon_positive f0 finite) (n + 1)
    let approximation := actualMeasurableLayerApproximation parameters hd two f0 finite
    (∀ Q : Finset ℕ,
      next.2.coherent.value Q =ᵐ[volume]
        (actualNextLayerCoherentCumulant
          (parameters := ⟨parameters.Lambda (n + 1), parameters.Gamma⟩) (ell := n + 1)
          (two (n + 1) (by omega) bounded) hd parameters.epsilon_positive parameters.tau
          (approximation ((n : ℝ≥0) * parameters.tau.1)) previous.2).coherent.value Q) ∧
    approximation (((n + 1 : ℕ) : ℝ≥0) * parameters.tau.1) =ᵐ[volume]
      actualNextLayerFactor ⟨parameters.Lambda (n + 1), parameters.Gamma⟩ (n + 1)
        (two (n + 1) (by omega) bounded) hd parameters.epsilon_positive parameters.tau
        (approximation ((n : ℝ≥0) * parameters.tau.1)) := by
  have previousBound : n ≤ parameters.L := (Nat.le_succ n).trans bounded
  have previousSpec := state_spec parameters hd two f0 finite n previousBound
  have previousSame := approximation_grid parameters hd two f0 finite n previousBound
  have nextSame := approximation_grid parameters hd two f0 finite (n + 1) bounded
  have recursive := state_succ parameters hd two f0 finite n bounded
  constructor
  · intro Q
    have factorCongruence := ae_actualNextLayerCoherentCumulant_factor_congr
      (parameters := ⟨parameters.Lambda (n + 1), parameters.Gamma⟩) (ell := n + 1)
      (two (n + 1) (by omega) bounded) hd parameters.epsilon_positive parameters.tau
      (state parameters hd two f0 finite n).1
      (actualMeasurableLayerApproximation parameters hd two f0 finite
        ((n : ℝ≥0) * parameters.tau.1))
      (state parameters hd two f0 finite n).2 previousSame.symm (by omega)
      f0 finite previousSpec.1 previousSpec.2.1 Q
    have read := congrArg
      (fun pair : (PhasePoint d → ℝ) × Definition514NormalizedRelabelingCoherentCumulant d =>
        pair.2.coherent.value Q) recursive
    have readAE : (state parameters hd two f0 finite (n + 1)).2.coherent.value Q =ᵐ[volume]
        (actualNextLayerCoherentCumulant
          (parameters := ⟨parameters.Lambda (n + 1), parameters.Gamma⟩) (ell := n + 1)
          (two (n + 1) (by omega) bounded) hd parameters.epsilon_positive parameters.tau
          (state parameters hd two f0 finite n).1
          (state parameters hd two f0 finite n).2).coherent.value Q :=
      Filter.Eventually.of_forall (fun root => congrArg (fun value => value root) read)
    exact readAE.trans factorCongruence
  · have factorCongruence := ae_actualNextLayerFactor_congr
      ⟨parameters.Lambda (n + 1), parameters.Gamma⟩ (n + 1)
      (two (n + 1) (by omega) bounded) hd parameters.epsilon_positive parameters.tau
      (state parameters hd two f0 finite n).1
      (actualMeasurableLayerApproximation parameters hd two f0 finite
        ((n : ℝ≥0) * parameters.tau.1)) previousSame.symm
    have read := congrArg
      (fun pair : (PhasePoint d → ℝ) × Definition514NormalizedRelabelingCoherentCumulant d =>
        pair.1) recursive
    have readAE : (state parameters hd two f0 finite (n + 1)).1 =ᵐ[volume]
        actualNextLayerFactor ⟨parameters.Lambda (n + 1), parameters.Gamma⟩ (n + 1)
          (two (n + 1) (by omega) bounded) hd parameters.epsilon_positive parameters.tau
          (state parameters hd two f0 finite n).1 :=
      Filter.Eventually.of_forall (fun phase => congrArg (fun value => value phase) read)
    exact nextSame.trans (readAE.trans factorCongruence)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualMeasurableLayerApproximation
