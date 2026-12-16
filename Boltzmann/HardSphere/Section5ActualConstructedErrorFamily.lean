module

public import Boltzmann.HardSphere.Section5ActualMeasurableLayerApproximation

/-!
# The original errors of the actual constructed residual family

Name the same first-error family already used in the proved residual
iteration and its unchanged second error. The actual state specification
supplies every L1 and expansion premise of the existing two-error split.
These are the error functions used by the final Chapter 5 family.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualConstructedErrorFamily
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Section5ActualErrorSplit Section5ActualResidualFamilyIteration
open Section5ActualResidualFamilyNormBound Section5ActualMeasurableLayerApproximation
open scoped NNReal ENNReal BigOperators
noncomputable section

variable {d : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
  (f0 : OneParticleProbabilityDensity d)

/-- Exactly the first-error family in the original actual residual
iteration, including its inactive zero value. -/
def actualConstructedFirstErrorFamily : ℕ → ∀ s, Configuration d s → ℝ := fun n =>
  if active : 1 ≤ n ∧ n ≤ parameters.L then
    fun s => actualNextErrorOne
      (parameters := ⟨parameters.Lambda n, parameters.Gamma⟩) (ell := n) (s := s)
      (two n active.1 active.2) hd parameters.epsilon_positive parameters.tau
      parameters.Lambda (n - 1) f0 (actualLayerResidualFamily parameters hd two f0 (n - 1))
  else fun _ _ => 0

/-- The unchanged second error propagated from the same prior residual. -/
def actualConstructedSecondErrorFamily : ℕ → ∀ s, Configuration d s → ℝ := fun n =>
  if active : 1 ≤ n ∧ n ≤ parameters.L then
    fun s => actualNextErrorTwo
      (parameters := ⟨parameters.Lambda n, parameters.Gamma⟩) (ell := n) (s := s)
      (two n active.1 active.2) hd parameters.epsilon_positive parameters.tau
      (actualLayerResidualFamily parameters hd two f0 (n - 1))
  else fun _ _ => 0

variable (finite : ∀ point, f0 point ≠ ⊤)

include finite in
/-- Both actual errors are L1 and bound the same constructed residual,
at every used layer and particle count, including the empty sector. -/
theorem actualConstructedErrors_spec
    (ell : PositiveCumulantLayerIndex parameters.L) (s : ℕ) :
    Integrable (actualConstructedFirstErrorFamily parameters hd two f0 ell.1 s) ∧
      Integrable (actualConstructedSecondErrorFamily parameters hd two f0 ell.1 s) ∧
      ∀ᵐ head : Configuration d s ∂volume,
        |actualLayerResidualFamily parameters hd two f0 ell.1 s head| ≤
          |actualConstructedFirstErrorFamily parameters hd two f0 ell.1 s head| +
            |actualConstructedSecondErrorFamily parameters hd two f0 ell.1 s head| := by
  have bounds := Finset.mem_Icc.mp ell.2
  have previous := (actualMeasurableLayerApproximation_spec parameters hd two f0 finite).2
    (ell.1 - 1) (by omega)
  let state := actualConstructedLayerState parameters hd two
    (fun point => (f0 point).toReal)
    (actualInitialCoherentCumulant hd parameters.epsilon_positive f0 finite) (ell.1 - 1)
  let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
  have capPositive : ∀ n, 1 ≤ n → n ≤ ell.1 - 1 → 1 ≤ parameters.Lambda n := by
    intro n positive bounded
    exact (by omega : 1 ≤ 2).trans (two n positive (by omega))
  have capNext : parameters.Lambda (ell.1 - 1 + 1) = parameters.Lambda ell.1 := by
    congr 1
    omega
  have split := actualNextErrors_spec
    (parameters := ⟨parameters.Lambda ell.1, parameters.Gamma⟩) (ell := ell.1) (s := s)
    (two ell.1 bounds.1 bounds.2) hd parameters.epsilon_positive parameters.tau
    parameters.Lambda (ell.1 - 1) f0 (actualLayerResidualFamily parameters hd two f0 (ell.1 - 1))
    bounds.1 capPositive capNext finite
    (fA (((ell.1 - 1 : ℕ) : ℝ≥0) * parameters.tau.1)) previous.2.1
    state.2 previous.2.2.1 previous.2.2.2.1 previous.2.2.2.2
  have residualRead : actualLayerResidualFamily parameters hd two f0 ell.1 =
      actualNextLayerResidual
        (parameters := ⟨parameters.Lambda ell.1, parameters.Gamma⟩) (ell := ell.1)
        (two ell.1 bounds.1 bounds.2) hd parameters.epsilon_positive parameters.tau
        parameters.Lambda (ell.1 - 1) f0 (actualLayerResidualFamily parameters hd two f0 (ell.1 - 1)) := by
    rcases ell with ⟨n, member⟩
    cases n with
    | zero =>
        have impossible : 1 ≤ (0 : ℕ) := bounds.1
        omega
    | succ n => simp only [actualLayerResidualFamily, dite_eq_left bounds.2, Nat.succ_sub_one]
  simp only [actualConstructedFirstErrorFamily, actualConstructedSecondErrorFamily, dite_eq_left bounds]
  refine ⟨split.1, split.2.1, ?_⟩
  filter_upwards [split.2.2.1] with head bounded
  rw [residualRead]
  exact bounded.1

/-- The existing fixed-scale second-error estimate applies directly to
the same actual residual family; its norm is the finite family maximum. -/
theorem exists_pos_actualConstructedSecondErrorFamily_L1_bound
    (d L Gamma : ℕ) (hd : 2 ≤ d) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ parameters : Proposition325Parameters,
        parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
        parameters.epsilon ≤ epsilon0 →
        ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
          (f0 : OneParticleProbabilityDensity d) (_finite : ∀ point, f0 point ≠ ⊤)
          (ell : PositiveCumulantLayerIndex parameters.L) (s : ℕ), s ≤ parameters.A ell.1 →
          (∫ head : Configuration d s,
            |actualConstructedSecondErrorFamily parameters hd two f0 ell.1 s head|) ≤
            parameters.epsilon ^
              (-((2 * (d - 1) * (parameters.Lambda ell.1 ^ 2 * parameters.A ell.1) : ℕ) : ℤ)) *
              actualResidualFamilyL1Max (parameters.Lambda ell.1 ^ 2 * parameters.A ell.1)
                (actualLayerResidualFamily parameters hd two f0 (ell.1 - 1)) := by
  obtain ⟨epsilon0, positive0, bound⟩ := exists_pos_actualNextErrorTwo_familyL1_bound d L Gamma hd
  refine ⟨epsilon0, positive0, ?_⟩
  intro parameters dimension sameL sameGamma small two f0 finite ell s cap
  have bounds := Finset.mem_Icc.mp ell.2
  have previous := (actualMeasurableLayerApproximation_spec parameters hd two f0 finite).2
    (ell.1 - 1) (by omega)
  have result := bound parameters dimension sameL sameGamma small ell.1 bounds.2 s cap
    (two ell.1 bounds.1 bounds.2) f0 finite
    (actualLayerResidualFamily parameters hd two f0 (ell.1 - 1)) previous.2.2.2.1
  simpa only [actualConstructedSecondErrorFamily, dite_eq_left bounds] using result.2

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualConstructedErrorFamily
