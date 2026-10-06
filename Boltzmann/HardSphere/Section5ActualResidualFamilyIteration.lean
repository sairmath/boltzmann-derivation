module

public import Boltzmann.HardSphere.Section5ActualResidualFamilyNormBound
public import Boltzmann.Estimates.LayerErrorIteration

/-!
# Iterating the actual residual family over its finite particle cutoff

The residual starts at zero and uses the unchanged actual next-layer residual
at every subsequent layer. The actual factor and normalized coherent cumulant
are propagated internally. Their genuine initial L1 and correlation expansion
are the explicit starting interface; no later expansion, signed error split,
family recursion, or equation-(3.19) estimate is assumed.

The family maximum includes the zero-particle sector. Its first-error term is
the actual maximum on the same finite sector range, left symbolic here. No
Section-6 bound, including one stated only for positive particle numbers, is
applied to that maximum. The resulting scalar sum supplies the actual-family
version of the page-62 Step-2 term without constructing a legacy fixed-s
Proposition-3.25 bundle.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualResidualFamilyIteration

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Section4ActualAE
open Section5ActualErrorSplit Section5ActualResidualFamilyNormBound
open scoped NNReal ENNReal BigOperators

noncomputable section

/-- The original residual recursion, starting at zero. Values beyond the
parameter block's final layer are held constant and are not used by the bound. -/
def actualLayerResidualFamily {d : ℕ} (parameters : Proposition325Parameters)
    (hd : 2 ≤ d)
    (two : ∀ ell, 1 ≤ ell → ell ≤ parameters.L → 2 ≤ parameters.Lambda ell)
    (f0 : OneParticleProbabilityDensity d) : ℕ → ∀ N, Configuration d N → ℝ
  | 0 => fun _ _ => 0
  | n + 1 => if active : n + 1 ≤ parameters.L then
      actualNextLayerResidual
        (parameters := ⟨parameters.Lambda (n + 1), parameters.Gamma⟩) (ell := n + 1)
        (two (n + 1) (by omega) active) hd parameters.epsilon_positive parameters.tau
        parameters.Lambda n f0 (actualLayerResidualFamily parameters hd two f0 n)
    else actualLayerResidualFamily parameters hd two f0 n

private def actualFactorCumulantFamily {d : ℕ} (parameters : Proposition325Parameters)
    (hd : 2 ≤ d)
    (two : ∀ ell, 1 ≤ ell → ell ≤ parameters.L → 2 ≤ parameters.Lambda ell)
    (factor : PhasePoint d → ℝ)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d) :
    ℕ → (PhasePoint d → ℝ) × Definition514NormalizedRelabelingCoherentCumulant d
  | 0 => (factor, cumulant)
  | n + 1 => if active : n + 1 ≤ parameters.L then
      let previous := actualFactorCumulantFamily parameters hd two factor cumulant n
      (actualNextLayerFactor ⟨parameters.Lambda (n + 1), parameters.Gamma⟩ (n + 1)
          (two (n + 1) (by omega) active) hd parameters.epsilon_positive parameters.tau previous.1,
        actualNextLayerCoherentCumulant
          (parameters := ⟨parameters.Lambda (n + 1), parameters.Gamma⟩) (ell := n + 1)
          (two (n + 1) (by omega) active) hd parameters.epsilon_positive parameters.tau
          previous.1 previous.2)
    else actualFactorCumulantFamily parameters hd two factor cumulant n

private theorem actualFamilies_spec {d : ℕ} (parameters : Proposition325Parameters)
    (hd : 2 ≤ d)
    (two : ∀ ell, 1 ≤ ell → ell ≤ parameters.L → 2 ≤ parameters.Lambda ell)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (factor : PhasePoint d → ℝ) (factorL1 : Integrable factor)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (cumulantL1 : ∀ H, Integrable (cumulant.coherent.value H))
    (initialExpansion : ∀ N, ∀ᵐ initial : Configuration d N ∂volume,
      actualSignedCorrelation parameters.epsilon
          (actualTruncatedInitialSector hd parameters.epsilon_positive parameters.Lambda
            parameters.Gamma parameters.tau.1 0 f0) N initial =
        actualCoherentTensorDensity N factor cumulant
          ((paperConfigurationMeasurableEquiv d N).symm initial)) :
    ∀ ell, ell ≤ parameters.L →
      let state := actualFactorCumulantFamily parameters hd two factor cumulant ell
      let residual := actualLayerResidualFamily parameters hd two f0 ell
      Integrable state.1 ∧ (∀ H, Integrable (state.2.coherent.value H)) ∧
        (∀ N, Integrable (residual N)) ∧
        ∀ N, ∀ᵐ initial : Configuration d N ∂volume,
          actualSignedCorrelation parameters.epsilon
              (actualTruncatedInitialSector hd parameters.epsilon_positive parameters.Lambda
                parameters.Gamma parameters.tau.1 ell f0) N initial =
            actualCoherentTensorDensity N state.1 state.2
              ((paperConfigurationMeasurableEquiv d N).symm initial) + residual N initial := by
  intro ell
  induction ell with
  | zero =>
      intro _
      refine ⟨factorL1, cumulantL1, fun _ => integrable_zero _ _ _, ?_⟩
      intro N
      simpa only [actualFactorCumulantFamily, actualLayerResidualFamily, add_zero] using
        initialExpansion N
  | succ n ih =>
      intro bounded
      have previous := ih (by omega)
      let state := actualFactorCumulantFamily parameters hd two factor cumulant n
      let residual := actualLayerResidualFamily parameters hd two f0 n
      have capPositive : ∀ layer, 1 ≤ layer → layer ≤ n → 1 ≤ parameters.Lambda layer := by
        intro layer positive before
        have bound := two layer positive (by omega)
        omega
      have next (N : ℕ) := actualNextLayerResidual_spec
        (parameters := ⟨parameters.Lambda (n + 1), parameters.Gamma⟩) (ell := n + 1)
        (two (n + 1) (by omega) bounded) hd parameters.epsilon_positive parameters.tau
        (by omega) parameters.Lambda n capPositive rfl f0 finite
        state.1 previous.1 state.2 previous.2.1 residual previous.2.2.1 previous.2.2.2 N
      have nextFactor := actualNextLayerFactor_integrable
        ⟨parameters.Lambda (n + 1), parameters.Gamma⟩ (n + 1)
        (two (n + 1) (by omega) bounded) hd parameters.epsilon_positive parameters.tau
        f0 finite state.1 previous.1
      have nextCumulant (H : Finset ℕ) := actualNextLayerCoherentCumulant_integrable
        (parameters := ⟨parameters.Lambda (n + 1), parameters.Gamma⟩) (ell := n + 1)
        (two (n + 1) (by omega) bounded) hd parameters.epsilon_positive parameters.tau
        state.1 state.2 (by omega) f0 finite previous.1 previous.2.1 H
      simpa only [actualFactorCumulantFamily, actualLayerResidualFamily, dite_eq_left bounded,
        state, residual] using
        And.intro nextFactor (And.intro nextCumulant
          (And.intro (fun N => (next N).1) (fun N => (next N).2)))

private theorem familyMember_le {d P p : ℕ}
    (residual : ∀ N, Configuration d N → ℝ) (bounded : p ≤ P) :
    (∫ initial : Configuration d p, |residual p initial|) ≤
      actualResidualFamilyL1Max P residual := by
  let index : Fin (P + 1) := ⟨p, Nat.lt_succ_of_le bounded⟩
  exact Finset.le_sup'
    (fun q : Fin (P + 1) => ∫ initial : Configuration d q.1, |residual q.1 initial|)
    (Finset.mem_univ index)

private theorem familyMax_nonnegative {d : ℕ} (P : ℕ)
    (residual : ∀ N, Configuration d N → ℝ) :
    0 ≤ actualResidualFamilyL1Max P residual :=
  (integral_nonneg (fun initial : Configuration d 0 => abs_nonneg (residual 0 initial))).trans
    (familyMember_le residual (Nat.zero_le P))

private theorem familyMax_mono {d P Q : ℕ}
    (residual : ∀ N, Configuration d N → ℝ) (bounded : P ≤ Q) :
    actualResidualFamilyL1Max P residual ≤ actualResidualFamilyL1Max Q residual := by
  apply Finset.sup'_le
  intro p _
  exact familyMember_le residual ((Nat.le_of_lt_succ p.2).trans bounded)

private theorem previousCutoff {d : ℕ} (parameters : Proposition325Parameters)
    (dimension : parameters.DimensionCompatible d) (hd : 2 ≤ d)
    {ell : ℕ} (positive : 1 ≤ ell) (bounded : ell ≤ parameters.L) :
    parameters.Lambda ell ^ 2 * parameters.A ell ≤ parameters.A (ell - 1) := by
  have powerBound : 3 ≤ 10 * parameters.scaleDimension := by
    change parameters.scaleDimension = d at dimension
    omega
  have capPositive : 1 ≤ parameters.A ell := parameters.A_positive ell bounded
  have capToLambda : parameters.A ell ≤ parameters.Lambda ell := by
    rw [parameters.Lambda_eq ell bounded]
    calc
      parameters.A ell = parameters.A ell ^ 1 := by simp
      _ ≤ parameters.A ell ^ (10 * parameters.scaleDimension) :=
        pow_le_pow_right' capPositive (by omega)
  have lambdaPositive : 1 ≤ parameters.Lambda ell := capPositive.trans capToLambda
  rw [parameters.A_previous_eq ell positive bounded]
  calc
    parameters.Lambda ell ^ 2 * parameters.A ell ≤
        parameters.Lambda ell ^ 2 * parameters.Lambda ell :=
      Nat.mul_le_mul_left _ capToLambda
    _ = parameters.Lambda ell ^ 3 := by ring
    _ ≤ parameters.Lambda ell ^ (10 * parameters.scaleDimension) :=
      pow_le_pow_right' lambdaPositive powerBound

/-- The actual residual family obeys the closed layer sum for sufficiently
small epsilon at fixed dimension, layer count and recollision cap. The only
expansion premise is the genuine initial tensor expansion. All later L1,
expansions and family amplification are proved internally. The first-error
family norm remains the original finite maximum, with no Section-6 estimate. -/
theorem exists_pos_actualLayerResidualFamily_le_sum
    (d L Gamma : ℕ) (hd : 2 ≤ d) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ parameters : Proposition325Parameters,
        parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
        parameters.epsilon ≤ epsilon0 →
        ∀ (two : ∀ ell, 1 ≤ ell → ell ≤ parameters.L → 2 ≤ parameters.Lambda ell)
          (f0 : OneParticleProbabilityDensity d),
          (∀ point, f0 point ≠ ⊤) →
          ∀ (factor : PhasePoint d → ℝ), Integrable factor →
          ∀ cumulant : Definition514NormalizedRelabelingCoherentCumulant d,
            (∀ H, Integrable (cumulant.coherent.value H)) →
            (∀ N, ∀ᵐ initial : Configuration d N ∂volume,
              actualSignedCorrelation parameters.epsilon
                  (actualTruncatedInitialSector hd parameters.epsilon_positive parameters.Lambda
                    parameters.Gamma parameters.tau.1 0 f0) N initial =
                actualCoherentTensorDensity N factor cumulant
                  ((paperConfigurationMeasurableEquiv d N).symm initial)) →
            let residual := actualLayerResidualFamily parameters hd two f0
            let firstError : ℕ → ∀ N, Configuration d N → ℝ := fun k =>
              if active : 1 ≤ k ∧ k ≤ parameters.L then
                fun N => actualNextErrorOne
                  (parameters := ⟨parameters.Lambda k, parameters.Gamma⟩) (ell := k) (s := N)
                  (two k active.1 active.2) hd parameters.epsilon_positive parameters.tau
                  parameters.Lambda (k - 1) f0 (residual (k - 1))
              else fun _ _ => 0
            ∀ ell, ell ≤ parameters.L → ∀ s, s ≤ parameters.A ell →
              Integrable (residual ell s) ∧
                ENNReal.ofReal (∫ head : Configuration d s, |residual ell s head|) ≤
                  ∑ k ∈ Finset.Icc 1 ell,
                    ENNReal.ofReal (actualResidualFamilyL1Max (parameters.A k) (firstError k)) *
                      ∏ j ∈ Finset.Icc (k + 1) ell,
                        ENNReal.ofReal (parameters.epsilon ^
                          (-((2 * (d - 1) * (parameters.Lambda j ^ 2 * parameters.A j) : ℕ) : ℤ))) := by
  obtain ⟨epsilon0, thresholdPositive, amplification⟩ :=
    exists_pos_actualNextErrorTwo_familyL1_bound d L Gamma hd
  refine ⟨epsilon0, thresholdPositive, ?_⟩
  intro parameters dimension layers gamma small two f0 finite factor factorL1 cumulant
    cumulantL1 initialExpansion
  let residual := actualLayerResidualFamily parameters hd two f0
  let state := actualFactorCumulantFamily parameters hd two factor cumulant
  let firstError : ℕ → ∀ N, Configuration d N → ℝ := fun k =>
    if active : 1 ≤ k ∧ k ≤ parameters.L then
      fun N => actualNextErrorOne
        (parameters := ⟨parameters.Lambda k, parameters.Gamma⟩) (ell := k) (s := N)
        (two k active.1 active.2) hd parameters.epsilon_positive parameters.tau
        parameters.Lambda (k - 1) f0 (residual (k - 1))
    else fun _ _ => 0
  let E (k : ℕ) : ℝ≥0∞ :=
    ENNReal.ofReal (actualResidualFamilyL1Max (parameters.A k) (residual k))
  let a (k : ℕ) : ℝ≥0∞ :=
    ENNReal.ofReal (actualResidualFamilyL1Max (parameters.A k) (firstError k))
  let c (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal (parameters.epsilon ^
    (-((2 * (d - 1) * (parameters.Lambda k ^ 2 * parameters.A k) : ℕ) : ℤ)))
  change ∀ ell, ell ≤ parameters.L → ∀ s, s ≤ parameters.A ell →
    Integrable (residual ell s) ∧
      ENNReal.ofReal (∫ head : Configuration d s, |residual ell s head|) ≤
        ∑ k ∈ Finset.Icc 1 ell, a k * ∏ j ∈ Finset.Icc (k + 1) ell, c j
  have actual (k : ℕ) (bounded : k ≤ parameters.L) :=
    actualFamilies_spec parameters hd two f0 finite factor factorL1 cumulant cumulantL1
      initialExpansion k bounded
  have atZero : E 0 = 0 := by
    simp [E, residual, actualLayerResidualFamily, actualResidualFamilyL1Max]
  have recursion (ell : ℕ) (positive : 1 ≤ ell) (bounded : ell ≤ parameters.L) :
      E ell ≤ a ell + c ell * E (ell - 1) := by
    let P := parameters.Lambda ell ^ 2 * parameters.A ell
    let weight : ℝ := parameters.epsilon ^ (-((2 * (d - 1) * P : ℕ) : ℤ))
    have previous := actual (ell - 1) (by omega)
    have current := actual ell bounded
    have capPositive : ∀ layer, 1 ≤ layer → layer ≤ ell - 1 → 1 ≤ parameters.Lambda layer := by
      intro layer layerPositive layerBound
      have bound := two layer layerPositive (by omega)
      omega
    have capNext : parameters.Lambda (ell - 1 + 1) = parameters.Lambda ell := by
      congr 1
      omega
    have residualRead : residual ell = actualNextLayerResidual
        (parameters := ⟨parameters.Lambda ell, parameters.Gamma⟩) (ell := ell)
        (two ell positive bounded) hd parameters.epsilon_positive parameters.tau
        parameters.Lambda (ell - 1) f0 (residual (ell - 1)) := by
      cases ell with
      | zero => omega
      | succ n => simp only [residual, actualLayerResidualFamily, dite_eq_left bounded, Nat.succ_sub_one]
    have firstRead (s : ℕ) : firstError ell s = actualNextErrorOne
        (parameters := ⟨parameters.Lambda ell, parameters.Gamma⟩) (ell := ell) (s := s)
        (two ell positive bounded) hd parameters.epsilon_positive parameters.tau
        parameters.Lambda (ell - 1) f0 (residual (ell - 1)) := by
      simp only [firstError, dite_eq_left (And.intro positive bounded)]
    have each (s : ℕ) (rootBound : s ≤ parameters.A ell) :
        (∫ head : Configuration d s, |residual ell s head|) ≤
          actualResidualFamilyL1Max (parameters.A ell) (firstError ell) +
            weight * actualResidualFamilyL1Max (parameters.A (ell - 1)) (residual (ell - 1)) := by
      have split := actualNextErrors_spec
        (parameters := ⟨parameters.Lambda ell, parameters.Gamma⟩) (ell := ell) (s := s)
        (two ell positive bounded) hd parameters.epsilon_positive parameters.tau
        parameters.Lambda (ell - 1) f0 (residual (ell - 1)) positive capPositive capNext
        finite (state (ell - 1)).1 previous.1 (state (ell - 1)).2 previous.2.1
        previous.2.2.1 previous.2.2.2
      have second := amplification parameters dimension layers gamma small ell bounded s rootBound
        (two ell positive bounded) f0 finite (residual (ell - 1)) previous.2.2.1
      have splitIntegral : (∫ head : Configuration d s, |residual ell s head|) ≤
          (∫ head : Configuration d s, |firstError ell s head|) +
            ∫ head : Configuration d s,
              |actualNextErrorTwo (parameters := ⟨parameters.Lambda ell, parameters.Gamma⟩)
                (ell := ell) (two ell positive bounded) hd parameters.epsilon_positive
                parameters.tau (residual (ell - 1)) head| := by
        rw [firstRead]
        rw [← integral_add split.1.abs split.2.1.abs]
        apply integral_mono_ae (current.2.2.1 s).abs (split.1.abs.add split.2.1.abs)
        filter_upwards [split.2.2.1] with head estimate
        have sameValue := congrFun (congrFun residualRead s) head
        exact (congrArg abs sameValue).le.trans estimate.1
      have normBound := familyMax_mono (residual (ell - 1))
        (previousCutoff parameters dimension hd positive bounded)
      exact splitIntegral.trans (add_le_add
        (familyMember_le (firstError ell) rootBound)
        (second.2.trans (mul_le_mul_of_nonneg_left normBound
          (zpow_pos parameters.epsilon_positive _).le)))
    have familyBound : actualResidualFamilyL1Max (parameters.A ell) (residual ell) ≤
        actualResidualFamilyL1Max (parameters.A ell) (firstError ell) +
          weight * actualResidualFamilyL1Max (parameters.A (ell - 1)) (residual (ell - 1)) := by
      apply Finset.sup'_le
      intro s _
      exact each s.1 (Nat.le_of_lt_succ s.2)
    have nonnegative := familyMax_nonnegative (parameters.A ell) (firstError ell)
    have previousNonnegative := familyMax_nonnegative (parameters.A (ell - 1)) (residual (ell - 1))
    have result := ENNReal.ofReal_le_ofReal familyBound
    rw [ENNReal.ofReal_add nonnegative
      (mul_nonneg (zpow_pos parameters.epsilon_positive _).le previousNonnegative),
      ENNReal.ofReal_mul (zpow_pos parameters.epsilon_positive _).le] at result
    exact result
  have iterated := Boltzmann.Estimates.le_sum_prod_of_layer_recursion
    (E := E) (a := a) (c := c) (L := parameters.L) atZero recursion
  intro ell bounded s rootBound
  refine ⟨(actual ell bounded).2.2.1 s, ?_⟩
  exact (ENNReal.ofReal_le_ofReal (familyMember_le (residual ell) rootBound)).trans
    (iterated ell bounded)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualResidualFamilyIteration

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualResidualFamilyIteration
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Section4ActualAE
open Section5ActualErrorSplit Section5ActualResidualFamilyNormBound
open scoped NNReal ENNReal BigOperators
noncomputable section

/-- Public readback of the same state already used in the actual residual-family iteration. -/
def actualConstructedLayerState {d : ℕ} (parameters : Proposition325Parameters)
    (hd : 2 ≤ d)
    (two : ∀ ell, 1 ≤ ell → ell ≤ parameters.L → 2 ≤ parameters.Lambda ell)
    (factor : PhasePoint d → ℝ)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d) :
    ℕ → (PhasePoint d → ℝ) × Definition514NormalizedRelabelingCoherentCumulant d :=
  actualFactorCumulantFamily parameters hd two factor cumulant

/-- The existing state, original residual, genuine L1 and actual correlation expansion are read together. -/
theorem actualConstructedLayerState_spec {d : ℕ} (parameters : Proposition325Parameters)
    (hd : 2 ≤ d)
    (two : ∀ ell, 1 ≤ ell → ell ≤ parameters.L → 2 ≤ parameters.Lambda ell)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (factor : PhasePoint d → ℝ) (factorL1 : Integrable factor)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (cumulantL1 : ∀ H, Integrable (cumulant.coherent.value H))
    (initialExpansion : ∀ N, ∀ᵐ initial : Configuration d N ∂volume,
      actualSignedCorrelation parameters.epsilon
          (actualTruncatedInitialSector hd parameters.epsilon_positive parameters.Lambda
            parameters.Gamma parameters.tau.1 0 f0) N initial =
        actualCoherentTensorDensity N factor cumulant
          ((paperConfigurationMeasurableEquiv d N).symm initial)) :
    ∀ ell, ell ≤ parameters.L →
      let state := actualConstructedLayerState parameters hd two factor cumulant ell
      let residual := actualLayerResidualFamily parameters hd two f0 ell
      Integrable state.1 ∧ (∀ H, Integrable (state.2.coherent.value H)) ∧
        (∀ N, Integrable (residual N)) ∧
        ∀ N, ∀ᵐ initial : Configuration d N ∂volume,
          actualSignedCorrelation parameters.epsilon
              (actualTruncatedInitialSector hd parameters.epsilon_positive parameters.Lambda
                parameters.Gamma parameters.tau.1 ell f0) N initial =
            actualCoherentTensorDensity N state.1 state.2
              ((paperConfigurationMeasurableEquiv d N).symm initial) + residual N initial :=
  actualFamilies_spec parameters hd two f0 finite factor factorL1 cumulant cumulantL1 initialExpansion

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualResidualFamilyIteration
