module

public import Boltzmann.Main.Proposition518Equation579ClassicalInitialDensityCumulantConsumer
public import Boltzmann.Estimates.Section6ActualFullTruncationClassReadback

/-!
# The spatial density supply of the Proposition 6.3 context head

Locked arXiv:2408.07818v3: equation (1.16) (the essential-supremum Maxwellian
bound on `[0, T]`, printed p. 6), the initial condition of (1.13), and the
reduction (3.20) of the truncation error to the earlier layers (Sections 3 and
15), whose Lean form on the actual objects
(`exists_pos_actualErrorCorrelation_le_fullLayerWholeClassPLUSSum_fixedScales`)
takes an almost-everywhere spatial density bound `rho ≠ ⊤` of the initial law,
fixed before `epsilon0`.

The context heads of Proposition 6.3 (`CoveredP63ContextualProducer` and
`CoveredP63ContextualProducerSmallWidth`) hand the producer a classical
solution `q` with `q 0 = f0` and the Maxwellian bound (1.16) of `q` on
`[0, T]`. Evaluating (1.16) at `t = 0` and integrating the velocity Gaussian
gives the spatial density bound with the constant
`ENNReal.ofReal A * gaussianMass (2 * beta) d`, which depends only on
`d, beta, A`.

## What is proved

* `coveredP63SpatialDensityConstant d beta A` and its finiteness for `beta > 0`.
* `coveredP63_aeSpatialDensityBound`: the head's solution and Maxwellian bound
  give `AESpatialDensityBound f0 (coveredP63SpatialDensityConstant d beta A)`.
* `exists_pos_actualErrorCorrelation_le_fullLayerWholeClassPLUSSum_ofMaxwellian`:
  the proved (3.20) reduction with that density bound, for every `s` in the
  (6.5) range `s ≤ A_L`; its threshold depends only on `d, L, beta, A`, so it is
  fixed before every parameter block, initial law, horizon and solution.

## Nonclaims

No bound on the whole-class PLUS masses or on the residual masses is proved
here, so (6.5) is not claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.Proposition63SmallWidth

open MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Boltzmann.Kinetic
open Boltzmann.Estimates Boltzmann.HardSphere Boltzmann.HardSphere.Section4ActualAE
open Boltzmann.Estimates.Section6ActualFullTruncationClassReadback
open scoped ENNReal NNReal BigOperators

noncomputable section

/-- The spatial density constant supplied by the Proposition 6.3 head: `A`
times the velocity integral of the Gaussian `e^(-2 beta |v|^2)` of (1.16). It
depends only on `d`, `beta` and `A`. -/
def coveredP63SpatialDensityConstant (d : ℕ) (beta A : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal A * gaussianMass (2 * beta) d

/-- The spatial density constant is finite for `beta > 0`. -/
theorem coveredP63SpatialDensityConstant_ne_top (d : ℕ) {beta : ℝ} (A : ℝ)
    (positiveBeta : 0 < beta) : coveredP63SpatialDensityConstant d beta A ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (gaussianMass_ne_top (by positivity : 0 < 2 * beta) d)

/-- **The spatial density bound from the head's data.** A classical solution
`q` on `[0, T]` with `q 0 = f0` and the Maxwellian bound (1.16) gives the
almost-everywhere spatial density bound of the initial law, with the constant
`coveredP63SpatialDensityConstant d beta A`. -/
theorem coveredP63_aeSpatialDensityBound {d : ℕ} {T beta A : ℝ} (nonnegativeT : 0 ≤ T)
    (f0 : OneParticleProbabilityDensity d) {q : TimeDependentDensity d}
    (solution : FiniteIntervalClassicalBoltzmannSolution T f0 q)
    (maxwellian : Boltzmann.Main.maxwellianEssSupBound beta A q T) :
    AESpatialDensityBound (fun point => f0 point) (coveredP63SpatialDensityConstant d beta A) :=
  Boltzmann.Main.aeSpatialDensityBound_initial_of_finiteIntervalClassicalSolution_maxwellianEssSupBound
    nonnegativeT f0 solution maxwellian

/-- **The (3.20) reduction from the head's data.** The proved reduction
`exists_pos_actualErrorCorrelation_le_fullLayerWholeClassPLUSSum_fixedScales`
at the density constant `coveredP63SpatialDensityConstant d beta A`: its
threshold depends only on `d, L, beta, A`, and for every `s ≤ A_L` the actual
signed truncation-error correlation is at most twice the sum, over the earlier
layers, of the whole-class PLUS masses and the positive prior residual masses,
for every initial law that starts a classical solution with the Maxwellian
bound (1.16). -/
theorem exists_pos_actualErrorCorrelation_le_fullLayerWholeClassPLUSSum_ofMaxwellian
    (d L : ℕ) (hd : 2 ≤ d) {beta : ℝ} (A : ℝ) (positiveBeta : 0 < beta) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ parameters : Proposition325Parameters,
        parameters.DimensionCompatible d → parameters.L = L →
        parameters.epsilon ≤ epsilon0 →
        ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
          (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
          (T : ℝ) (q : TimeDependentDensity d), 0 ≤ T →
          FiniteIntervalClassicalBoltzmannSolution T f0 q →
          Boltzmann.Main.maxwellianEssSupBound beta A q T →
          ∀ s : ℕ, s ≤ parameters.A parameters.L →
            (∫⁻ head : Configuration d s,
              ENNReal.ofReal |actualSignedCorrelation parameters.epsilon
                (actualErrorInitialSector hd parameters.epsilon_positive parameters.Lambda
                  parameters.Gamma parameters.tau.1 parameters.tau.2 parameters.L f0) s head|) ≤
              2 * ∑ prior : Fin parameters.L,
                (actualFullTruncationWholeClassPLUSLayerMass parameters hd two f0 finite s prior +
                  actualFullTruncationPreviousResidualLayerMass parameters hd two f0 s prior) := by
  obtain ⟨epsilon0, positive0, reduction⟩ :=
    exists_pos_actualErrorCorrelation_le_fullLayerWholeClassPLUSSum_fixedScales d L
      (coveredP63SpatialDensityConstant d beta A) hd
      (coveredP63SpatialDensityConstant_ne_top d A positiveBeta)
  refine ⟨epsilon0, positive0, ?_⟩
  intro parameters compatible sameL small two f0 finite T q nonnegativeT solution maxwellian
    s sRange
  exact reduction parameters compatible sameL small two f0 finite
    (coveredP63_aeSpatialDensityBound nonnegativeT f0 solution maxwellian) s
    ((parameters.A_terminal_spec s).1 sRange)

end

end Boltzmann.Main.Proposition63SmallWidth
