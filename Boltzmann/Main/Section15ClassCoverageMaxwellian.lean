module

public import Boltzmann.Estimates.Section15ClassCoverageReadback
public import Boltzmann.Main.Proposition63SmallWidthSpatialDensity

/-!
# Section 15 class coverage: the supplied-class (3.20) readback from the head's data

Source: arXiv:2408.07818v3, equation (1.16) (printed page 6), equation (3.20)
(printed page 34), and the proof of Proposition 6.3 assuming Proposition 15.1
(printed pages 178--179).

`exists_pos_actualErrorCorrelation_le_fullLayerSuppliedClassPLUSSum_ofMaxwellian`
is the supplied-class readback
(`exists_pos_actualErrorCorrelation_le_fullLayerSuppliedClassPLUSSum_fixedScales`)
at the spatial density constant `coveredP63SpatialDensityConstant d beta A`
that the Proposition 6.3 head's classical solution and Maxwellian bound
supply (`coveredP63_aeSpatialDensityBound`).  Its threshold depends only on
`d, L, beta, A`.  It is the twin of
`exists_pos_actualErrorCorrelation_le_fullLayerWholeClassPLUSSum_ofMaxwellian`
with the class sums restricted to the classes that the Chapter 15 class
statement treats.

Nonclaims: no bound of a whole-class PLUS or of a residual mass is proved, so
(6.5) is not claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.Section15ClassCoverage

open MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Boltzmann.Kinetic
open Boltzmann.Estimates Boltzmann.HardSphere Boltzmann.HardSphere.Section4ActualAE
open Boltzmann.Estimates.Section6ActualFullTruncationClassReadback
open Boltzmann.Estimates.Section15ClassCoverage
open Boltzmann.Main.Proposition63SmallWidth
open scoped ENNReal NNReal BigOperators

noncomputable section

/-- **The supplied-class (3.20) readback from the head's data.**  For every
`s ≤ A_L`, the actual signed truncation-error correlation is at most twice the
sum, over the earlier layers, of the whole-class PLUS masses of the classes
that the Chapter 15 class statement treats and FRONT's positive-prior
residual masses, for every initial law that starts a classical solution with
the Maxwellian bound (1.16).  The threshold depends only on `d, L, beta, A`. -/
theorem exists_pos_actualErrorCorrelation_le_fullLayerSuppliedClassPLUSSum_ofMaxwellian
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
                (actualFullTruncationSuppliedClassPLUSLayerMass parameters hd two f0 finite s prior +
                  actualFullTruncationPreviousResidualLayerMass parameters hd two f0 s prior) := by
  obtain ⟨epsilon0, positive0, reduction⟩ :=
    exists_pos_actualErrorCorrelation_le_fullLayerSuppliedClassPLUSSum_fixedScales d L
      (coveredP63SpatialDensityConstant d beta A) hd
      (coveredP63SpatialDensityConstant_ne_top d A positiveBeta)
  refine ⟨epsilon0, positive0, ?_⟩
  intro parameters compatible sameL small two f0 finite T q nonnegativeT solution maxwellian
    s sRange
  exact reduction parameters compatible sameL small two f0 finite
    (coveredP63_aeSpatialDensityBound nonnegativeT f0 solution maxwellian) s
    ((parameters.A_terminal_spec s).1 sRange)

end

end Boltzmann.Main.Section15ClassCoverage
