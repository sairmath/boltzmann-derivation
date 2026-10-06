module

public import Boltzmann.Estimates.Section6ActualFullTruncationCorrelationBound
public import Boltzmann.Estimates.Section6ActualResidualPaymentWidth

/-!
# The actual equation-(3.20) full source over all positive layers

The ALLSRC skeleton: the complete (3.20) source with its rate over all
positive layers. The physical objects are the published ones:

* `actualAllSourceLayerBadMass`: at one positive layer and one tail
  length, the physical bad-word source mass with the previous-layer
  truncated-sector integrand (the literal Section-15 bad domain with the
  actual ordered density after that many layers);
* `actualAllSourceBadMassTail`: the inverse-factorial tail sum over all
  positive layers consumed by the actual (6.5) correlation bound.

The landed correlation bound
(`actualErrorCorrelation_lintegral_le_physicalBadMass`) is repackaged at
these named objects: the actual signed truncation correlation is bounded
by twice the root epsilon factor times the full (3.20) source.

The rate over all positive layers is the named premise
`ActualAllSourceLayerRate`: each layer's bad-source mass is bounded by
its scalar rate. The truncation-class piece merges the physical cover
(`ae_actualPositiveLayer_physicalBadSource_topClassCover`) and the
whole-class PLUS bound (`actualPositiveLayerTruncationFullPLUSSum`); the
Err((l-1)tau) piece is the previous-layer total error, controlled by
(3.19)/(6.4). Both discharge routes remain upstream obligations; this
module proves no rate.

The Err((l-1)tau) wiring is proved here for when (6.4) lands:
`exists_pos_actualPreviousLayerErrorRate_of_equation64` pays the
previous-layer total error (the actual residual family) at any rate rho
from the all-positive-layer (6.4) at the fixed numerical width, through
the landed (3.19) Step-2 closure
(`Section6ActualResidualPaymentWidth.exists_pos_actualResidual_L1_le_epsilonPower_fixedPaymentWidth`).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6ActualEquation320AllSource

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Boltzmann.HardSphere Boltzmann.HardSphere.Section4ActualAE
open Boltzmann.HardSphere.Section15 Section6ActualFullTruncationBadMass
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5ActualConstructedErrorFamily Section5ActualResidualFamilyIteration
open Section5InitialGainActualFamily Section6ActualFullTruncationCorrelationBound
open scoped NNReal ENNReal BigOperators

noncomputable section

variable {d : ℕ} {parameters : Proposition325Parameters}
  (hd : 2 ≤ d)
  (two : ∀ layer, 1 ≤ layer → layer ≤ parameters.L → 2 ≤ parameters.Lambda layer)
  (f0 : OneParticleProbabilityDensity d)

/-- The actual (3.20) full source at one positive layer and one tail
length: the physical bad-word source mass with the previous-layer
truncated-sector integrand. -/
def actualAllSourceLayerBadMass (N : ℕ) (i : Fin parameters.L) : ℝ≥0∞ :=
  ∫⁻ initial : Configuration d N in
    section15PhysicalBadWordSource parameters.epsilon_positive
      (section15PhysicalSectorLabels N) (parameters.Lambda (i.1 + 1))
      parameters.Gamma (parameters.tau.1 : ℝ),
    ENNReal.ofReal |actualTruncatedInitialSector hd parameters.epsilon_positive
      parameters.Lambda parameters.Gamma parameters.tau.1 i.1 f0 N initial|

/-- The actual (3.20) full source over all positive layers: the bad-mass
tail sum consumed by the actual (6.5) correlation bound. -/
def actualAllSourceBadMassTail (s : ℕ) : ℝ≥0∞ :=
  ∑' n : ℕ, inverseFactorial n * ∑ i : Fin parameters.L,
    actualAllSourceLayerBadMass hd f0 (s + n) i

/-- The actual (6.5) signed correlation is bounded by the full (3.20)
source. This is the landed physical bad-mass bound repackaged at the
named objects; no rate is asserted. -/
theorem actualErrorCorrelation_lintegral_le_allSourceBadMassTail (s : ℕ)
    (two : ∀ layer, 1 ≤ layer → layer ≤ parameters.L → 2 ≤ parameters.Lambda layer) :
    (∫⁻ head : Configuration d s,
      ENNReal.ofReal |actualSignedCorrelation parameters.epsilon
        (actualErrorInitialSector hd parameters.epsilon_positive parameters.Lambda
          parameters.Gamma parameters.tau.1 parameters.tau.2 parameters.L f0) s head|) ≤
      2 * ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
        actualAllSourceBadMassTail (parameters := parameters) hd f0 s :=
  actualErrorCorrelation_lintegral_le_physicalBadMass parameters hd two f0 s

/-- The named (3.20) rate over all positive layers: every positive
layer's actual bad-source mass is bounded by its scalar rate. The
truncation-class piece merges the physical cover and the whole-class
PLUS bound; the Err((l-1)tau) piece is controlled by (3.19)/(6.4). Both
remain upstream obligations; this skeleton proves no rate. -/
def ActualAllSourceLayerRate (layerRate : ℕ → Fin parameters.L → ℝ) : Prop :=
  ∀ (N : ℕ) (i : Fin parameters.L),
    actualAllSourceLayerBadMass hd f0 N i ≤ ENNReal.ofReal (layerRate N i)

/-- From the named per-layer rate, the full (3.20) source is bounded by
the rate tail, and so is the actual (6.5) signed correlation. -/
theorem actualErrorCorrelation_lintegral_le_allSourceRate
    (layerRate : ℕ → Fin parameters.L → ℝ)
    (rate : ActualAllSourceLayerRate hd f0 layerRate) (s : ℕ)
    (two : ∀ layer, 1 ≤ layer → layer ≤ parameters.L → 2 ≤ parameters.Lambda layer) :
    (∫⁻ head : Configuration d s,
      ENNReal.ofReal |actualSignedCorrelation parameters.epsilon
        (actualErrorInitialSector hd parameters.epsilon_positive parameters.Lambda
          parameters.Gamma parameters.tau.1 parameters.tau.2 parameters.L f0) s head|) ≤
      2 * ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
        ∑' n : ℕ, inverseFactorial n * ∑ i : Fin parameters.L,
          ENNReal.ofReal (layerRate (s + n) i) := by
  apply (actualErrorCorrelation_lintegral_le_allSourceBadMassTail hd f0 s two).trans
  apply mul_le_mul_right
  apply ENNReal.tsum_le_tsum
  intro n
  apply mul_le_mul_right
  exact Finset.sum_le_sum (fun i _ => rate (s + n) i)

/-- The Err((l-1)tau) wiring: one uniform threshold, fixed before the
actual parameter block, under which the all-positive-layer (6.4) at the
fixed numerical width pays the terminal previous-layer total error (the
actual residual family) at rate rho through the landed (3.19) Step-2
closure. The (6.4) premise is exactly `BlueprintActualEquation64` at
every positive layer; it is named, not proved. -/
theorem exists_pos_actualPreviousLayerErrorRate_of_equation64
    (L : ℕ) (paymentWidth : PositiveLayerWidth) (rho : ℝ)
    (positiveLayers : 1 ≤ L) (paymentSmall : (paymentWidth.1 : ℝ) < 1) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters) (compatible : parameters.DimensionCompatible d),
        parameters.L = L → parameters.epsilon ≤ epsilon0 →
        ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
          (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
          (convention : InitialLinkBoundaryConvention)
          (_family : ActualChapter5Family parameters hd two f0 finite compatible convention),
          (∀ (ell : PositiveCumulantLayerIndex parameters.L) (s : ℕ),
            1 ≤ s → s ≤ parameters.A ell.1 →
            (∫⁻ head : Configuration d s,
              ENNReal.ofReal
                |actualConstructedFirstErrorFamily parameters hd two f0 ell.1 s head|) ≤
              ENNReal.ofReal ((paymentWidth.1 : ℝ) ^ ((parameters.Lambda ell.1 : ℝ) / 10))) →
          ∀ s : ℕ, s ≤ parameters.A parameters.L →
            (∫⁻ head : Configuration d s,
              ENNReal.ofReal |actualLayerResidualFamily parameters hd two f0 parameters.L s head|) ≤
              ENNReal.ofReal (parameters.epsilon ^ rho) := by
  obtain ⟨epsilon0, positive, bound⟩ :=
    Section6ActualResidualPaymentWidth.exists_pos_actualResidual_L1_le_epsilonPower_fixedPaymentWidth
      d L paymentWidth rho hd positiveLayers paymentSmall
  refine ⟨epsilon0, positive, ?_⟩
  intro parameters compatible sameL small twoData f0Data finite convention family equation64
    s cutoff
  exact bound parameters compatible sameL small twoData f0Data finite convention family
    (fun k p positiveP capP => equation64 k p positiveP capP) s cutoff

end
end Boltzmann.Estimates.Section6ActualEquation320AllSource
