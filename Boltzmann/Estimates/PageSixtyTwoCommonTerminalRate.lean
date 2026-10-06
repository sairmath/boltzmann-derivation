module

public import Boltzmann.Estimates.MaxwellianDensity
public import Boltzmann.Estimates.Proposition325ExactRootFiberMainEstimateContextBoundary
public import Boltzmann.Estimates.Proposition325RepresentationNeutralMainEstimates

/-!
# Representation-neutral terminal Step-3 and Step-5 budgets

## Source map

Equation (1.18) on printed page 6 is the correlation error eventually bounded
by the five contributions assembled on printed page 62.  Equation (3.15) on
printed page 34 expands the truncated correlation into cumulant and tensor
factors.  Proposition 5.16 on printed page 49 fixes `E_empty = 1` by
convention; the final assembly uses that normalization when it separates the
empty subset, while this module supplies only the common tensor mass factor.

Proposition 6.1 on printed page 61 supplies the final-layer approximation-to-
solution gap used by Step 3 on printed page 62.  After the existing Bol-to-`L1`
conversion, its exact right-hand side is the one-particle gap below, with
weight `beta_L`, exponent `theta_L`, the unit-ball volume, and the Gaussian
mass unchanged.  The mass bound is exactly one plus that gap.  Step 3 uses
`s * massBound^(s - 1) * oneParticleGap`; Step 4 reuses the same mass bound in
the nonempty-cumulant terms; and Step 5 uses the displayed excluded-overlap
constant, including the dimension, Maxwellian amplitude, beta, and Euclidean
ball-volume normalization.

## Representation boundary and nonclaims

All four quantities depend only on `MainEstimateCommonContext`; no class
enumeration or integral realization occurs.  They are definitionally the
terminal quantities in the representation-neutral final assembly, with the
same parameters, epsilon, dimension, layer count, weight, and exponent.  The
three lexical imports are the direct owners of the Maxwellian constants, the
common context, and its representation-independent layer projections.
Every declaration is all-dimensional: no upper bound on `d` is introduced.
The Step-5 amplitude remains under `ENNReal.ofReal A`, with no new sign premise.

The two propagation theorems only transport explicitly supplied terminal
bounds along `s <= A_L`.  This module constructs no epsilon threshold, rate
allocation, high-dimensional remainder estimate, complete Formulae package,
legacy enumeration, reverse representation map, or aggregate-to-termwise
inference.  It proves neither Proposition 5.18 nor a uniform-time or Theorem 1
conclusion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The exact terminal one-particle gap on the common context. -/
def commonFinalOneParticleGap (ctx : MainEstimateCommonContext d) : ℝ≥0∞ :=
  volume (Metric.closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
    (gaussianMass (ctx.weight ctx.layerCount) d *
      ENNReal.ofReal
        (ctx.parameters.epsilon ^ ctx.exponent ctx.layerCount))

/-- The exact common mass bound used in Steps 3 and 4. -/
def commonFinalMassBound (ctx : MainEstimateCommonContext d) : ℝ≥0∞ :=
  1 + commonFinalOneParticleGap ctx

/-- The exact common-context Step-3 tensor-difference contribution. -/
def commonFinalStepThreeBudget
    (ctx : MainEstimateCommonContext d) (s : ℕ) : ℝ≥0∞ :=
  (s : ℝ≥0∞) * commonFinalMassBound ctx ^ (s - 1) *
    commonFinalOneParticleGap ctx

/-- The exact common-context Step-5 excluded-overlap contribution. -/
def commonFinalStepFiveBudget
    (ctx : MainEstimateCommonContext d) (s : ℕ) (A : ℝ) : ℝ≥0∞ :=
  (s : ℝ≥0∞) ^ 2 *
    ((ENNReal.ofReal A *
        ENNReal.ofReal
          ((Real.pi / (2 * ctx.beta)) ^ ((d : ℝ) / 2))) *
      ((ENNReal.ofReal ctx.parameters.epsilon) ^ d *
        euclideanBallVolumeConstant d))

/-- The terminal-cap instance is largest for the common Step-3 budget. -/
theorem commonFinalStepThreeBudget_mono_to_terminal
    {ctx : MainEstimateCommonContext d} {s : ℕ}
    (hs : s ≤ ctx.parameters.A ctx.layerCount) :
    commonFinalStepThreeBudget ctx s ≤
      commonFinalStepThreeBudget ctx (ctx.parameters.A ctx.layerCount) := by
  unfold commonFinalStepThreeBudget
  have hmass : 1 ≤ commonFinalMassBound ctx := by
    unfold commonFinalMassBound
    exact le_add_right le_rfl
  have hsub : s - 1 ≤ ctx.parameters.A ctx.layerCount - 1 :=
    Nat.sub_le_sub_right hs 1
  gcongr

/-- The terminal-cap instance is largest for the common Step-5 budget. -/
theorem commonFinalStepFiveBudget_mono_to_terminal
    {ctx : MainEstimateCommonContext d} {s : ℕ} {A : ℝ}
    (hs : s ≤ ctx.parameters.A ctx.layerCount) :
    commonFinalStepFiveBudget ctx s A ≤
      commonFinalStepFiveBudget ctx (ctx.parameters.A ctx.layerCount) A := by
  unfold commonFinalStepFiveBudget
  gcongr

/-- A supplied terminal Step-3 threshold propagates through the full paper
particle range. -/
theorem commonFinalStepThreeBudget_le_epsilonPower_of_terminal
    {ctx : MainEstimateCommonContext d} {s : ℕ} {rho : ℝ}
    (hs : s ≤ ctx.parameters.A ctx.layerCount)
    (hthreshold :
      commonFinalStepThreeBudget ctx (ctx.parameters.A ctx.layerCount) ≤
        ENNReal.ofReal (ctx.parameters.epsilon ^ rho)) :
    commonFinalStepThreeBudget ctx s ≤
      ENNReal.ofReal (ctx.parameters.epsilon ^ rho) :=
  (commonFinalStepThreeBudget_mono_to_terminal hs).trans hthreshold

/-- A supplied terminal Step-5 threshold propagates through the full paper
particle range. -/
theorem commonFinalStepFiveBudget_le_epsilonPower_of_terminal
    {ctx : MainEstimateCommonContext d} {s : ℕ} {A rho : ℝ}
    (hs : s ≤ ctx.parameters.A ctx.layerCount)
    (hthreshold :
      commonFinalStepFiveBudget ctx (ctx.parameters.A ctx.layerCount) A ≤
        ENNReal.ofReal (ctx.parameters.epsilon ^ rho)) :
    commonFinalStepFiveBudget ctx s A ≤
      ENNReal.ofReal (ctx.parameters.epsilon ^ rho) :=
  (commonFinalStepFiveBudget_mono_to_terminal hs).trans hthreshold

end

end Boltzmann.Estimates

#print axioms Boltzmann.Estimates.commonFinalOneParticleGap
#print axioms Boltzmann.Estimates.commonFinalMassBound
#print axioms Boltzmann.Estimates.commonFinalStepThreeBudget
#print axioms Boltzmann.Estimates.commonFinalStepFiveBudget
#print axioms Boltzmann.Estimates.commonFinalStepThreeBudget_mono_to_terminal
#print axioms Boltzmann.Estimates.commonFinalStepFiveBudget_mono_to_terminal
#print axioms Boltzmann.Estimates.commonFinalStepThreeBudget_le_epsilonPower_of_terminal
#print axioms Boltzmann.Estimates.commonFinalStepFiveBudget_le_epsilonPower_of_terminal
