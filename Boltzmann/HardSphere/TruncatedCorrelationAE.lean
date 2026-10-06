module

public import Boltzmann.HardSphere.TruncatedDomainAE

/-!
# Section 4.3 transport laws on almost-everywhere realizations

Locked source: arXiv:2408.07818v3, Proposition 4.5(4) and equation (4.4),
printed page 35; Section 4.3, printed pages 37-39.

The three facts about the bundled transport that the Section-4.3 chain uses
from the total carrier, restated on the repaired one: the integral identity
of equation (4.4), pointwise positivity, and additivity on integrable
densities.  Each proof is the present one with the almost-everywhere fiber
sum in place of the total one.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open MeasureTheory ModifiedDynamicsAERealization
open scoped NNReal ENNReal

noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {Pro : ModifiedGoverningProperty d N epsilon}

/-- Equation (4.4) for the repaired bundled transport. -/
theorem integral_definition48AEModifiedTransport
    (realization : ModifiedDynamicsAERealization epsilon Pro)
    (preservesIntegral : realization.PreservesL1Integral)
    (t : ℝ≥0) (density : Definition48IntegrableSectorDensity d N) :
    (∫ z, definition48AEModifiedTransport realization preservesIntegral t density z ∂volume) =
      ∫ z, density z ∂volume :=
  (preservesIntegral t density.toFun density.integrable).integral_eq

/-- The repaired fiber sum preserves pointwise nonnegativity. -/
theorem definition48AEModifiedTransport_nonnegative
    (realization : ModifiedDynamicsAERealization epsilon Pro)
    (preservesIntegral : realization.PreservesL1Integral)
    (t : ℝ≥0) (density : Definition48IntegrableSectorDensity d N)
    (nonnegative : density.Nonnegative) :
    (definition48AEModifiedTransport realization preservesIntegral t density).Nonnegative := by
  intro z
  rw [definition48AEModifiedTransport_apply, flowOperator_eq_tsum]
  exact tsum_nonneg fun input => nonnegative input.1

/-- The repaired fiber sum is additive on integrable real sector densities. -/
theorem definition48AEModifiedTransport_add
    (realization : ModifiedDynamicsAERealization epsilon Pro)
    (preservesIntegral : realization.PreservesL1Integral)
    (t : ℝ≥0) (first second : Definition48IntegrableSectorDensity d N) :
    definition48AEModifiedTransport realization preservesIntegral t
        (definition48DensityAdd first second) =
      definition48DensityAdd
        (definition48AEModifiedTransport realization preservesIntegral t first)
        (definition48AEModifiedTransport realization preservesIntegral t second) := by
  apply Definition48IntegrableSectorDensity.ext
  intro z
  simp only [definition48AEModifiedTransport_apply, definition48DensityAdd_apply]
  rw [flowOperator_eq_tsum, flowOperator_eq_tsum, flowOperator_eq_tsum]
  exact ((preservesIntegral t first.toFun first.integrable).fiberSummable z).tsum_add
    ((preservesIntegral t second.toFun second.integrable).fiberSummable z)

end

end Boltzmann.HardSphere
