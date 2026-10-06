module

public import Boltzmann.HardSphere.ConcreteHistoryOracleFirstBandObstruction
public import Boltzmann.HardSphere.TruncatedCorrelation

/-!
# First-layer readback at the existing physical source interface

The historical path remains for imports. Its three former impossibility
results for certified contexts, sector dynamics and grand-canonical dynamics
used only the superseded before-tau-implies-zero rule. They are retired.
This module now records the actual corrected first-layer readback at those
interfaces. It does not construct global semantic soundness or claim a
Section-15 physical error estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open scoped NNReal

/-- The certified physical context uses one layer at a positive first-band query. -/
theorem SemanticallyCertifiedDefinition43TruncationContext.prefixLayerIndex_eq_one_of_firstBand
    {d N : ℕ} {epsilon : ℝ} {tau terminal : ℝ≥0} {Lambda Gamma : ℕ}
    (context : SemanticallyCertifiedDefinition43TruncationContext d N epsilon tau Lambda Gamma)
    (history : AdmissibleHistory d N epsilon terminal)
    (positive : 0 < terminal) (bounded : terminal ≤ tau) :
    (context.reductionOracle.layerIndex terminal history).1 = 1 :=
  context.reductionOracle.selectedLayerIndex_eq_one_of_firstBand terminal history positive bounded

/-- The same first-layer readback holds in every actual sector component. -/
theorem Definition48SectorDynamics.prefixLayerIndex_eq_one_of_firstBand
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters)
    (ell : Definition48PositiveLayerIndex parameters.L) {terminal : ℝ≥0}
    (history : AdmissibleHistory d N parameters.epsilon terminal)
    (positive : 0 < terminal) (bounded : terminal ≤ parameters.tau) :
    ((dynamics.truncation ell).reductionOracle.layerIndex terminal history).1 = 1 :=
  (dynamics.truncation ell).prefixLayerIndex_eq_one_of_firstBand history positive bounded

end Boltzmann.HardSphere
