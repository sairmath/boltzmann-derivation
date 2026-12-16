module

public import Boltzmann.HardSphere.Proposition512Equation538IntegralTsumMajorant
public import Boltzmann.HardSphere.Proposition512Equation539PhysicalRegularConcreteNormMajorant

/-!
# Concrete majorant reduction for the regular equation-(5.38) L1 boundary

The concrete factorized equation-(5.29) realization supplies a pointwise
weighted unsigned majorant for each regular equation-(5.38) tail summand.
This module combines that exact pointwise estimate with the generic
norm-majorant constructor for `Definition538IntegralTsumBoundary`.

The weighted majorant's own infinite-tail `L1` boundary and measurability of
the signed target terms remain explicit.  In particular, pointwise signed
factorial-series summability is not used as integrated-norm summability.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

/-- A genuine permutationwise `L1` boundary for the concrete weighted
unsigned majorant, together with target-term measurability and exact
equation-(5.10) factor provenance, constructs the literal signed tail
boundary.  No signed scalar summability is used as a norm-summability input. -/
theorem definition539RegularPostL1OrbitTailSummand_integralTsumBoundary_of_weightedUnsignedMajorant
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (realization : Definition510Equation529CarrierExactFactorizedRealization
      d (i.1 + 1) parameters.epsilon parameters.positiveLayerWidth)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (z : PaperConfiguration d s)
    (permutation : NonrootLinePermutation
      (definition511FRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).1)
    (truncated_eq :
      let index : Definition511FRemark513OrbitIndex
          (parameters.definition57ParametersAt i) (i.1 + 1) s :=
        ⟨definition511Class, permutation⟩
      let representative := definition539RegularOrbitExactRepresentative index
      let molecule := definition57ExactFToOneLayerMolecule
        (parameters.definition57ParametersAt i) (i.1 + 1) s representative
      ∀ configuration,
        realization.truncatedFactors.multiplier molecule configuration =
          (realization.associated molecule).moleculeIndicator configuration)
    (majorantBoundary : Definition538IntegralTsumBoundary volume
      (fun k
        (nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
          (d := d) i definition511Class) ↦
        definition539RegularPostL1OrbitWeightedUnsignedMajorant data i
          realization definition511Class z permutation k nonroot))
    (tailSummand_aestronglyMeasurable : ∀ k,
      AEStronglyMeasurable
        (fun nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
            (d := d) i definition511Class ↦
          definition539RegularPostL1OrbitTailSummand data i
            realization.toPresentation.artificialPenroseOperator
              definition511Class z permutation k nonroot)
        volume) :
    Definition538IntegralTsumBoundary volume
      (fun k
        (nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
          (d := d) i definition511Class) ↦
        definition539RegularPostL1OrbitTailSummand data i
          realization.toPresentation.artificialPenroseOperator
            definition511Class z permutation k nonroot) := by
  apply Definition538IntegralTsumBoundary.of_norm_le majorantBoundary
    tailSummand_aestronglyMeasurable
  intro k
  exact Filter.Eventually.of_forall fun nonroot ↦
    definition539RegularPostL1OrbitTailSummand_norm_le_weightedUnsignedMajorant
      data i realization definition511Class z permutation k nonroot
        truncated_eq

end

end Boltzmann.HardSphere
