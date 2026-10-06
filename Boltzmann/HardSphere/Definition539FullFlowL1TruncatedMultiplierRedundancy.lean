module

public import Boltzmann.HardSphere.Proposition512Equation539PhysicalPaperRootRegularIntegratedFullFlowL1Constructor

/-!
# The FullFlow/L1 truncated-multiplier field is already implied

The paper-root equation-(5.33) endpoints carry, as a separate premise, the
equation-(5.10) truncated-multiplier provenance at every Definition-5.11 class
and every nonroot permutation: that is what the concrete regular majorant
reduction needs.  The FullFlow/L1 constructor boundary carries the same
statement again as its `truncated_eq` field, at the one transported target
permutation.

The two are not independent.  This module proves that the endpoint's premise
implies the field, so a caller who already supplies the former has the latter
for free.

That is the only redundancy in the boundary.  Its remaining twelve fields are
genuine and irreducible in the present library: two are data of the source and
tail coordinates, three are measurable charts, and the rest are the identities
and integrability statements that fixed-retained Proposition 4.5(4) consumes.
None of them is discharged here, and no constructor of the boundary is claimed.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

/-- The endpoint's truncated-multiplier premise, quantified over all classes
and nonroot permutations, implies the `truncated_eq` field of the FullFlow/L1
constructor boundary at the transported target permutation. -/
theorem definition539PhysicalPaperRootRegularIntegratedFullFlowL1_truncated_eq_of_truncatedMultiplier
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {z : PaperConfiguration d s}
    (classFirst : Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary
      data i family sources (paperConfigurationToConfiguration z))
    (realization : Definition510Equation529CarrierExactFactorizedRealization
      d (i.1 + 1) parameters.epsilon parameters.positiveLayerWidth)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (k : ℕ)
    (supported : Definition538PhysicalPaperRootRealizedRegularClassTailSupport
      sources definition511Class k)
    (sourcePermutation : NonrootLinePermutation
      (definition537PhysicalPaperRootRealizedRegularPlacementAnchor
        ((classFirst.localOrbit definition511Class k supported)
          |>.representative.2)).representative.1)
    (truncated_multiplier : ∀
        (targetClass : Definition511F
          (parameters.definition57ParametersAt i) (i.1 + 1) s)
        (targetPermutation : NonrootLinePermutation
          (definition511FRemark513ChosenNormalizedRepresentative
            (parameters.definition57ParametersAt i) (i.1 + 1) s
            targetClass).1),
      let index : Definition511FRemark513OrbitIndex
          (parameters.definition57ParametersAt i) (i.1 + 1) s :=
        ⟨targetClass, targetPermutation⟩
      let representative := definition539RegularOrbitExactRepresentative index
      let molecule := definition57ExactFToOneLayerMolecule
        (parameters.definition57ParametersAt i) (i.1 + 1) s representative
      ∀ configuration,
        realization.truncatedFactors.multiplier molecule configuration =
          (realization.associated molecule).moleculeIndicator configuration) :
    let targetPermutation :=
      regularCanonicalNormalizationPermutationTransport
        (definition537PhysicalPaperRootRealizedRegularPlacementAnchor
          ((classFirst.localOrbit definition511Class k supported)
            |>.representative.2)) sourcePermutation
    let representative := definition539RegularOrbitExactRepresentative
      ⟨definition511Class, targetPermutation⟩
    let molecule := definition57ExactFToOneLayerMolecule
      (parameters.definition57ParametersAt i) (i.1 + 1) s representative
    ∀ configuration,
      realization.truncatedFactors.multiplier molecule configuration =
        (realization.associated molecule).moleculeIndicator configuration
  :=
  truncated_multiplier definition511Class
    (regularCanonicalNormalizationPermutationTransport
      (definition537PhysicalPaperRootRealizedRegularPlacementAnchor
        ((classFirst.localOrbit definition511Class k supported)
          |>.representative.2)) sourcePermutation)

end

end Boltzmann.HardSphere
