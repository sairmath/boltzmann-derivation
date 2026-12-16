module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalMarginalTailBridge
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalPaperRootActualErrorFiniteClassFirst

/-!
# The exact-error collapsed-tail boundary from two analytic fields

The exact-error twin of the regular collapsed-tail constructor.  The boundary
has four fields: integrability of every signed marginal slice, countability of
every exact-error residual placement fiber, summability of the signed residual
series over each such fiber, and summability of the collapsed ambient/subset
family.

Two of the four are about a single residual placement fiber, and every such
fiber is finite by `definition537PhysicalErrorTailPlacementFiber_finite`, which
is proved with no premises.  Countability and residual summability therefore
follow, and the two genuine analytic inputs are the slice integrability and the
outer ambient/subset summability.

As on the regular branch, the outer summability is not touched: the placement
fibers are finite, but the ambient/subset index runs over all tail numbers, so
that field stays a real convergence assumption.

This is a removal of two hypotheses, not a change of shape.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

set_option autoImplicit false

noncomputable section

/-- Construct the exact-error collapsed-tail boundary from slice integrability
and outer ambient/subset summability.

Countability of each residual placement fiber and summability of the signed
residual series over it are proved from finiteness of the fiber. -/
theorem Definition538PhysicalErrorCollapsedTailBoundary.of_sliceIntegrable_ambientSubsetSummable
    {d s : ℕ} {parameters48 : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters48}
    {i : Fin parameters48.L}
    {penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1)}
    {definition511Class : Definition511FError
      (parameters48.definition57ParametersAt i) (i.1 + 1) s}
    {configurations : Definition538PhysicalErrorRetainedConfigurationFamily
      (d := d) i definition511Class}
    (slice_integrable : ∀
        (indexed :
          Definition538PhysicalErrorAmbientTailSubsetIndex definition511Class)
        (placement :
          Definition537PhysicalErrorTailPlacementFiber indexed.2)
        (retainedConfiguration : Definition51ComplementConfiguration d
          (definition538PhysicalRetainedComplementParticleSubset
            (definition510Equation517PhysicalRetainedClass
              (configurations indexed placement).retained.1))),
      let evaluation := configurations indexed placement
      Integrable
        (definition538SelectedSlice
          (definition538PhysicalRetainedComplementParticleSubset
            (definition510Equation517PhysicalRetainedClass
              evaluation.retained.1))
          (definition536PreviousSignedSectorDensity data i (s + indexed.1))
          retainedConfiguration))
    (ambient_subset_summable : Summable
      (definition538PhysicalErrorCollapsedAmbientSubsetTerm data i penrose
        definition511Class configurations)) :
    Definition538PhysicalErrorCollapsedTailBoundary data i penrose
      definition511Class configurations := by
  letI (indexed : Definition538PhysicalErrorAmbientTailSubsetIndex
      definition511Class) :
      Finite (Definition537PhysicalErrorTailPlacementFiber indexed.2) :=
    definition537PhysicalErrorTailPlacementFiber_finite indexed.2
  exact
    { slice_integrable := slice_integrable
      placement_countable := fun _ ↦ Finite.to_countable
      placement_summable := fun _ ↦ Summable.of_finite
      ambient_subset_summable := ambient_subset_summable }

end

end Boltzmann.HardSphere
