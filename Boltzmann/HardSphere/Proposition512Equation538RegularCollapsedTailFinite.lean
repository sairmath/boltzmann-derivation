module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalMarginalTailBridge
public import Boltzmann.HardSphere.Proposition512Equation537PhysicalRegularPairTailFinite

/-!
# The regular collapsed-tail boundary from two analytic fields

The regular coupled Penrose-marginal boundary has four fields: integrability of
every displayed complementary-coordinate marginal, countability of every
residual placement fiber, summability of the signed residual series over each
such fiber, and summability of the collapsed ambient/subset family.

Two of the four are about a single residual placement fiber, and every such
fiber is finite by `definition537PhysicalRegularTailPlacementFiber_finite`,
which is proved with no premises.  Countability and residual summability
therefore follow, and the two genuine analytic inputs are the marginal
integrability and the outer ambient/subset summability.

This is a removal of two hypotheses, not a change of shape.  The outer
summability is not touched: the placement fibers are finite but the
ambient/subset index runs over all tail numbers, so that field stays a real
convergence assumption.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

set_option autoImplicit false

noncomputable section

/-- Construct the regular collapsed-tail boundary from marginal integrability
and outer ambient/subset summability.

Countability of each residual placement fiber and summability of the signed
residual series over it are proved from finiteness of the fiber. -/
theorem Definition538PhysicalRegularCollapsedTailBoundary.of_sliceIntegrable_ambientSubsetSummable
    {d s : ℕ} {parameters48 : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters48}
    {i : Fin parameters48.L}
    {penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1)}
    {definition511Class : Definition511F
      (parameters48.definition57ParametersAt i) (i.1 + 1) s}
    {configurations : Definition538PhysicalRegularRetainedConfigurationFamily
      (d := d) i definition511Class}
    (slice_integrable : ∀
        (indexed :
          Definition538PhysicalRegularAmbientTailSubsetIndex
            definition511Class)
        (placement :
          Definition537PhysicalRegularTailPlacementFiber indexed.2)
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
      (definition538PhysicalRegularCollapsedAmbientSubsetTerm data i penrose
        definition511Class configurations)) :
    Definition538PhysicalRegularCollapsedTailBoundary data i penrose
      definition511Class configurations := by
  letI (indexed : Definition538PhysicalRegularAmbientTailSubsetIndex
      definition511Class) :
      Finite (Definition537PhysicalRegularTailPlacementFiber indexed.2) :=
    definition537PhysicalRegularTailPlacementFiber_finite indexed.2
  exact
    { slice_integrable := slice_integrable
      placement_countable := fun _ ↦ Finite.to_countable
      placement_summable := fun _ ↦ Summable.of_finite
      ambient_subset_summable := ambient_subset_summable }

end

end Boltzmann.HardSphere
