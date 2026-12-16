module

public import Boltzmann.Molecule.Definition75ConditionalKernelCarrier
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

/-!
# Proposition 7.5: exact time restrictions of the conditional kernel

Locked source: arXiv:2408.07818v3, Definition 7.3 and Proposition 7.5,
printed pages 64--67, especially the time domains in (7.5) and (7.13).
The conditional carrier restriction retains the complete literal atom-time
function, and gluing the fixed bottom phases leaves that function unchanged.
Therefore any measurable set of time tuples restricts the conditional and
raw all-edge fibers in exactly corresponding coordinates.

The inverse measure bridge uses the existing reconstruction theorem, whose
boundary support is proved for the actual raw kernel. No support or measure
identity is supplied as an extra premise. The strict layered chronological
specialization uses the existing domain without changing its lower bounds,
layer windows, ordering inequalities or endpoints.

These are restrictions of the actual singular kernels, not identifications
with ordinary phase-time volume. All bottom ends, including empty ends,
remain fixed parameters. Coordinate transport preserves the restricted
mass; the time restriction itself may remove mass. No
strict/closed-domain replacement, global Delta distribution, physical
indicator identity or complete Proposition 7.5 conclusion is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private theorem glueBottomIntegration_time
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (phaseTimes : Definition75IntegrationPhaseTimeConfiguration d M) :
    (definition75GlueBottomIntegration bottom phaseTimes).2 = phaseTimes.2 :=
  congrArg
    (fun pair : Definition73BottomEndPhaseConfiguration d M ×
      Definition75IntegrationPhaseTimeConfiguration d M ↦ pair.2.2)
    (definition75GlueBottomIntegration_coordinates bottom phaseTimes)

namespace RawIncidence.Definition73AtomLinearization

/-- Restricting the conditional kernel by any measurable set of complete
time tuples is the pushforward of the raw fiber with the identical time
restriction. No bottom-support premise is needed for this direction. -/
theorem definition75ConditionalIntegrationKernel_restrict_time
    (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    {times : Set (Definition73RealAtomTimes M)} (htimes : MeasurableSet times) :
    (schedule.definition75ConditionalIntegrationKernel presentations epsilon bottom).restrict
        (Prod.snd ⁻¹' times : Set (Definition75IntegrationPhaseTimeConfiguration d M)) =
      ((schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom).restrict
        (Prod.snd ⁻¹' times : Set (Definition73AllEdgeRealAssociatedVariables d M))).map
          definition75RestrictIntegrationPhaseTime := by
  rw [definition75ConditionalIntegrationKernel,
    Kernel.map_apply _ measurable_definition75RestrictIntegrationPhaseTime]
  exact Measure.restrict_map measurable_definition75RestrictIntegrationPhaseTime
    (measurable_snd htimes)

/-- Gluing the fixed bottom boundary reconstructs the raw kernel restricted
to the same literal time set. Actual boundary support comes from the proved
unrestricted reconstruction, not from a new assumed support package. -/
theorem definition75ConditionalIntegrationKernel_restrict_time_map_glue
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    {times : Set (Definition73RealAtomTimes M)} (htimes : MeasurableSet times) :
    ((schedule.definition75ConditionalIntegrationKernel presentations epsilon bottom).restrict
        (Prod.snd ⁻¹' times : Set (Definition75IntegrationPhaseTimeConfiguration d M))).map
          (definition75GlueBottomIntegration bottom) =
      (schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom).restrict
        (Prod.snd ⁻¹' times : Set (Definition73AllEdgeRealAssociatedVariables d M)) := by
  have hpreimage : definition75GlueBottomIntegration bottom ⁻¹'
      (Prod.snd ⁻¹' times : Set (Definition73AllEdgeRealAssociatedVariables d M)) =
        (Prod.snd ⁻¹' times : Set (Definition75IntegrationPhaseTimeConfiguration d M)) := by
    ext phaseTimes
    change (definition75GlueBottomIntegration bottom phaseTimes).2 ∈ times ↔
      phaseTimes.2 ∈ times
    rw [glueBottomIntegration_time]
  rw [← hpreimage,
    ← Measure.restrict_map (measurable_definition75GlueBottomIntegration bottom)
      (measurable_snd htimes),
    schedule.definition75ConditionalIntegrationKernel_map_glue
      hpath presentations epsilon bottom]

/-- The existing strict layered chronological domain transports without
changing any endpoint or order condition. This is a coordinate/measure
restriction identity, not the physical-indicator assertion of (7.13). -/
theorem definition75ConditionalIntegrationKernel_restrict_layeredChronological_map_glue
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin : ℝ) :
    ((schedule.definition75ConditionalIntegrationKernel presentations epsilon bottom).restrict
      (Prod.snd ⁻¹' definition75LayeredChronologicalTimeDomain layers tau schedule tMin :
        Set (Definition75IntegrationPhaseTimeConfiguration d M))).map
          (definition75GlueBottomIntegration bottom) =
      (schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom).restrict
        (Prod.snd ⁻¹' definition75LayeredChronologicalTimeDomain layers tau schedule tMin :
          Set (Definition73AllEdgeRealAssociatedVariables d M)) :=
  schedule.definition75ConditionalIntegrationKernel_restrict_time_map_glue
    hpath presentations epsilon bottom
    (measurableSet_definition75LayeredChronologicalTimeDomain layers tau schedule tMin)

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
