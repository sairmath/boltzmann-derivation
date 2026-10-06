module

public import Boltzmann.Molecule.Definition75ConditionalKernelCarrier
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# A joint measure for the actual regular scheduled construction

Locked source: arXiv:2408.07818v3, Definition 7.3 and Proposition 7.5,
printed pages 64--67. The actual raw bottom-boundary kernel already
constructs the regular final state for one atom schedule and one literal
branch-presentation family. This file integrates that kernel against
ordinary product phase volume on ALL actual bottom ends, including empty
ends, and obtains a genuine measure on all-edge phases and real atom times.

The lower-integral formula retains the kernel's actual mass. The exact
bottom/nonbottom chart also reconstructs this measure from bottom volume
and the already constructed conditional kernel. No bottom end is silently
removed, and no nonbottom phase-time volume replaces the singular kernel.

This scheduled regular joint measure is not yet identified with the
paper's product of the distributions Delta_n or the operator in (7.6).
In particular it integrates all bottom phases, regardless of end status:
it is not an E_* integral with arbitrary fixed-end parameters held fixed.
Schedule and presentation independence, the distribution normalization
bridge, physical realization, grazing/tie/endpoint exceptional sets, and
the physical-indicator recursion remain separate obligations. No time
window, epsilon prefactor, probability normalization, positive dimension,
or positive-radius assumption is inserted into this construction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

namespace RawIncidence.Definition73AtomLinearization

variable {M : RawIncidence} {d : ℕ}

-- The literal bottom-end subtype is already finite. Expose its derived
-- enumeration locally so ordinary finite-product phase volume elaborates.
attribute [local instance] Fintype.ofFinite

/-- Integrate the actual raw regular scheduled kernel against volume on
every literal bottom-end phase, retaining the full all-edge/time output. -/
def definition73ScheduledRegularJointMeasure
    (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    Measure (Definition73AllEdgeRealAssociatedVariables d M) :=
  (volume : Measure (Definition73BottomEndPhaseConfiguration d M)).bind
    (schedule.definition73RawBottomBoundaryKernel presentations epsilon)

/-- S-finiteness follows from the genuine finite-product bottom phase volume and
the actual s-finite boundary kernel, with no uniform mass premise. -/
theorem sFinite_definition73ScheduledRegularJointMeasure
    (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    SFinite (schedule.definition73ScheduledRegularJointMeasure
      (d := d) presentations epsilon) := by
  letI : SigmaFinite (volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
    rw [MeasureTheory.volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : IsSFiniteKernel
      (schedule.definition73RawBottomBoundaryKernel (d := d) presentations epsilon) :=
    schedule.isSFiniteKernel_definition73RawBottomBoundaryKernel presentations epsilon
  change SFinite ((schedule.definition73RawBottomBoundaryKernel
    (d := d) presentations epsilon) ∘ₘ
      (volume : Measure (Definition73BottomEndPhaseConfiguration d M)))
  infer_instance

/-- The defining lower-integral formula uses literal bottom volume and
the actual raw boundary fibers. Infinite nonnegative test values are allowed. -/
theorem lintegral_definition73ScheduledRegularJointMeasure
    (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    {F : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ state, F state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon =
      ∫⁻ bottom, ∫⁻ state, F state
        ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom
        ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
  exact Measure.lintegral_bind
    (Kernel.aemeasurable
      (schedule.definition73RawBottomBoundaryKernel presentations epsilon))
    hF.aemeasurable

/-- The existing conditional-coordinate kernel reconstructs the same
integral by gluing its nonbottom phases and all atom times to the supplied
bottom boundary. The actual almost-everywhere bottom support justifies this
identity; there is no ordinary-volume substitution on the conditional block. -/
theorem lintegral_definition73ScheduledRegularJointMeasure_eq_conditional
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    {F : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ state, F state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon =
      ∫⁻ bottom, ∫⁻ phaseTimes,
        F (definition75GlueBottomIntegration bottom phaseTimes)
        ∂schedule.definition75ConditionalIntegrationKernel presentations epsilon bottom
        ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
  rw [schedule.lintegral_definition73ScheduledRegularJointMeasure presentations epsilon hF]
  apply lintegral_congr
  intro bottom
  rw [← schedule.definition75ConditionalIntegrationKernel_map_glue
    hpath presentations epsilon bottom]
  exact lintegral_map hF (measurable_definition75GlueBottomIntegration bottom)

/-- Measure-level reconstruction through the exact inverse bottom/nonbottom
chart. Both factors are genuinely s-finite before using the composition
product; the reconstruction preserves the original joint mass. -/
theorem definition73ScheduledRegularJointMeasure_eq_conditionalCompProd_map
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon =
      ((volume : Measure (Definition73BottomEndPhaseConfiguration d M)) ⊗ₘ
        schedule.definition75ConditionalIntegrationKernel presentations epsilon).map
          (definition75BottomIntegrationMeasurableEquiv d M).symm := by
  letI : SigmaFinite (volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
    rw [MeasureTheory.volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : IsSFiniteKernel
      (schedule.definition75ConditionalIntegrationKernel (d := d) presentations epsilon) :=
    schedule.isSFiniteKernel_definition75ConditionalIntegrationKernel presentations epsilon
  apply Measure.ext_of_lintegral _
  intro F hF
  rw [schedule.lintegral_definition73ScheduledRegularJointMeasure_eq_conditional
    hpath presentations epsilon hF,
    lintegral_map hF (definition75BottomIntegrationMeasurableEquiv d M).symm.measurable]
  exact (Measure.lintegral_compProd
    (hF.comp (definition75BottomIntegrationMeasurableEquiv d M).symm.measurable)).symm

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
