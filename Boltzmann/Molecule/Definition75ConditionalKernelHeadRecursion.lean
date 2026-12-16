module

public import Boltzmann.Molecule.Definition75HeadConditionalRecursion
public import Boltzmann.Molecule.Definition75ConditionalHeadTailCarrier

/-!
# Proposition 7.5: head recursion for the actual source conditional kernel

Locked source: arXiv:2408.07818v3, Proposition 7.5 proof part 3,
printed pages 65--67, especially the conditional integration in (7.13)--(7.14).

This module states the head/target recursion for the actual source
conditional kernel and arbitrary measurable nonnegative functions on its
entire nonbottom phase/real-time carrier. The exact inverse head/tail chart
reconstructs every source conditional variable in the integrand. The source
zero extension is only the certified bottom seed used by the already
seed-independent boundary kernel, not a new restriction on source states.

The head uses its original C/O regular-contact output kernel. Its incoming
pair reads exactly the two supplied original lower-bottom phases. The
target kernel receives those original bottom data with its two replacement
ends assigned the actual head output phases, including empty replacements.

Only the constructed assembled presentation family and the literal source
and inherited target schedules are used. No arbitrary-family equality,
chronological restriction, endpoint-null assertion, probability
normalization, global associated Delta or physical recursion is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

namespace Definition75SmallestAtomRemovalInput

variable {source : MoleculeData}
  (input : Definition75SmallestAtomRemovalInput source)

/-- The constructed original head reads the two actual original lower-end
boundary values, in its certified first/second strand order. -/
theorem headPresentation_incomingPhasePair_bottomSeed {d : ℕ}
    (bottom : Definition73BottomEndPhaseConfiguration d source.incidence) :
    input.headPresentation.incomingPhasePair (definition73BottomSeed bottom).1 =
      (bottom input.toRetaggedSmallestOAtomRemovalInput.firstSourceBottomEnd,
        bottom input.toRetaggedSmallestOAtomRemovalInput.secondSourceBottomEnd) := by
  let firstEnd : source.incidence.BottomEnd :=
    input.toRetaggedSmallestOAtomRemovalInput.firstSourceBottomEnd
  let secondEnd : source.incidence.BottomEnd :=
    input.toRetaggedSmallestOAtomRemovalInput.secondSourceBottomEnd
  have hfirst : firstEnd.1 = input.deletion.site.first.lower :=
    congrArg (fun site ↦ site.first.lower) input.deletionResult_site.symm
  have hsecond : secondEnd.1 = input.deletion.site.second.lower :=
    congrArg (fun site ↦ site.second.lower) input.deletionResult_site.symm
  apply Prod.ext
  · change (definition73BottomSeed bottom).1
      (source.incidence.portEdge input.headPresentation.bottomFirst) = bottom firstEnd
    rw [input.headPresentation_bottomFirst_edge, ← hfirst]
    exact definition73BottomSeed_bottom bottom firstEnd
  · change (definition73BottomSeed bottom).1
      (source.incidence.portEdge input.headPresentation.bottomSecond) = bottom secondEnd
    rw [input.headPresentation_bottomSecond_edge, ← hsecond]
    exact definition73BottomSeed_bottom bottom secondEnd

/-- The actual source conditional integral recurses through the actual
original head output and the target conditional fiber. Every source
conditional observable is covered by the exact inverse measurable chart;
no source coordinate or zero/infinite mass is discarded. -/
theorem lintegral_conditionalIntegrationKernel_headRecursion
    {d : ℕ} (epsilon : ℝ)
    (presentations : input.deletionTarget.incidence.Definition73AtomBranchPresentationFamily)
    (bottom : Definition73BottomEndPhaseConfiguration d source.incidence)
    (F : Definition75IntegrationPhaseTimeConfiguration d source.incidence → ℝ≥0∞)
    (hF : Measurable F) :
    ∫⁻ phaseTimes, F phaseTimes
      ∂input.schedule.definition75ConditionalIntegrationKernel
        (input.assembledPresentationFamily input.headPresentation presentations)
        epsilon bottom =
      ∫⁻ output : Definition73LocalPhaseTimeOutput d,
        ∫⁻ targetPhaseTimes,
          F ((input.conditionalHeadTailMeasurableEquiv d).symm
            ((output.2, output.1), targetPhaseTimes))
        ∂input.inheritedTargetSchedule.definition75ConditionalIntegrationKernel
          presentations epsilon (input.headTargetBottomBoundary bottom output.1)
        ∂input.headPresentation.definition73RawAtomPhaseTimeKernel epsilon
          (definition73BottomSeed bottom) := by
  rw [input.schedule.definition75ConditionalIntegrationKernel_apply_eq_of_bottomEndAgreement
    input.wellFormed.linePathWellFormed
    (input.assembledPresentationFamily input.headPresentation presentations)
    epsilon bottom (definition73BottomSeed bottom) (definition73BottomSeed_bottom bottom),
    lintegral_map hF measurable_definition75RestrictIntegrationPhaseTime]
  have hrec := input.lintegral_assembledSourceRawKernelComposition_headConditional
    epsilon presentations (definition73BottomSeed bottom)
    (fun pair ↦ F ((input.conditionalHeadTailMeasurableEquiv d).symm pair))
    (hF.comp (input.conditionalHeadTailMeasurableEquiv d).symm.measurable)
  simpa only [input.conditionalHeadTailMeasurableEquiv_symm_jointReaders,
    definition73BottomEndPhaseRestriction_bottomSeed] using hrec

end Definition75SmallestAtomRemovalInput

end

end Boltzmann.Molecule
