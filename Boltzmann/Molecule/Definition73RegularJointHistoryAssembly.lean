module

public import Boltzmann.Molecule.Definition73AtomOutputHistoryKernel
public import Boltzmann.Molecule.Definition73ScheduledRegularJointMeasure

/-!
# Actual scheduled regular assembly in output-history coordinates

Locked source: arXiv:2408.07818v3, Definition 7.3 and the finite
bottom-conditioned construction in Proposition 7.5, printed pages 64--67.
The literal history atom kernels are composed in the actual schedule's
existing order, starting from the exact chart of the actual bottom seed.
This independently defines a history boundary kernel. Its equality with the
chart image of the raw boundary kernel follows from the proved finite-list
transport, not from the definition of the history kernel.

Integrating this history boundary kernel against volume on every actual
bottom phase gives a genuine dependent finite-kernel assembly measure. The
exact chart identifies it with the existing regular joint measure, and its
inverse reconstructs the original all-edge/real-time measure. Zero fibers
and the actual total mass remain unchanged. Empty bottom ends are retained.

The atom outputs are not independently sampled: each local kernel reads
the same reconstructed incoming shared edges. No multiplication of abstract
distributions, ordinary-volume replacement for singular outputs, global
Delta identification, fixed-end disintegration, chronological restriction,
physical realization or probability normalization is asserted. All real
diameters and natural dimensions are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

namespace RawIncidence.Definition73AtomLinearization

variable {M : RawIncidence} {d : ℕ}

-- Use the same derived finite carrier for the literal bottom product volume.
attribute [local instance 2000] Fintype.ofFinite

/-- Compose the actual literal history atom kernels in schedule order,
starting at the chart of the actual bottom seed. This is a finite-kernel
construction, not a definition as a mapped raw boundary kernel. -/
def definition73ScheduledHistoryBoundaryKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    Kernel (Definition73BottomEndPhaseConfiguration d M)
      (Definition73BottomEndPhaseConfiguration d M ×
        (M.Atom → Definition73LocalPhaseTimeOutput d)) :=
  (definition73ForwardKernelComposition
    ((List.ofFn schedule.atomAt).map fun atom ↦
      definition73AtomOutputHistoryKernel hpath presentations atom epsilon)).comap
        (fun bottom ↦ definition73AtomOutputHistoryMeasurableEquiv hpath presentations
          (definition73BottomSeed bottom))
        ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).measurable.comp
          measurable_definition73BottomSeed)

/-- The actual complete raw boundary kernel maps to the independently
composed history boundary kernel, with its exact schedule and seed retained. -/
theorem definition73RawBottomBoundaryKernel_map_historyEquiv
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    (schedule.definition73RawBottomBoundaryKernel (d := d) presentations epsilon).map
        (definition73AtomOutputHistoryMeasurableEquiv hpath presentations) =
      schedule.definition73ScheduledHistoryBoundaryKernel hpath presentations epsilon := by
  apply Kernel.ext
  intro bottom
  rw [Kernel.map_apply _
      (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).measurable,
    schedule.definition73RawBottomBoundaryKernel_apply,
    definition73ScheduledHistoryBoundaryKernel, Kernel.comap_apply]
  have htransport := congrArg
    (fun kernel : Kernel (Definition73AllEdgeRealAssociatedVariables d M)
        (Definition73BottomEndPhaseConfiguration d M ×
          (M.Atom → Definition73LocalPhaseTimeOutput d)) ↦
      kernel (definition73BottomSeed bottom))
    (definition73ForwardRawAtomStateKernel_map_historyEquiv
      hpath presentations (List.ofFn schedule.atomAt) epsilon)
  simpa only [Kernel.map_apply _
      (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).measurable,
    Kernel.comap_apply] using htransport

/-- S-finiteness of the history boundary follows from the exact proved map
of the actual s-finite raw boundary kernel, without any mass normalization. -/
theorem isSFiniteKernel_definition73ScheduledHistoryBoundaryKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    IsSFiniteKernel
      (schedule.definition73ScheduledHistoryBoundaryKernel
        (d := d) hpath presentations epsilon) := by
  letI : IsSFiniteKernel
      (schedule.definition73RawBottomBoundaryKernel (d := d) presentations epsilon) :=
    schedule.isSFiniteKernel_definition73RawBottomBoundaryKernel presentations epsilon
  rw [← schedule.definition73RawBottomBoundaryKernel_map_historyEquiv
    hpath presentations epsilon]
  infer_instance

/-- Integrate the literal finite-history construction against ordinary volume
on every actual bottom phase. The history output law itself remains singular. -/
def definition73ScheduledRegularHistoryMeasure
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    Measure (Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d)) :=
  (volume : Measure (Definition73BottomEndPhaseConfiguration d M)).bind
    (schedule.definition73ScheduledHistoryBoundaryKernel hpath presentations epsilon)

/-- The existing regular joint measure has exactly the constructed history
measure as its chart image, with the same literal bottom integration. -/
theorem definition73ScheduledRegularJointMeasure_map_historyEquiv
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    (schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon).map
        (definition73AtomOutputHistoryMeasurableEquiv hpath presentations) =
      schedule.definition73ScheduledRegularHistoryMeasure hpath presentations epsilon := by
  change ((schedule.definition73RawBottomBoundaryKernel presentations epsilon) ∘ₘ
      (volume : Measure (Definition73BottomEndPhaseConfiguration d M))).map
        (definition73AtomOutputHistoryMeasurableEquiv hpath presentations) =
    (schedule.definition73ScheduledHistoryBoundaryKernel hpath presentations epsilon) ∘ₘ
      (volume : Measure (Definition73BottomEndPhaseConfiguration d M))
  rw [Measure.map_comp _ _
      (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).measurable,
    schedule.definition73RawBottomBoundaryKernel_map_historyEquiv hpath presentations epsilon]

/-- The actual bottom volume is sigma-finite and the constructed history
kernel is s-finite, hence their integrated history measure is s-finite. -/
theorem sFinite_definition73ScheduledRegularHistoryMeasure
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    SFinite (schedule.definition73ScheduledRegularHistoryMeasure
      (d := d) hpath presentations epsilon) := by
  letI : SigmaFinite (volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
    rw [MeasureTheory.volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : IsSFiniteKernel
      (schedule.definition73ScheduledHistoryBoundaryKernel
        (d := d) hpath presentations epsilon) :=
    schedule.isSFiniteKernel_definition73ScheduledHistoryBoundaryKernel
      hpath presentations epsilon
  change SFinite
    ((schedule.definition73ScheduledHistoryBoundaryKernel hpath presentations epsilon) ∘ₘ
      (volume : Measure (Definition73BottomEndPhaseConfiguration d M)))
  infer_instance

/-- The inverse chart reconstructs the complete original regular joint
measure exactly, without an almost-everywhere choice of unrecorded coordinates. -/
theorem definition73ScheduledRegularHistoryMeasure_map_inverse
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    (schedule.definition73ScheduledRegularHistoryMeasure
      (d := d) hpath presentations epsilon).map
        (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm =
      schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
  rw [← schedule.definition73ScheduledRegularJointMeasure_map_historyEquiv
    hpath presentations epsilon,
    Measure.map_map
      (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm.measurable
      (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).measurable]
  have hcompose :
      (definition73AtomOutputHistoryMeasurableEquiv (d := d) hpath presentations).symm ∘
        (definition73AtomOutputHistoryMeasurableEquiv hpath presentations) =
          (id : Definition73AllEdgeRealAssociatedVariables d M →
            Definition73AllEdgeRealAssociatedVariables d M) :=
    funext fun state ↦
      (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm_apply_apply state
  rw [hcompose, Measure.map_id]

/-- A measurable nonnegative test has the literal iterated bottom-volume
and finite-history-kernel integral. Infinite test values are allowed. -/
theorem lintegral_definition73ScheduledRegularHistoryMeasure
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    {test : (Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d)) → ℝ≥0∞}
    (htest : Measurable test) :
    ∫⁻ history, test history
        ∂schedule.definition73ScheduledRegularHistoryMeasure hpath presentations epsilon =
      ∫⁻ bottom, ∫⁻ history, test history
        ∂schedule.definition73ScheduledHistoryBoundaryKernel hpath presentations epsilon bottom
        ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
  exact Measure.lintegral_bind
    (Kernel.aemeasurable
      (schedule.definition73ScheduledHistoryBoundaryKernel hpath presentations epsilon))
    htest.aemeasurable

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
