module

public import Boltzmann.Molecule.Definition73RawPresentationIndependence
public import Boltzmann.Molecule.Definition73RegularJointScheduleIndependence

/-!
# Choice independence of the actual regular construction

Locked source: arXiv:2408.07818v3, Definition 7.3 and Remarks 7.4 and
7.7, printed pages 64--67. The auxiliary atom linearization and the
simultaneous ordering of the two serial strands may both be changed.
The actual state-update covariance and the proved raw schedule theorem
give equality on the SAME literal bottom-input and all-edge/time carriers.
Mapping to the exact conditional carrier and integrating over the same
bottom volume preserve that equality, including every zero fiber.

These are explicit bridges for implementation choices, not equalities of
the separately ordered local output measures without their swap map.
The comparison retains every bottom end, original C/O kind and real atom
time. It concerns the raw unwindowed regular measure. It does not equate
different chronological restrictions, identify the full paper Delta or
arbitrary fixed-end distribution, or assert physical realization.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory ProbabilityTheory

noncomputable section

namespace RawIncidence.Definition73AtomLinearization

variable {M : RawIncidence} {d : ℕ}

/-- The actual raw bottom kernel is independent of both auxiliary choices:
the atom linearization and every literal serial-branch presentation. -/
theorem definition73RawBottomBoundaryKernel_eq_of_choices
    (first second : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (firstPresentations secondPresentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) :
    first.definition73RawBottomBoundaryKernel (d := d) firstPresentations epsilon =
      second.definition73RawBottomBoundaryKernel secondPresentations epsilon := by
  apply Kernel.ext
  intro bottom
  rw [first.definition73RawBottomBoundaryKernel_apply,
    second.definition73RawBottomBoundaryKernel_apply,
    definition73ForwardRawAtomStateKernel_eq_of_presentations hpath
      (List.ofFn first.atomAt) firstPresentations secondPresentations epsilon,
    first.definition73RawScheduledKernel_eq_of_schedule second hpath
      secondPresentations epsilon]

/-- The precise nonbottom-phase/all-time conditional kernel has the same
choice independence, by its actual projection of the raw boundary kernel. -/
theorem definition75ConditionalIntegrationKernel_eq_of_choices
    (first second : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (firstPresentations secondPresentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) :
    first.definition75ConditionalIntegrationKernel (d := d) firstPresentations epsilon =
      second.definition75ConditionalIntegrationKernel secondPresentations epsilon := by
  unfold definition75ConditionalIntegrationKernel
  rw [first.definition73RawBottomBoundaryKernel_eq_of_choices second hpath
    firstPresentations secondPresentations epsilon]

/-- The actual all-bottom-integrated joint measure does not depend on the
two auxiliary choices. Its original mass and singular output law remain
unchanged; no ordinary-volume replacement or normalization is introduced. -/
theorem definition73ScheduledRegularJointMeasure_eq_of_choices
    (first second : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (firstPresentations secondPresentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) :
    first.definition73ScheduledRegularJointMeasure (d := d) firstPresentations epsilon =
      second.definition73ScheduledRegularJointMeasure secondPresentations epsilon := by
  unfold definition73ScheduledRegularJointMeasure
  rw [first.definition73RawBottomBoundaryKernel_eq_of_choices second hpath
    firstPresentations secondPresentations epsilon]

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
