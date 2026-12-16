module

public import Boltzmann.Molecule.Section14TwistWholeRawComposition
public import Boltzmann.Molecule.Definition73ScheduledRegularJointMeasure
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

/-!
# Proposition 14.2: retain the actual initial volume and the whole time domain

Transport the original schedule, with identical atom identities and order,
through the actual kind change. Integrating the proved whole raw identity
against the existing volume on all original bottom ends gives equality of
the actual scheduled joint measures after the two top phases are forgotten.
Restricting to the complete strict layer/parent time domain preserves the
identity because every time is retained. All initial bottom phases and
all other original edges remain available to test functions.

No new conditional measure or dynamics is defined. Physical prescribed-flow
identification, pointwise fixed-root disintegration and quotient selection
remain distinct obligations before the full Proposition 14.2 conclusion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace RawIncidence.Definition73AtomLinearization

variable {M : RawIncidence} {d : ℕ}

/-- Keep the actual total atom order and its parent-order certificate. -/
def section14Twist (schedule : M.Definition73AtomLinearization) (current : M.Atom) :
    (M.section14TwistAt current).Definition73AtomLinearization where
  atomAt := schedule.atomAt
  index_lt_of_precedes := schedule.index_lt_of_precedes

/-- The actual bottom-boundary fibers have identical retained measures,
with the original bottom seed and atom order on both sides. -/
theorem section14Twist_rawBottom_retainedMeasure_eq
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (current : M.Atom) (noParent : ∀ parent : M.Atom, ¬ M.Parent parent current)
    (epsilon : ℝ) (bottom : Definition73BottomEndPhaseConfiguration d M) :
    (schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom).map
        (presentations current).section14RetainOtherEdges =
      ((schedule.section14Twist current).definition73RawBottomBoundaryKernel
        (fun atom => (presentations atom).section14Twist current) epsilon bottom).map
        (presentations current).section14RetainOtherEdges := by
  rw [schedule.definition73RawBottomBoundaryKernel_apply,
    (schedule.section14Twist current).definition73RawBottomBoundaryKernel_apply]
  exact M.section14Twist_wholeRaw_retainedMeasure_eq path presentations current noParent
    (List.ofFn schedule.atomAt) epsilon (definition73BottomSeed bottom)
      (definition73BottomSeed bottom) rfl

/-- Integrate the actual fiber identity against the same original all-bottom
volume. This is equality of the existing scheduled joint measures. -/
theorem section14Twist_joint_retainedMeasure_eq
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (current : M.Atom) (noParent : ∀ parent : M.Atom, ¬ M.Parent parent current)
    (epsilon : ℝ) :
    (schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon).map
        (presentations current).section14RetainOtherEdges =
      ((schedule.section14Twist current).definition73ScheduledRegularJointMeasure
        (fun atom => (presentations atom).section14Twist current) epsilon).map
        (presentations current).section14RetainOtherEdges := by
  apply Measure.ext
  intro states hstates
  have hretain := (presentations current).section14RetainOtherEdges_measurable (d := d)
  rw [Measure.map_apply hretain hstates, Measure.map_apply hretain hstates,
    definition73ScheduledRegularJointMeasure, definition73ScheduledRegularJointMeasure,
    Measure.bind_apply (hretain hstates) (Kernel.aemeasurable _),
    Measure.bind_apply (hretain hstates) (Kernel.aemeasurable _)]
  apply lintegral_congr
  intro bottom
  have fiber := congrArg (fun measure => measure states)
    (schedule.section14Twist_rawBottom_retainedMeasure_eq
      path presentations current noParent epsilon bottom)
  rwa [Measure.map_apply hretain hstates, Measure.map_apply hretain hstates] at fiber

end RawIncidence.Definition73AtomLinearization

namespace MoleculeData

/-- Equality survives restriction to the actual whole strict time domain;
the two erased coordinates are phases, and no clock coordinate is lost. -/
theorem section14Twist_joint_timeDomain_retainedMeasure_eq
    {d : ℕ} (data : MoleculeData)
    (schedule : data.incidence.Definition73AtomLinearization)
    (path : data.incidence.LinePathWellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (current : data.incidence.Atom)
    (noParent : ∀ parent : data.incidence.Atom, ¬ data.incidence.Parent parent current)
    (epsilon : ℝ) (tau : PositiveLayerWidth) :
    ((schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon).restrict
        {state | state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau}).map
        (presentations current).section14RetainOtherEdges =
      (((schedule.section14Twist current).definition73ScheduledRegularJointMeasure
        (fun atom => (presentations atom).section14Twist current) epsilon).restrict
          {state | state.2 ∈ definition73RealAssociatedTimeDomain
            (data.section14TwistAt current).layers tau}).map
        (presentations current).section14RetainOtherEdges := by
  let domain : Set (({edge : data.incidence.Edge //
      edge ∉ (presentations current).outgoingEdgeSupport} → PhasePoint d) ×
        (data.incidence.Atom → ℝ)) :=
    {retained | retained.2 ∈ definition73RealAssociatedTimeDomain data.layers tau}
  have measurableDomain : MeasurableSet domain :=
    (measurableSet_definition73RealAssociatedTimeDomain data.layers tau).preimage measurable_snd
  have hretain := (presentations current).section14RetainOtherEdges_measurable (d := d)
  change ((schedule.definition73ScheduledRegularJointMeasure presentations epsilon).restrict
      ((presentations current).section14RetainOtherEdges ⁻¹' domain)).map _ =
    (((schedule.section14Twist current).definition73ScheduledRegularJointMeasure
      (fun atom => (presentations atom).section14Twist current) epsilon).restrict
        ((presentations current).section14RetainOtherEdges ⁻¹' domain)).map _
  rw [← Measure.restrict_map hretain measurableDomain,
    ← Measure.restrict_map hretain measurableDomain,
    schedule.section14Twist_joint_retainedMeasure_eq path presentations current noParent epsilon]

end MoleculeData

end

end Boltzmann.Molecule
