module

public import Boltzmann.Molecule.FixedEndMarkEndpoints
public import Boltzmann.Molecule.Definition73ScheduledRegularJointMeasure

/-!
# The actual regular source is unchanged by admissible fixed-end marks


Locked arXiv:2408.07818v3, Definition 7.3 and Remark 7.4, printed
pages 64--65, and Proposition 9.3(3), printed pages 78--79 and 83.
Turning selected free nonempty ends into fixed ends does not change any
literal atom, edge, port, branch, signed clock, or raw regular transition.
The schedule below keeps exactly the original atom enumeration. The bottom
chart retains every original bottom end, including empty ends, with scalar
one ordinary phase volume. Equality of the actual seeds and finite raw
kernel compositions therefore gives equality of the scheduled regular
JOINT sources on the unchanged all-edge/real-time carrier.

The joint source integrates ALL bottom phases even when ends are marked
fixed. This is not equality of the two fixed/free associated operators:
their integration carriers and epsilon normalizations are different.
Conditioning on the marked endpoints, the native two-fixed Fubini formula,
and the strong-close gain in Proposition 9.3(3) remain separate steps.
No source identity, source integrability, fullness, dimension positivity,
positive epsilon, or restriction excluding empty ends is assumed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.Molecule.FixedEndMarkRegularSource

open Classical MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

variable {M : RawIncidence} {d : ℕ}

private theorem marked_bond_iff (marks : Finset M.Edge)
    (free : ∀ edge ∈ marks, M.edgeForm edge = .nonemptyEnd .free)
    (edge : M.Edge) :
    (M.withFixedEndMarks marks).edgeForm edge = .bond ↔
      M.edgeForm edge = .bond := by
  by_cases member : edge ∈ marks
  · simp only [RawIncidence.withFixedEndMarks, ite_eq_left member, free edge member,
      reduceCtorEq]
  · simp only [RawIncidence.withFixedEndMarks, ite_eq_right member]

private theorem marked_parent_eq (marks : Finset M.Edge)
    (free : ∀ edge ∈ marks, M.edgeForm edge = .nonemptyEnd .free) :
    (M.withFixedEndMarks marks).Parent = M.Parent := by
  funext parent child
  apply propext
  change (∃ edge, (M.withFixedEndMarks marks).edgeForm edge = .bond ∧
      M.EdgeAtAtomOnSide parent .bottom edge ∧ M.EdgeAtAtomOnSide child .top edge) ↔
    ∃ edge, M.edgeForm edge = .bond ∧
      M.EdgeAtAtomOnSide parent .bottom edge ∧ M.EdgeAtAtomOnSide child .top edge
  simp only [marked_bond_iff marks free]
  rfl

/-- The original atom order, certified for the unchanged parent relation. -/
def markedSchedule (marks : Finset M.Edge)
    (free : ∀ edge ∈ marks, M.edgeForm edge = .nonemptyEnd .free)
    (schedule : M.Definition73AtomLinearization) :
    (M.withFixedEndMarks marks).Definition73AtomLinearization where
  atomAt := schedule.atomAt
  index_lt_of_precedes := by
    intro child parent precedes
    apply schedule.index_lt_of_precedes
    change Relation.TransGen (M.withFixedEndMarks marks).Parent parent child at precedes
    change Relation.TransGen M.Parent parent child
    rwa [marked_parent_eq marks free] at precedes

/-- The same four literal ports and the same two serial branches. -/
def markedPresentation (marks : Finset M.Edge) {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom) :
    (M.withFixedEndMarks marks).Definition73AtomBranchPresentation atom where
  bottomFirst := presentation.bottomFirst
  bottomSecond := presentation.bottomSecond
  topFirst := presentation.topFirst
  topSecond := presentation.topSecond
  bottomFirst_mem := presentation.bottomFirst_mem
  bottomSecond_mem := presentation.bottomSecond_mem
  topFirst_mem := presentation.topFirst_mem
  topSecond_mem := presentation.topSecond_mem
  bottomFirst_ne_second := presentation.bottomFirst_ne_second
  topFirst_ne_second := presentation.topFirst_ne_second
  first_serial := presentation.first_serial
  second_serial := presentation.second_serial
  bottom_exhaustive := presentation.bottom_exhaustive
  top_exhaustive := presentation.top_exhaustive

/-- Reindex the complete bottom-phase tuple by the existing identity-edge
endpoint equivalence. Empty ends are not discarded. -/
def bottomPhaseChart (marks : Finset M.Edge)
    (free : ∀ edge ∈ marks, M.edgeForm edge = .nonemptyEnd .free) (d : ℕ) :
    Definition73BottomEndPhaseConfiguration d M ≃ᵐ
      Definition73BottomEndPhaseConfiguration d (M.withFixedEndMarks marks) :=
  MeasurableEquiv.piCongrLeft
    (fun _ : (M.withFixedEndMarks marks).BottomEnd => PhasePoint d)
    (M.withFixedEndMarksBottomEndEquiv marks free)

/-- The bottom-coordinate change preserves ordinary volume with scalar one. -/
theorem measurePreserving_bottomPhaseChart (marks : Finset M.Edge)
    (free : ∀ edge ∈ marks, M.edgeForm edge = .nonemptyEnd .free) (d : ℕ) :
    MeasurePreserving (bottomPhaseChart marks free d)
      (volume : Measure (Definition73BottomEndPhaseConfiguration d M))
      (volume : Measure
        (Definition73BottomEndPhaseConfiguration d (M.withFixedEndMarks marks))) :=
  volume_measurePreserving_piCongrLeft
    (fun _ : (M.withFixedEndMarks marks).BottomEnd => PhasePoint d)
    (M.withFixedEndMarksBottomEndEquiv marks free)

/-- The explicit zero-extension seed is the SAME all-edge phase/clock tuple. -/
theorem bottomSeed_eq (marks : Finset M.Edge)
    (free : ∀ edge ∈ marks, M.edgeForm edge = .nonemptyEnd .free)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    definition73BottomSeed (bottomPhaseChart marks free d bottom) =
      definition73BottomSeed bottom := by
  apply Prod.ext
  · funext edge
    by_cases member : M.IsBottomEnd edge
    · have markedMember : (M.withFixedEndMarks marks).IsBottomEnd edge :=
        (M.withFixedEndMarks_isBottomEnd_iff marks free edge).mpr member
      simpa only [definition73BottomSeed, dite_eq_left member, dite_eq_left markedMember] using
        (show bottomPhaseChart marks free d bottom ⟨edge, markedMember⟩ =
          bottom ⟨edge, member⟩ from rfl)
    · have markedNotMember : ¬ (M.withFixedEndMarks marks).IsBottomEnd edge :=
        fun h => member ((M.withFixedEndMarks_isBottomEnd_iff marks free edge).mp h)
      simp only [definition73BottomSeed, dite_eq_right member, dite_eq_right markedNotMember]
  · rfl

/-- An actual atom transition reads and writes the same edges and signed
clock. Fixed/free flags do not occur in this raw kernel. -/
theorem rawAtomStateKernel_eq (marks : Finset M.Edge) {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom) (epsilon : ℝ) :
    (markedPresentation marks presentation).definition73RawAtomStateKernel
        (d := d) epsilon =
      presentation.definition73RawAtomStateKernel epsilon := by
  rfl

/-- Pointwise equality of the actual finite scheduled boundary fibers,
proved from their kernels and seeds rather than assumed as a source law. -/
theorem rawBottomBoundaryKernel_eq (marks : Finset M.Edge)
    (free : ∀ edge ∈ marks, M.edgeForm edge = .nonemptyEnd .free)
    (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (bottom : Definition73BottomEndPhaseConfiguration d M) :
    (markedSchedule marks free schedule).definition73RawBottomBoundaryKernel
        (fun atom => markedPresentation marks (presentations atom)) epsilon
        (bottomPhaseChart marks free d bottom) =
      schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom := by
  rw [RawIncidence.Definition73AtomLinearization.definition73RawBottomBoundaryKernel_apply,
    RawIncidence.Definition73AtomLinearization.definition73RawBottomBoundaryKernel_apply]
  exact congrArg
    (definition73ForwardKernelComposition
      ((List.ofFn schedule.atomAt).map fun atom =>
        (presentations atom).definition73RawAtomStateKernel epsilon))
    (bottomSeed_eq marks free bottom)

set_option maxHeartbeats 800000 in
/-- Equality of the actual regular JOINT measures under admissible marking.
Both sides integrate all bottom phases; this makes no fixed-fiber or
associated-operator normalization claim. All real epsilon and dimensions
are allowed, and the all-edge/time output carrier is literally unchanged. -/
theorem scheduledRegularJointMeasure_eq (marks : Finset M.Edge)
    (free : ∀ edge ∈ marks, M.edgeForm edge = .nonemptyEnd .free)
    (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    (markedSchedule marks free schedule).definition73ScheduledRegularJointMeasure
        (d := d) (fun atom => markedPresentation marks (presentations atom)) epsilon =
      schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
  apply Measure.ext
  intro states measurableStates
  erw [RawIncidence.Definition73AtomLinearization.definition73ScheduledRegularJointMeasure,
    Measure.bind_apply measurableStates (Kernel.aemeasurable _),
    RawIncidence.Definition73AtomLinearization.definition73ScheduledRegularJointMeasure,
    Measure.bind_apply measurableStates (Kernel.aemeasurable _)]
  have sameSource : Fintype.ofFinite M.BottomEnd =
      Subtype.fintype M.IsBottomEnd := Subsingleton.elim _ _
  have sameTarget : Fintype.ofFinite (M.withFixedEndMarks marks).BottomEnd =
      Subtype.fintype (M.withFixedEndMarks marks).IsBottomEnd := Subsingleton.elim _ _
  rw [sameSource, sameTarget]
  calc
    _ = ∫⁻ bottom,
        (markedSchedule marks free schedule).definition73RawBottomBoundaryKernel
          (fun atom => markedPresentation marks (presentations atom)) epsilon
          (bottomPhaseChart marks free d bottom) states
          ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d M)) :=
      ((measurePreserving_bottomPhaseChart marks free d).lintegral_comp
        (Kernel.measurable_coe _ measurableStates)).symm
    _ = _ := by
      apply lintegral_congr
      intro bottom
      exact congrArg (fun measure => measure states)
        (rawBottomBoundaryKernel_eq marks free schedule presentations epsilon bottom)

end Boltzmann.Molecule.FixedEndMarkRegularSource

end
