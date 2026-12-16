module

public import Boltzmann.Molecule.Section14BackwardStateFixedPoint
public import Boltzmann.Molecule.Section14RootSegmentContactRecovery
public import Boltzmann.Molecule.Section14RootSegmentNativeSource

/-!
# Native backward and every-fixed-root measure identity for Point 4

Compare the two independently defined backward kernels at the actual
projected top input. A genuine contact extension fixes both as the same
copied Dirac history by their own recursion. Without an original extension,
reverse contact recovery rules out a target extension, so both are zero.
The already proved complementary native-volume chart then gives the actual
retained-kernel identity for EVERY supplied original fixed-root phase.
The original strict domain remains part of the full test; no new measure,
normalization, source identity premise or volume-exceptional root is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14RootSegment
open Classical MeasureTheory ProbabilityTheory
open RegularJointBackwardAssembly BackwardRawTopReadback
open Section14BackwardFixedPoint RetainedFixedTopDisintegration
open scoped ENNReal
noncomputable section
variable {M : RawIncidence} (root : FixedTopEdge M)

/-- The actual target backward measure is exactly the copy of the actual
original measure at the precise projected native top tuple. -/
theorem backwardRegularStateKernel_nativeComparison {d : ℕ}
    (originalSchedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (acyclic : M.ParentAcyclic) (original : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon) (top : Definition73LinePhaseConfiguration d M) :
    backwardRegularStateKernel (schedule root originalSchedule)
        (incidence_linePathWellFormed root path acyclic) (presentations root original)
        epsilon (topInput root top) =
      (backwardRegularStateKernel originalSchedule path original epsilon top).map (stateCopy root) := by
  by_cases existsState : ∃ state : Definition73AllEdgeRealAssociatedVariables d M,
      originalTopReader path state = top ∧ ∀ atom : M.Atom,
        state ∈ (original atom).definition73RegularContactStateSet epsilon
  · obtain ⟨state, boundary, regular⟩ := existsState
    have originalLaw : backwardRegularStateKernel originalSchedule path original epsilon top =
        Measure.dirac state := by
      rw [← boundary]
      exact backwardRegularStateKernel_at_contact_state originalSchedule path original positive state regular
    have targetBoundary : originalTopReader (incidence_linePathWellFormed root path acyclic)
        (stateCopy root state) = topInput root top :=
      (stateCopy_originalTop root path acyclic original epsilon state regular).trans
        (congrArg (topInput root) boundary)
    have targetLaw := backwardRegularStateKernel_at_contact_state (schedule root originalSchedule)
      (incidence_linePathWellFormed root path acyclic) (presentations root original) positive
      (stateCopy root state) (stateCopy_regularContact root original epsilon state regular)
    rw [targetBoundary] at targetLaw
    rw [targetLaw, originalLaw, Measure.map_dirac' (measurable_stateCopy root d)]
  · have targetAbsent : ¬ ∃ state : Definition73AllEdgeRealAssociatedVariables d (incidence root),
        originalTopReader (incidence_linePathWellFormed root path acyclic) state = topInput root top ∧
          ∀ atom : (incidence root).Atom, state ∈
            (presentations root original atom).definition73RegularContactStateSet epsilon := by
      rintro ⟨state, boundary, regular⟩
      have recovered := recover_contact_top root path acyclic original epsilon top state boundary regular
      exact existsState ⟨stateRecover root state, recovered.2.1, recovered.2.2⟩
    rw [backwardRegularStateKernel_eq_zero_of_no_contact (schedule root originalSchedule)
        (incidence_linePathWellFormed root path acyclic) (presentations root original)
        positive (topInput root top) targetAbsent,
      backwardRegularStateKernel_eq_zero_of_no_contact originalSchedule path original
        positive top existsState, Measure.map_zero]

/-- Point 4's actual native retained measure identity for every fixed root.
All new fixed tops are the supplied old root phase; all original times,
empty-line data, and full-test dependence are preserved by the exact copy. -/
theorem retainedFixedTopKernel_nativeComparison {d : ℕ}
    (originalSchedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (acyclic : M.ParentAcyclic)
    (uniqueFixed : ∀ edge : M.Edge, M.edgeForm edge = .nonemptyEnd .fixed → edge = root.1.1)
    (original : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon) (fixed : FixedTopPhase d M) :
    retainedFixedTopKernel (schedule root originalSchedule)
        (incidence_linePathWellFormed root path acyclic) (presentations root original)
        epsilon (fun _ => fixed root) =
      (retainedFixedTopKernel originalSchedule path original epsilon fixed).map (stateCopy root) := by
  apply Measure.ext_of_lintegral
  intro Q measurableQ
  rw [lintegral_native_target_original_top root originalSchedule path acyclic uniqueFixed
      original epsilon fixed Q measurableQ,
    lintegral_map measurableQ (measurable_stateCopy root d),
    lintegral_retainedFixedTopKernel originalSchedule path original epsilon fixed
      (F := fun state => Q (stateCopy root state)) (measurableQ.comp (measurable_stateCopy root d))]
  apply lintegral_congr
  intro other
  rw [backwardRegularStateKernel_nativeComparison root originalSchedule path acyclic original
    positive, lintegral_map measurableQ (measurable_stateCopy root d)]

end
end Boltzmann.Molecule.Section14RootSegment
