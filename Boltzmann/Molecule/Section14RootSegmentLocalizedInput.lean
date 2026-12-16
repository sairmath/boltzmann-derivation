module

public import Boltzmann.Molecule.Section14RootSegmentOriginalInput

/-!
# Localized original pieces as actual regularized cut-input tests

Section 14.3 uses tests on the native Point 4 molecule. The literal copied
edge reader assigns every target edge its original spatial center. Restrict
the recovered input to those native balls and speeds. The actual native
measure comparison proves that its integral is unchanged at every supplied
root phase. The full original observable, including its strict D, remains
inside recovery; no replacement clock domain is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14RootSegment
open Classical MeasureTheory RetainedFixedTopDisintegration
open scoped ENNReal
noncomputable section

private theorem measurable_phase_region {M : RawIncidence} {d : ℕ}
    (centers : M.Edge → Position d) (radius speed : ℝ) :
    MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M |
      ∀ edge, ‖(state.1 edge).1 - centers edge‖ ≤ radius ∧ ‖(state.1 edge).2‖ ≤ speed} := by
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro edge
  have position : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
      ‖(state.1 edge).1 - centers edge‖) := by fun_prop
  have velocity : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
      ‖(state.1 edge).2‖) := by fun_prop
  exact (measurableSet_le position measurable_const).inter (measurableSet_le velocity measurable_const)

/-- The actual native test has global target-edge spatial and velocity
support, is bounded by the original recovered test, and preserves its
entire retained integral for every original fixed-root input. -/
theorem localized_input_native_support {M : RawIncidence} {d : ℕ}
    (root : FixedTopEdge M) (originalSchedule : M.Definition73AtomLinearization)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (uniqueFixed : ∀ edge : M.Edge, M.edgeForm edge = .nonemptyEnd .fixed → edge = root.1.1)
    (original : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon)
    (centers : M.Edge → Position d) (radius speed : ℝ)
    (q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞) (measurableQ : Measurable q)
    (support : ∀ state, q state ≠ 0 → ∀ edge : M.Edge,
      ‖(state.1 edge).1 - centers edge‖ ≤ radius ∧ ‖(state.1 edge).2‖ ≤ speed) :
    ∃ qNative : Definition73AllEdgeRealAssociatedVariables d (incidence root) → ℝ≥0∞,
      Measurable qNative ∧ (∀ state, qNative state ≤ q (stateRecover root state)) ∧
      (∀ state, qNative state ≠ 0 → ∀ edge : (incidence root).Edge,
        ‖(state.1 edge).1 - centers (originalEdge root ((edgeNaming root).symm edge))‖ ≤ radius ∧
          ‖(state.1 edge).2‖ ≤ speed) ∧
      ∀ fixed : FixedTopPhase d M,
        (∫⁻ state, qNative state ∂retainedFixedTopKernel (schedule root originalSchedule)
          (incidence_linePathWellFormed root path acyclic) (presentations root original)
          epsilon (fun _ => fixed root)) =
        ∫⁻ state, q (stateRecover root state) ∂retainedFixedTopKernel (schedule root originalSchedule)
          (incidence_linePathWellFormed root path acyclic) (presentations root original)
          epsilon (fun _ => fixed root) := by
  let region : Set (Definition73AllEdgeRealAssociatedVariables d (incidence root)) := {state |
    ∀ edge : (incidence root).Edge,
      ‖(state.1 edge).1 - centers (originalEdge root ((edgeNaming root).symm edge))‖ ≤ radius ∧
        ‖(state.1 edge).2‖ ≤ speed}
  let recovered := fun state => q (stateRecover root state)
  let qNative := region.indicator recovered
  have measurableRecovered : Measurable recovered := measurableQ.comp (measurable_stateRecover root d)
  have measurableNative : Measurable qNative := measurableRecovered.indicator (measurable_phase_region _ _ _)
  have pointwise (state : Definition73AllEdgeRealAssociatedVariables d M) :
      qNative (stateCopy root state) = q state := by
    by_cases nonzero : q state = 0
    · by_cases member : stateCopy root state ∈ region
      · simp only [qNative, recovered, Set.indicator_of_mem member, stateRecover_stateCopy]
      · rw [show qNative (stateCopy root state) = 0 from Set.indicator_of_notMem member recovered, nonzero]
    · have member : stateCopy root state ∈ region := by
        intro edge
        exact support state nonzero (originalEdge root ((edgeNaming root).symm edge))
      change region.indicator recovered (stateCopy root state) = q state
      rw [Set.indicator_of_mem member]
      exact congrArg q (stateRecover_stateCopy root state)
  refine ⟨qNative, measurableNative, ?_, ?_, ?_⟩
  · intro state
    by_cases member : state ∈ region
    · exact (Set.indicator_of_mem member recovered).le
    · rw [show qNative state = 0 from Set.indicator_of_notMem member recovered]
      exact zero_le
  · intro state nonzero
    by_contra outside
    exact nonzero (Set.indicator_of_notMem (show state ∉ region from outside) recovered)
  · intro fixed
    rw [retainedFixedTopKernel_nativeComparison root originalSchedule path acyclic uniqueFixed original positive fixed,
      lintegral_map measurableNative (measurable_stateCopy root d),
      lintegral_map measurableRecovered (measurable_stateCopy root d)]
    apply lintegral_congr
    intro state
    exact (pointwise state).trans (congrArg q (stateRecover_stateCopy root state)).symm

end
end Boltzmann.Molecule.Section14RootSegment
