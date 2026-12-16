module

public import Boltzmann.Molecule.Section14BackwardPrefixFixedPoint
public import Boltzmann.Molecule.Definition73FixedTopContactSupport

/-!
# The native backward state measure at an actual full contact state

The Section 14 root-segment comparison uses these two exact alternatives
for the existing backward state kernel: a genuine contact extension gives
its Dirac measure, while no extension gives the zero measure. All original
edge phases and real times are retained, and the mass is proved by actual
backward recursion before using the existing support theorems.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14BackwardFixedPoint
open Classical MeasureTheory ProbabilityTheory
open BackwardPrefixContactSupport RegularJointBackwardAssembly
open BackwardRawTopReadback FixedTopContactSupport
noncomputable section

/-- An actual complete contact state fixes the native backward fiber at
its literal original top boundary, including the empty-line coordinates. -/
theorem backwardRegularStateKernel_at_contact_state {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (regular : ∀ atom : M.Atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    backwardRegularStateKernel schedule path presentations epsilon
      (originalTopReader path state) = Measure.dirac state := by
  let full := definition73AtomOutputHistoryMeasurableEquiv path presentations state
  let history := schedule.definition73GrowingHistoryTerminalMeasurableEquiv full
  have decoded : terminalStateMeasurableEquiv schedule path presentations history = state := by
    simp only [terminalStateMeasurableEquiv_apply, history, full,
      MeasurableEquiv.symm_apply_apply]
  have contact : history ∈ prefixContactSet schedule path presentations epsilon
      M.atomCount le_rfl := by
    apply (prefixProjection_mem_prefixContactSet_iff schedule path presentations
      epsilon M.atomCount le_rfl full).mpr
    intro index
    simpa only [full, MeasurableEquiv.symm_apply_apply] using regular (schedule.atomAt index)
  have live : schedule.definition73GrowingLivePhaseReader path presentations M.atomCount
      le_rfl history = originalTopReader path state := by
    rw [terminalLive_eq_originalTop, decoded]
    rfl
  rw [backwardRegularStateKernel_apply, ← live,
    backwardPrefixKernel_at_contact_history schedule path presentations positive _ _ history contact,
    Measure.map_dirac' (terminalStateMeasurableEquiv schedule path presentations).measurable,
    decoded]

/-- A supplied top tuple without a complete actual contact extension has
zero native backward measure. This uses contact and top readback in that
very fiber, and does not restrict a volume-almost-everywhere statement. -/
theorem backwardRegularStateKernel_eq_zero_of_no_contact {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon)
    (top : Definition73LinePhaseConfiguration d M)
    (absent : ¬ ∃ state : Definition73AllEdgeRealAssociatedVariables d M,
      originalTopReader path state = top ∧ ∀ atom : M.Atom,
        state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    backwardRegularStateKernel schedule path presentations epsilon top = 0 := by
  have impossible : ∀ᵐ state ∂backwardRegularStateKernel
      schedule path presentations epsilon top, False := by
    filter_upwards [backwardRegularStateKernel_ae_originalTop
      schedule path presentations epsilon top,
      backwardRegularStateKernel_ae_contact schedule path presentations positive top]
      with state boundary regular
    exact absent ⟨state, boundary, regular⟩
  exact ae_eq_bot.mp (Filter.eventually_false_iff_eq_bot.mp impossible)

end
end Boltzmann.Molecule.Section14BackwardFixedPoint
