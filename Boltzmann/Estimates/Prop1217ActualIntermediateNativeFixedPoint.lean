module

public import Boltzmann.Estimates.Prop1217ActualSuffixNativeFixedPoint
public import Boltzmann.Estimates.Prop1217ActualBackwardNativeFixedPoint
public import Boltzmann.Molecule.Definition73IntermediateRegularSource

/-!
# Exact intermediate original-state mass at each genuine frontier

The independently constructed backward prefix has unit mass at the
literal earlier history. Its real complete suffix likewise has unit mass
at the supplied genuine later history. Their exact count and raw-state
charts therefore reconstruct the SAME original state with unit Dirac mass.

The supplied boundary is the actual scheduled original-edge frontier of
that state. No mass, source identity, clock or history-alignment hypothesis
is introduced. This prepares a zero-or-unit description of the real rest
before the native fixed-tail phase-volume comparison.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open BackwardPrefixContactSupport BackwardPrefixJoint BackwardPrefixFutureJoint
open GrowingHistorySuffixFactorization IntermediateRegularSource RegularJointBackwardAssembly
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private def historyCast {count total : ℕ} (same : count = total) :
    Definition73GrowingHistoryPrefix d M count ≃ᵐ
      Definition73GrowingHistoryPrefix d M total := by
  subst total
  exact MeasurableEquiv.refl _

private theorem contact_cast_iff
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (count total : ℕ) (same : count = total)
    (hcount : count ≤ M.atomCount) (htotal : total ≤ M.atomCount)
    (history : Definition73GrowingHistoryPrefix d M count) :
    history ∈ prefixContactSet schedule hpath p epsilon count hcount ↔
      historyCast same history ∈ prefixContactSet schedule hpath p epsilon total htotal := by
  subst total
  rfl

/-- At the actual frontier of EVERY genuine original contact state,
the constructed intermediate native source is exactly unit Dirac at that
complete state, including all earlier/later phases and signed clocks. -/
theorem q1217_actual_intermediate_native_fixed_point
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) {epsilon : ℝ} (he : 0 < epsilon)
    (start : ℕ) (hstart : start ≤ M.atomCount)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (contact : ∀ atom, state ∈ (p atom).definition73RegularContactStateSet epsilon) :
    intermediateRegularStateKernel schedule hpath p epsilon start hstart
      (fun line => state.1
        (schedule.definition73ScheduledFrontierEdges hpath p start hstart line)) =
        Measure.dirac state := by
  let full := definition73AtomOutputHistoryMeasurableEquiv hpath p state
  let history := schedule.definition73GrowingHistoryPrefixProjection le_rfl full
  let earlier := schedule.definition73GrowingHistoryPrefixProjection hstart full
  let live := schedule.definition73GrowingLivePhaseReader hpath p start hstart earlier
  let countChart := terminalSuffixHistoryEquiv (d := d) (M := M) start hstart
  let rawChart := terminalStateMeasurableEquiv (d := d) schedule hpath p
  let later := countChart.symm history
  let remaining := M.atomCount - start
  have bound : start + remaining ≤ M.atomCount := by dsimp only [remaining]; omega
  have decoded : rawChart history = state := by
    change (definition73AtomOutputHistoryMeasurableEquiv hpath p).symm
      (schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm
        (schedule.definition73GrowingHistoryTerminalMeasurableEquiv full)) = state
    rw [MeasurableEquiv.symm_apply_apply]
    exact (definition73AtomOutputHistoryMeasurableEquiv hpath p).symm_apply_apply state
  have allPrefixes (count : ℕ) (hcount : count ≤ M.atomCount) :
      schedule.definition73GrowingHistoryPrefixProjection hcount full ∈
        prefixContactSet schedule hpath p epsilon count hcount := by
    apply (prefixProjection_mem_prefixContactSet_iff schedule hpath p epsilon count hcount full).mpr
    intro visited
    simpa only [full, MeasurableEquiv.symm_apply_apply] using
      contact (schedule.atomAt ⟨visited.val, Nat.lt_of_lt_of_le visited.isLt hcount⟩)
  have earlierContact := allPrefixes start hstart
  have historyContact := allPrefixes M.atomCount le_rfl
  have laterContact : later ∈ prefixContactSet schedule hpath p epsilon
      (start + remaining) bound := by
    apply (contact_cast_iff schedule hpath p epsilon (start + remaining) M.atomCount
      (Nat.add_sub_of_le hstart) bound le_rfl later).mpr
    change countChart later ∈ prefixContactSet schedule hpath p epsilon M.atomCount le_rfl
    rw [countChart.apply_symm_apply]
    exact historyContact
  have truncate : definition73GrowingHistoryTruncation hstart history = earlier :=
    definition73GrowingHistoryTruncation_prefixProjection schedule hstart le_rfl full
  have laterTruncate : definition73GrowingHistoryTruncation
      (Nat.le_add_right start remaining) later = earlier := by
    have identity := terminalSuffixHistoryEquiv_truncate start hstart later
    rw [countChart.apply_symm_apply, truncate] at identity
    exact identity.symm
  have frontier := intermediateLive_eq_originalFrontier schedule hpath p start hstart history
  rw [truncate, decoded] at frontier
  rw [← frontier]
  have pastMass : backwardPrefixKernel schedule hpath p epsilon start hstart live =
      Measure.dirac earlier :=
    q1217_actual_backward_prefix_fixed_point schedule hpath p he start hstart earlier earlierContact
  have futureMass : growingHistorySuffixKernel schedule hpath p epsilon start remaining bound earlier =
      Measure.dirac later := by
    rw [← laterTruncate]
    exact q1217_actual_suffix_native_fixed_point schedule hpath p epsilon
      start remaining bound later laterContact
  let suffix := growingHistorySuffixKernel (d := d) schedule hpath p epsilon start remaining bound
  letI : IsSFiniteKernel suffix :=
    isSFiniteKernel_growingHistorySuffixKernel schedule hpath p epsilon start remaining bound
  apply Measure.ext_of_lintegral _
  intro Q hQ
  have hterminal : Measurable (fun h => Q (rawChart h)) := hQ.comp rawChart.measurable
  have hcount : Measurable (fun h => Q (rawChart (countChart h))) :=
    hterminal.comp countChart.measurable
  have hjoint : Measurable (fun pair : Definition73GrowingHistoryPrefix d M start ×
      Definition73GrowingHistoryPrefix d M (start + remaining) =>
      Q (rawChart (countChart pair.2))) := hcount.comp measurable_snd
  have hinner : Measurable (fun past : Definition73GrowingHistoryPrefix d M start =>
      ∫⁻ future, Q (rawChart (countChart future)) ∂suffix past) := hcount.lintegral_kernel
  rw [intermediateRegularStateKernel, Kernel.map_apply _ rawChart.measurable,
    lintegral_map hQ rawChart.measurable, intermediateTerminalHistoryKernel,
    Kernel.map_apply _ countChart.measurable, lintegral_map hterminal countChart.measurable,
    Kernel.map_apply _ measurable_snd, lintegral_map hcount measurable_snd,
    lintegral_backwardPrefixFutureKernel schedule hpath p epsilon start remaining bound live hjoint,
    pastMass, lintegral_dirac' _ hinner, futureMass, lintegral_dirac' _ hcount,
    countChart.apply_symm_apply, decoded, lintegral_dirac' _ hQ]

end

end Boltzmann.HardSphere
