module

public import Boltzmann.Molecule.Definition73ReducedOverlapPrefix
public import Boltzmann.Molecule.Definition73RegularStateFixedPoint

/-!
# A complete actual reduced state gives a unit-Dirac reduced prefix

At selected original schedule indices the state has the literal copied
ordered pair and reference clock zero. All other indices satisfy the actual
regular-contact equations. Induction in the ORIGINAL schedule proves that
the independently defined reduced prefix has exactly unit mass at its
literal prefix. The coefficient one comes from the genuine local Dirac
formula or the selected deterministic kernel, never from support alone.

All original bottom coordinates, shared edges, signed clocks, kinds and
epsilon are retained. This is the existing-state direction of the exact
one-deletion reduced-source comparison. The absent-extension zero branch
and the target deletion-locus correspondence remain separate. No regular
contact is required at a selected reference-zero step.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ReducedPrefixDirac

open Classical MeasureTheory ProbabilityTheory ReducedOverlapPrefix
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem causal_readback {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    schedule.definition73CausalHistoryIncomingPhasePair hpath presentations index
        (definition73GrowingHistoryPhaseProjection index.val
          (schedule.definition73GrowingHistoryPrefixProjection
            (Nat.le_of_lt index.isLt)
            (definition73AtomOutputHistoryMeasurableEquiv hpath presentations state))) =
      (presentations (schedule.atomAt index)).incomingPhasePair state.1 := by
  have readback := schedule.incomingPhasePair_historyEquiv_symm_eq_causalPrefix
    hpath presentations index
    (definition73AtomOutputHistoryMeasurableEquiv hpath presentations state)
  simpa only [MeasurableEquiv.symm_apply_apply,
    RawIncidence.Definition73AtomLinearization.definition73CausalHistoryPrefixProjection,
    RawIncidence.Definition73AtomLinearization.definition73GrowingHistoryPrefixProjection,
    definition73GrowingHistoryPhaseProjection] using readback.symm

private theorem local_eq_dirac {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (selected : Finset (Fin M.atomCount)) (epsilon : ℝ)
    (index : Fin M.atomCount)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (copies : index ∈ selected →
      (presentations (schedule.atomAt index)).outgoingPhasePair state.1 =
        (presentations (schedule.atomAt index)).incomingPhasePair state.1 ∧
      state.2 (schedule.atomAt index) = 0)
    (regular : index ∉ selected → state ∈
      (presentations (schedule.atomAt index)).definition73RegularContactStateSet epsilon) :
    reducedLocalKernel schedule hpath presentations selected index epsilon
        (schedule.definition73GrowingHistoryPrefixProjection
          (Nat.le_of_lt index.isLt)
          (definition73AtomOutputHistoryMeasurableEquiv hpath presentations state)) =
      Measure.dirac ((presentations (schedule.atomAt index)).kernelOutputCoordinates state) := by
  by_cases member : index ∈ selected
  · rw [reducedLocalKernel_of_mem schedule hpath presentations selected index epsilon member,
      Kernel.deterministic_apply]
    apply congrArg Measure.dirac
    apply Prod.ext
    · change schedule.definition73CausalHistoryIncomingPhasePair hpath presentations index
          (definition73GrowingHistoryPhaseProjection index.val
            (schedule.definition73GrowingHistoryPrefixProjection
              (Nat.le_of_lt index.isLt)
              (definition73AtomOutputHistoryMeasurableEquiv hpath presentations state))) = _
      rw [causal_readback]
      exact (copies member).1.symm
    · exact (copies member).2.symm
  · rw [reducedLocalKernel_of_not_mem schedule hpath presentations selected index epsilon member]
    unfold RawIncidence.Definition73AtomLinearization.definition73GrowingHistoryLocalKernel
    rw [Kernel.comap_apply]
    unfold RawIncidence.Definition73AtomLinearization.definition73CausalHistoryPrefixKernel
    rw [Kernel.comap_apply, causal_readback]
    rcases regular member with ⟨strict, radius, output⟩
    rw [definition73PhaseTimeRegularContactKernel_eq_dirac
      (M.atomKind (schedule.atomAt index))
      ((presentations (schedule.atomAt index)).incomingPhasePair state.1) strict radius]
    apply congrArg Measure.dirac
    exact Prod.ext output.symm rfl

/-- Every bounded original reduced prefix is the literal prefix of a supplied
complete reduced state, with exact unit mass. No contact/mass is imposed at
the selected reference-zero indices. -/
theorem reducedPrefixKernel_eq_dirac_of_complete_reduced_state
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (selected : Finset (Fin M.atomCount)) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (bottomRead : definition73BottomEndPhaseRestriction state.1 = bottom)
    (copies : ∀ index ∈ selected,
      (presentations (schedule.atomAt index)).outgoingPhasePair state.1 =
        (presentations (schedule.atomAt index)).incomingPhasePair state.1 ∧
      state.2 (schedule.atomAt index) = 0)
    (regular : ∀ index, index ∉ selected → state ∈
      (presentations (schedule.atomAt index)).definition73RegularContactStateSet epsilon)
    (count : ℕ) (bound : count ≤ M.atomCount) :
    reducedPrefixKernel schedule hpath presentations selected epsilon count bound bottom =
      Measure.dirac (schedule.definition73GrowingHistoryPrefixProjection bound
        (definition73AtomOutputHistoryMeasurableEquiv hpath presentations state)) := by
  revert bound
  induction count with
  | zero =>
      intro bound
      rw [reducedPrefixKernel_zero, Kernel.deterministic_apply]
      apply congrArg Measure.dirac
      apply Prod.ext
      · exact bottomRead.symm
      · funext index
        exact Fin.elim0 index
  | succ count ih =>
      intro bound
      let previous : count ≤ M.atomCount := Nat.le_trans (Nat.le_succ count) bound
      let index : Fin M.atomCount := ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) bound⟩
      have appendMeasurable : Measurable (fun output : Definition73LocalPhaseTimeOutput d =>
          definition73GrowingHistoryAppend count
            (schedule.definition73GrowingHistoryPrefixProjection previous
              (definition73AtomOutputHistoryMeasurableEquiv hpath presentations state),
              output)) :=
        (measurable_definition73GrowingHistoryAppend count).comp
          (measurable_const.prodMk measurable_id)
      rw [reducedPrefixKernel_succ, Kernel.comp_apply, ih previous,
        Measure.dirac_bind (Kernel.measurable _), reducedStepKernel_apply,
        local_eq_dirac schedule hpath presentations selected epsilon index state
          (copies index) (regular index), Measure.map_dirac' appendMeasurable]
      apply congrArg Measure.dirac
      have append := schedule.definition73GrowingHistoryPrefixProjection_stateUpdate
        hpath presentations index state
        ((presentations (schedule.atomAt index)).kernelOutputCoordinates state)
      rw [(presentations (schedule.atomAt index)).updateAllEdgePhaseTimeState_kernelOutputCoordinates]
        at append
      exact append.symm

/-- Decoding the terminal reduced history recovers the SAME complete state as
a unit Dirac measure. This is an exact full-state law, so later-dependent
continuations are not truncated or averaged away. -/
theorem map_reducedPrefixKernel_eq_dirac_of_complete_reduced_state
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (selected : Finset (Fin M.atomCount)) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (bottomRead : definition73BottomEndPhaseRestriction state.1 = bottom)
    (copies : ∀ index ∈ selected,
      (presentations (schedule.atomAt index)).outgoingPhasePair state.1 =
        (presentations (schedule.atomAt index)).incomingPhasePair state.1 ∧
      state.2 (schedule.atomAt index) = 0)
    (regular : ∀ index, index ∉ selected → state ∈
      (presentations (schedule.atomAt index)).definition73RegularContactStateSet epsilon) :
    (reducedPrefixKernel schedule hpath presentations selected epsilon M.atomCount
        (Nat.le_refl _) bottom).map
        (fun history => (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
          (schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm history)) =
      Measure.dirac state := by
  have decodeMeasurable : Measurable (fun history :
      Definition73GrowingHistoryPrefix d M M.atomCount =>
      (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
        (schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm history)) :=
    (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm.measurable.comp
      schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm.measurable
  rw [reducedPrefixKernel_eq_dirac_of_complete_reduced_state schedule hpath presentations
    selected epsilon bottom state bottomRead copies regular,
    Measure.map_dirac' decodeMeasurable,
    schedule.definition73GrowingHistoryTerminalMeasurableEquiv_reconstruct,
    MeasurableEquiv.symm_apply_apply]

end

end Boltzmann.Molecule.ReducedPrefixDirac
