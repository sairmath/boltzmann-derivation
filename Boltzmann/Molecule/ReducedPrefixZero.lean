module

public import Boltzmann.Molecule.Definition73ReducedOverlapPrefix
public import Boltzmann.Molecule.Definition73GrowingHistoryTruncation
public import Boltzmann.Molecule.Definition73RegularContactSupport

/-!
# Absent complete reduced extensions kill the actual reduced prefix

At each original input the genuine reduced local law is either zero or a
unit Dirac: selected steps are the literal deterministic copy/reference-zero
step, and other steps use the existing actual strict-contact zero/Dirac laws.
An induction keeps the full growing history and the exact local Dirac laws
at every visited prefix. Earlier equations survive by literal truncation of
append, not by a supplied causal, support, mass, or probability certificate.

At the complete count the existing history equivalences turn a nonzero
fiber into a complete state satisfying every selected copy/zero equation
and every unselected regular-contact equation. Thus absence of such a state
implies the actual reduced measure is zero. All original bottoms, clocks,
dimensions, epsilon and arbitrary selected sets remain unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ReducedPrefixZero

open Classical MeasureTheory ProbabilityTheory ReducedOverlapPrefix
open scoped ENNReal ProbabilityTheory

noncomputable section

private def compatiblePrefix {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (selected : Finset (Fin M.atomCount)) (epsilon : ℝ)
    (count : ℕ) (bound : count ≤ M.atomCount)
    (history : Definition73GrowingHistoryPrefix d M count) : Prop :=
  ∀ position : Fin count,
    reducedLocalKernel schedule hpath presentations selected
        ⟨position.val, Nat.lt_of_lt_of_le position.isLt bound⟩ epsilon
        (definition73GrowingHistoryTruncation (Nat.le_of_lt position.isLt) history) =
      Measure.dirac (history.2 position)

private theorem local_zero_or_dirac {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (selected : Finset (Fin M.atomCount)) (epsilon : ℝ)
    (index : Fin M.atomCount)
    (earlier : Definition73GrowingHistoryPrefix d M index.val) :
    reducedLocalKernel schedule hpath presentations selected index epsilon earlier = 0 ∨
      ∃ output : Definition73LocalPhaseTimeOutput d,
        reducedLocalKernel schedule hpath presentations selected index epsilon earlier =
          Measure.dirac output := by
  by_cases member : index ∈ selected
  · right
    refine ⟨referenceOutput schedule hpath presentations index earlier, ?_⟩
    rw [reducedLocalKernel_of_mem schedule hpath presentations selected index epsilon member,
      Kernel.deterministic_apply]
  · rw [reducedLocalKernel_of_not_mem schedule hpath presentations selected index epsilon member]
    let incoming := schedule.definition73CausalHistoryIncomingPhasePair hpath presentations
      index (definition73GrowingHistoryPhaseProjection index.val earlier)
    have actual : schedule.definition73GrowingHistoryLocalKernel hpath presentations index
        epsilon earlier = definition73PhaseTimeRegularContactKernel d
          (M.atomKind (schedule.atomAt index)) (epsilon, incoming) := rfl
    rw [actual]
    by_cases contact : ∃ time ∈ definition73IncomingTimes
        (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2),
        ‖incoming.1.1 - incoming.2.1 + time • (incoming.1.2 - incoming.2.2)‖ = epsilon
    · obtain ⟨time, strict, radius⟩ := contact
      exact Or.inr ⟨(definition73SerialOutput (M.atomKind (schedule.atomAt index))
          epsilon (time, incoming), time),
        definition73PhaseTimeRegularContactKernel_eq_dirac _ incoming strict radius⟩
    · exact Or.inl (definition73PhaseTimeRegularContactKernel_eq_zero _ epsilon incoming contact)

private theorem compatiblePrefix_append {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (selected : Finset (Fin M.atomCount)) (epsilon : ℝ)
    (count : ℕ) (bound : count + 1 ≤ M.atomCount)
    (history : Definition73GrowingHistoryPrefix d M count)
    (output : Definition73LocalPhaseTimeOutput d)
    (old : compatiblePrefix schedule hpath presentations selected epsilon count
      (Nat.le_trans (Nat.le_succ count) bound) history)
    (next : reducedLocalKernel schedule hpath presentations selected
      ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) bound⟩ epsilon history =
        Measure.dirac output) :
    compatiblePrefix schedule hpath presentations selected epsilon (count + 1) bound
      (definition73GrowingHistoryAppend count (history, output)) := by
  intro position
  refine Fin.lastCases ?_ (fun earlier => ?_) position
  · have truncate : definition73GrowingHistoryTruncation (Nat.le_succ count)
        (definition73GrowingHistoryAppend count (history, output)) = history := by
      simpa only [definition73GrowingHistoryTruncation_self, id_eq] using
        definition73GrowingHistoryTruncation_append (Nat.le_refl count) history output
    change reducedLocalKernel schedule hpath presentations selected
        ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) bound⟩ epsilon
        (definition73GrowingHistoryTruncation (Nat.le_succ count)
          (definition73GrowingHistoryAppend count (history, output))) =
      Measure.dirac (Fin.snoc (α := fun _ => Definition73LocalPhaseTimeOutput d)
        history.2 output (Fin.last count))
    rw [truncate, Fin.snoc_last]
    exact next
  · change reducedLocalKernel schedule hpath presentations selected
        ⟨earlier.val, Nat.lt_of_lt_of_le earlier.isLt
          (Nat.le_trans (Nat.le_succ count) bound)⟩ epsilon
        (definition73GrowingHistoryTruncation
          (Nat.le_trans (Nat.le_of_lt earlier.isLt) (Nat.le_succ count))
          (definition73GrowingHistoryAppend count (history, output))) =
      Measure.dirac (Fin.snoc (α := fun _ => Definition73LocalPhaseTimeOutput d)
        history.2 output earlier.castSucc)
    rw [definition73GrowingHistoryTruncation_append, Fin.snoc_castSucc]
    exact old earlier

private theorem prefix_zero_or_compatible_dirac {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (selected : Finset (Fin M.atomCount)) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (count : ℕ) (bound : count ≤ M.atomCount) :
    reducedPrefixKernel schedule hpath presentations selected epsilon count bound bottom = 0 ∨
      ∃ history : Definition73GrowingHistoryPrefix d M count,
        reducedPrefixKernel schedule hpath presentations selected epsilon count bound bottom =
          Measure.dirac history ∧ history.1 = bottom ∧
        compatiblePrefix schedule hpath presentations selected epsilon count bound history := by
  revert bound
  induction count with
  | zero =>
      intro bound
      right
      refine ⟨(bottom, fun index : Fin 0 => Fin.elim0 index), ?_, rfl, ?_⟩
      · rw [reducedPrefixKernel_zero, Kernel.deterministic_apply]
      · intro position
        exact Fin.elim0 position
  | succ count ih =>
      intro bound
      let previous : count ≤ M.atomCount := Nat.le_trans (Nat.le_succ count) bound
      let index : Fin M.atomCount := ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) bound⟩
      rcases ih previous with killed | ⟨history, law, bottomRead, compatible⟩
      · left
        rw [reducedPrefixKernel_succ, Kernel.comp_apply, killed, Measure.bind_zero_left]
      · rcases local_zero_or_dirac schedule hpath presentations selected epsilon index history with
          killed | ⟨output, localLaw⟩
        · left
          rw [reducedPrefixKernel_succ, Kernel.comp_apply, law,
            Measure.dirac_bind (Kernel.measurable _), reducedStepKernel_apply, killed,
            Measure.map_zero]
        · right
          refine ⟨definition73GrowingHistoryAppend count (history, output), ?_, bottomRead,
            compatiblePrefix_append schedule hpath presentations selected epsilon count bound
              history output compatible localLaw⟩
          have appendMeasurable : Measurable (fun output : Definition73LocalPhaseTimeOutput d =>
              definition73GrowingHistoryAppend count (history, output)) :=
            (measurable_definition73GrowingHistoryAppend count).comp
              (measurable_const.prodMk measurable_id)
          rw [reducedPrefixKernel_succ, Kernel.comp_apply, law,
            Measure.dirac_bind (Kernel.measurable _), reducedStepKernel_apply, localLaw,
            Measure.map_dirac' appendMeasurable]

private theorem local_state_conditions {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (selected : Finset (Fin M.atomCount)) (epsilon : ℝ)
    (index : Fin M.atomCount)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (law : reducedLocalKernel schedule hpath presentations selected index epsilon
      (schedule.definition73GrowingHistoryPrefixProjection (Nat.le_of_lt index.isLt)
        (definition73AtomOutputHistoryMeasurableEquiv hpath presentations state)) =
      Measure.dirac ((presentations (schedule.atomAt index)).kernelOutputCoordinates state)) :
    (index ∈ selected →
      (presentations (schedule.atomAt index)).outgoingPhasePair state.1 =
        (presentations (schedule.atomAt index)).incomingPhasePair state.1 ∧
      state.2 (schedule.atomAt index) = 0) ∧
    (index ∉ selected → state ∈
      (presentations (schedule.atomAt index)).definition73RegularContactStateSet epsilon) := by
  have causal : schedule.definition73CausalHistoryIncomingPhasePair hpath presentations index
      (definition73GrowingHistoryPhaseProjection index.val
        (schedule.definition73GrowingHistoryPrefixProjection (Nat.le_of_lt index.isLt)
          (definition73AtomOutputHistoryMeasurableEquiv hpath presentations state))) =
        (presentations (schedule.atomAt index)).incomingPhasePair state.1 := by
    have readback := schedule.incomingPhasePair_historyEquiv_symm_eq_causalPrefix
      hpath presentations index
      (definition73AtomOutputHistoryMeasurableEquiv hpath presentations state)
    simpa only [MeasurableEquiv.symm_apply_apply,
      RawIncidence.Definition73AtomLinearization.definition73CausalHistoryPrefixProjection,
      RawIncidence.Definition73AtomLinearization.definition73GrowingHistoryPrefixProjection,
      definition73GrowingHistoryPhaseProjection] using readback.symm
  constructor
  · intro member
    rw [reducedLocalKernel_of_mem schedule hpath presentations selected index epsilon member,
      Kernel.deterministic_apply] at law
    have equal := injective_dirac law
    have phases := congrArg Prod.fst equal.symm
    change (presentations (schedule.atomAt index)).outgoingPhasePair state.1 =
      schedule.definition73CausalHistoryIncomingPhasePair hpath presentations index
        (definition73GrowingHistoryPhaseProjection index.val
          (schedule.definition73GrowingHistoryPrefixProjection (Nat.le_of_lt index.isLt)
            (definition73AtomOutputHistoryMeasurableEquiv hpath presentations state))) at phases
    rw [causal] at phases
    exact ⟨phases, congrArg Prod.snd equal.symm⟩
  · intro absent
    rw [reducedLocalKernel_of_not_mem schedule hpath presentations selected index epsilon absent]
      at law
    unfold RawIncidence.Definition73AtomLinearization.definition73GrowingHistoryLocalKernel at law
    rw [Kernel.comap_apply] at law
    unfold RawIncidence.Definition73AtomLinearization.definition73CausalHistoryPrefixKernel at law
    rw [Kernel.comap_apply, causal] at law
    have support := ae_definition73PhaseTimeRegularContactKernel_support
      (M.atomKind (schedule.atomAt index)) epsilon
      ((presentations (schedule.atomAt index)).incomingPhasePair state.1)
    rw [law, ae_dirac_eq] at support
    simpa only [Filter.eventually_pure,
      RawIncidence.Definition73AtomBranchPresentation.kernelOutputCoordinates,
      RawIncidence.Definition73AtomBranchPresentation.definition73RegularContactStateSet,
      Set.mem_ofPred_eq] using support

/-- A nonzero ACTUAL complete reduced fiber produces a complete reduced
extension. The witness and its mass originate in the proved local cases,
not in a supplied support or probabilistic normalization certificate. -/
theorem exists_complete_reduced_state_of_reducedPrefixKernel_ne_zero
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (selected : Finset (Fin M.atomCount)) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (nonzero : reducedPrefixKernel schedule hpath presentations selected epsilon M.atomCount
      (Nat.le_refl _) bottom ≠ 0) :
    ∃ state : Definition73AllEdgeRealAssociatedVariables d M,
      definition73BottomEndPhaseRestriction state.1 = bottom ∧
      (∀ index ∈ selected,
        (presentations (schedule.atomAt index)).outgoingPhasePair state.1 =
          (presentations (schedule.atomAt index)).incomingPhasePair state.1 ∧
        state.2 (schedule.atomAt index) = 0) ∧
      (∀ index, index ∉ selected → state ∈
        (presentations (schedule.atomAt index)).definition73RegularContactStateSet epsilon) := by
  rcases prefix_zero_or_compatible_dirac schedule hpath presentations selected epsilon bottom
      M.atomCount (Nat.le_refl _) with killed | ⟨history, _law, bottomRead, compatible⟩
  · exact (nonzero killed).elim
  · let state := (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
      (schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm history)
    have completeRead : schedule.definition73GrowingHistoryPrefixProjection (Nat.le_refl _)
        (definition73AtomOutputHistoryMeasurableEquiv hpath presentations state) = history := by
      change schedule.definition73GrowingHistoryTerminalMeasurableEquiv
        (definition73AtomOutputHistoryMeasurableEquiv hpath presentations state) = history
      rw [MeasurableEquiv.apply_symm_apply, MeasurableEquiv.apply_symm_apply]
    have localLaw (index : Fin M.atomCount) :
        reducedLocalKernel schedule hpath presentations selected index epsilon
          (schedule.definition73GrowingHistoryPrefixProjection (Nat.le_of_lt index.isLt)
            (definition73AtomOutputHistoryMeasurableEquiv hpath presentations state)) =
          Measure.dirac ((presentations (schedule.atomAt index)).kernelOutputCoordinates state) := by
      have previousRead : definition73GrowingHistoryTruncation (Nat.le_of_lt index.isLt) history =
          schedule.definition73GrowingHistoryPrefixProjection (Nat.le_of_lt index.isLt)
            (definition73AtomOutputHistoryMeasurableEquiv hpath presentations state) := by
        rw [← completeRead, definition73GrowingHistoryTruncation_prefixProjection]
      have outputRead : history.2 index =
          (presentations (schedule.atomAt index)).kernelOutputCoordinates state :=
        (congrArg (fun data => data.2 index) completeRead).symm
      have exactLaw := compatible index
      rw [previousRead, outputRead] at exactLaw
      exact exactLaw
    refine ⟨state, (congrArg Prod.fst completeRead).trans bottomRead, ?_, ?_⟩
    · intro index member
      exact (local_state_conditions schedule hpath presentations selected epsilon index state
        (localLaw index)).1 member
    · intro index absent
      exact (local_state_conditions schedule hpath presentations selected epsilon index state
        (localLaw index)).2 absent

/-- If the actual original bottom has no complete copy/zero-plus-contact
extension, its complete reduced-prefix measure is exactly zero. -/
theorem reducedPrefixKernel_eq_zero_of_no_complete_reduced_state
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (selected : Finset (Fin M.atomCount)) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (absent : ¬ ∃ state : Definition73AllEdgeRealAssociatedVariables d M,
      definition73BottomEndPhaseRestriction state.1 = bottom ∧
      (∀ index ∈ selected,
        (presentations (schedule.atomAt index)).outgoingPhasePair state.1 =
          (presentations (schedule.atomAt index)).incomingPhasePair state.1 ∧
        state.2 (schedule.atomAt index) = 0) ∧
      (∀ index, index ∉ selected → state ∈
        (presentations (schedule.atomAt index)).definition73RegularContactStateSet epsilon)) :
    reducedPrefixKernel schedule hpath presentations selected epsilon M.atomCount
      (Nat.le_refl _) bottom = 0 := by
  by_contra nonzero
  exact absent (exists_complete_reduced_state_of_reducedPrefixKernel_ne_zero
    schedule hpath presentations selected epsilon bottom nonzero)

end

end Boltzmann.Molecule.ReducedPrefixZero
