module

public import Boltzmann.Estimates.Prop1217ActualConditionalHistoryContact
public import Boltzmann.Molecule.Definition73GrowingHistorySuffixRetention

/-!
# Exact actual future mass at a genuine complete suffix history

The real local C/O kernel has unit Dirac mass at its genuine serial output
and signed clock. Literal append and finite suffix composition therefore
recover any genuine later history from its exact earlier truncation with
unit mass. Every previous bottom, phase and time coordinate is retained.

This supplies the forward half of exact intermediate-source mass, before
comparing the correlated complement to a native fixed continuation. It
does not normalize failed-contact fibers or infer measure laws from support.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open BackwardPrefixContactSupport GrowingHistorySuffixFactorization
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private theorem append_fixed_point
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (index : Fin M.atomCount) (history : Definition73GrowingHistoryPrefix d M index.val)
    (output : Definition73LocalPhaseTimeOutput d)
    (contact : definition73GrowingHistoryAppend index.val (history, output) ∈
      prefixContactSet schedule hpath p epsilon (index.val + 1) (Nat.succ_le_of_lt index.isLt)) :
    schedule.definition73GrowingHistoryStepKernel hpath p index epsilon history =
      Measure.dirac (definition73GrowingHistoryAppend index.val (history, output)) := by
  have localContact :=
    ((prefixContactSet_append_iff schedule hpath p epsilon index history output).mp contact).2
  have happend : Measurable (fun out : Definition73LocalPhaseTimeOutput d =>
      definition73GrowingHistoryAppend index.val (history, out)) :=
    (measurable_definition73GrowingHistoryAppend index.val).comp
      (measurable_const.prodMk measurable_id)
  rw [schedule.definition73GrowingHistoryStepKernel_apply]
  change (definition73PhaseTimeRegularContactKernel d (M.atomKind (schedule.atomAt index))
    (epsilon, schedule.definition73CausalHistoryIncomingPhasePair hpath p index
      (definition73GrowingHistoryPhaseProjection index.val history))).map
        (fun out => definition73GrowingHistoryAppend index.val (history, out)) = _
  rw [definition73PhaseTimeRegularContactKernel_eq_dirac _ _ localContact.1 localContact.2.1,
    Measure.map_dirac' happend, ← localContact.2.2]

/-- At every supplied genuine later history, the actual suffix kernel at
its literal earlier truncation is exactly unit Dirac at that SAME history.
The result includes C/O, all signed clocks and the empty suffix. -/
theorem q1217_actual_suffix_native_fixed_point
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (start remaining : ℕ) :
    ∀ (bound : start + remaining ≤ M.atomCount)
      (history : Definition73GrowingHistoryPrefix d M (start + remaining)),
      history ∈ prefixContactSet schedule hpath p epsilon (start + remaining) bound →
        growingHistorySuffixKernel schedule hpath p epsilon start remaining bound
          (definition73GrowingHistoryTruncation (Nat.le_add_right start remaining) history) =
            Measure.dirac history := by
  induction remaining with
  | zero =>
      intro bound history _contact
      rw [growingHistorySuffixKernel_zero, definition73GrowingHistoryTruncation_self, id_eq]
      erw [Kernel.id_apply]
  | succ remaining ih =>
      intro bound history contact
      let index : Fin M.atomCount := ⟨start + remaining, by omega⟩
      let past : Definition73GrowingHistoryPrefix d M (start + remaining) :=
        (history.1, Fin.init history.2)
      let output := history.2 (Fin.last (start + remaining))
      have append : definition73GrowingHistoryAppend (start + remaining) (past, output) = history := by
        exact Prod.ext rfl (Fin.snoc_init_self history.2)
      rw [← append] at contact ⊢
      have pastContact :=
        ((prefixContactSet_append_iff schedule hpath p epsilon index past output).mp contact).1
      rw [definition73GrowingHistoryTruncation_append (Nat.le_add_right start remaining),
        growingHistorySuffixKernel_succ]
      erw [Kernel.comp_apply]
      rw [ih (by omega) past pastContact, Measure.dirac_bind (Kernel.measurable _)]
      exact append_fixed_point schedule hpath p epsilon index past output contact

end

end Boltzmann.HardSphere
