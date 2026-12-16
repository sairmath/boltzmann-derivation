module

public import Boltzmann.Molecule.Definition73GrowingHistorySuffixFactorization
public import Boltzmann.Molecule.Definition73GrowingHistoryTruncation

/-!
# Genuine suffixes retain the entire earlier growing history

The EXISTING literal truncation retains every original bottom label and
every earlier ordered phase pair WITH its signed time. Its existing
append and identity theorems are reused directly; no new truncation
representation or absent future coordinate is introduced.

An actual one-step kernel is concentrated on genuine appends. Induction
over the existing changing-carrier suffix therefore proves, at EVERY
earlier history, that truncating its output recovers that same history
almost everywhere. This is an actual kernel graph theorem, not a supplied
compatibility premise or an identification of the earlier marginal.

The truncated image is exactly the genuine suffix mass times the Dirac
measure at the earlier history. Its mass is not replaced by one: zero
fibers and arbitrary infinite mass are retained. Every real epsilon and
natural dimension is allowed, including a zero-length suffix and the
empty history. No contact regularity, physical acceptance, unrestricted
Delta, or source/cut measure equality is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.GrowingHistorySuffixRetention

open Classical MeasureTheory ProbabilityTheory GrowingHistorySuffixFactorization
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private theorem measurableEq_history (count : ℕ) :
    MeasurableEq (Definition73GrowingHistoryPrefix d M count) := by
  letI : StandardBorelSpace (PhasePoint d) := inferInstance
  letI : StandardBorelSpace (Definition73LocalPhaseTimeOutput d) :=
    StandardBorelSpace.prod
  letI : StandardBorelSpace (Definition73BottomEndPhaseConfiguration d M) :=
    StandardBorelSpace.pi_countable
  letI : StandardBorelSpace (Fin count → Definition73LocalPhaseTimeOutput d) :=
    StandardBorelSpace.pi_countable
  infer_instance

/-- The true local output measure is mapped by append, so every earlier
prefix is preserved almost everywhere without any local mass assumption. -/
theorem ae_growingHistoryStepKernel_truncate
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount) (epsilon : ℝ)
    {start : ℕ} (hle : start ≤ index.val)
    (earlier : Definition73GrowingHistoryPrefix d M index.val) :
    ∀ᵐ later ∂schedule.definition73GrowingHistoryStepKernel
      hpath presentations index epsilon earlier,
      definition73GrowingHistoryTruncation (hle.trans (Nat.le_succ index.val)) later =
        definition73GrowingHistoryTruncation hle earlier := by
  letI := measurableEq_history (d := d) (M := M) start
  have happend : Measurable (fun output : Definition73LocalPhaseTimeOutput d =>
      definition73GrowingHistoryAppend index.val (earlier, output)) :=
    (measurable_definition73GrowingHistoryAppend index.val).comp
      (measurable_const.prodMk measurable_id)
  have hset : MeasurableSet {later : Definition73GrowingHistoryPrefix d M (index.val + 1) |
      definition73GrowingHistoryTruncation (hle.trans (Nat.le_succ index.val)) later =
        definition73GrowingHistoryTruncation hle earlier} :=
    measurableSet_eq_fun (measurable_definition73GrowingHistoryTruncation _) measurable_const
  rw [schedule.definition73GrowingHistoryStepKernel_apply]
  apply (ae_map_iff happend.aemeasurable hset).mpr
  exact Filter.Eventually.of_forall (definition73GrowingHistoryTruncation_append hle earlier)

/-- EVERY supplied earlier history is retained by its genuine suffix.
This permits replacing the retained old history by a literal restriction
of the later history, but does not identify their marginal measures. -/
theorem ae_growingHistorySuffixKernel_truncate
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (start remaining : ℕ) (hbound : start + remaining ≤ M.atomCount)
    (earlier : Definition73GrowingHistoryPrefix d M start) :
    ∀ᵐ later ∂growingHistorySuffixKernel
      schedule hpath presentations epsilon start remaining hbound earlier,
      definition73GrowingHistoryTruncation (Nat.le_add_right start remaining) later = earlier := by
  letI := measurableEq_history (d := d) (M := M) start
  revert hbound
  induction remaining with
  | zero =>
      intro hbound
      rw [growingHistorySuffixKernel_zero]
      erw [Kernel.id_apply]
      apply (ae_dirac_iff
        (measurableSet_eq_fun
          (measurable_definition73GrowingHistoryTruncation _) measurable_const)).mpr
      exact congrFun (definition73GrowingHistoryTruncation_self (d := d) (M := M) start) earlier
  | succ remaining ih =>
      intro hbound
      rw [growingHistorySuffixKernel_succ]
      apply Kernel.ae_comp_of_ae_ae
        (measurableSet_eq_fun
          (measurable_definition73GrowingHistoryTruncation _) measurable_const)
      filter_upwards [ih (by omega)] with middle hmiddle
      filter_upwards [ae_growingHistoryStepKernel_truncate
        schedule hpath presentations ⟨start + remaining, by omega⟩ epsilon
        (Nat.le_add_right start remaining) middle] with later hlater
      exact hlater.trans hmiddle

/-- The exact image of a suffix under truncation keeps its ACTUAL mass.
In particular this is not a Markov assertion, even on a zero fiber. -/
theorem growingHistorySuffixKernel_map_truncate
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (start remaining : ℕ) (hbound : start + remaining ≤ M.atomCount)
    (earlier : Definition73GrowingHistoryPrefix d M start) :
    (growingHistorySuffixKernel (d := d)
      schedule hpath presentations epsilon start remaining hbound earlier).map
        (definition73GrowingHistoryTruncation (Nat.le_add_right start remaining)) =
      (growingHistorySuffixKernel
        schedule hpath presentations epsilon start remaining hbound earlier Set.univ) •
          Measure.dirac earlier := by
  calc
    _ = (growingHistorySuffixKernel
        schedule hpath presentations epsilon start remaining hbound earlier).map
          (fun _ => earlier) :=
      Measure.map_congr (ae_growingHistorySuffixKernel_truncate
        schedule hpath presentations epsilon start remaining hbound earlier)
    _ = _ := Measure.map_const _ earlier

/-- All original bottom labels are retained in each actual suffix fiber. -/
theorem ae_growingHistorySuffixKernel_bottom
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (start remaining : ℕ) (hbound : start + remaining ≤ M.atomCount)
    (earlier : Definition73GrowingHistoryPrefix d M start) :
    ∀ᵐ later ∂growingHistorySuffixKernel
      schedule hpath presentations epsilon start remaining hbound earlier,
      later.1 = earlier.1 := by
  filter_upwards [ae_growingHistorySuffixKernel_truncate
    schedule hpath presentations epsilon start remaining hbound earlier] with later same
  exact congrArg Prod.fst same

/-- Joint retention of EVERY previous ordered output and its time follows
from the full-prefix graph, rather than a phase-only or length argument. -/
theorem ae_growingHistorySuffixKernel_outputs
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (start remaining : ℕ) (hbound : start + remaining ≤ M.atomCount)
    (earlier : Definition73GrowingHistoryPrefix d M start) :
    ∀ᵐ later ∂growingHistorySuffixKernel
      schedule hpath presentations epsilon start remaining hbound earlier,
      ∀ index : Fin start,
        later.2 (Fin.castLE (Nat.le_add_right start remaining) index) = earlier.2 index := by
  filter_upwards [ae_growingHistorySuffixKernel_truncate
    schedule hpath presentations epsilon start remaining hbound earlier] with later same
  intro index
  exact congrArg (fun history => history.2 index) same

end

end Boltzmann.Molecule.GrowingHistorySuffixRetention
