module

public import Boltzmann.Molecule.Definition73BackwardPrefixContactSupport
public import Boltzmann.Molecule.Definition73BackwardPrefixFutureJoint

/-!
# Contact support inside the actual conditional past and future kernels

Every supplied genuine prefix is propagated by the existing changing-
carrier suffix into genuine contacts at all visited atoms. This is proved
from each actual local C/O kernel and literal append, then finite kernel
composition. The actual backward-prefix/future kernel consequently has
both old and new contact support at EVERY supplied live configuration.

These conditional statements can be used inside the native Three rest
integral without tracing an ambient almost-everywhere result onto its
boundary. All spectators, original bottom labels and signed clocks remain.
Zero/infinite masses are retained; no future marginal is normalized, and
no independent child source or general cut factorization is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open BackwardPrefixContactSupport BackwardPrefixJoint BackwardPrefixFutureJoint
open GrowingHistorySuffixFactorization
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private theorem next_contact
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (index : Fin M.atomCount) (history : Definition73GrowingHistoryPrefix d M index.val)
    (contact : history ∈ prefixContactSet schedule hpath p epsilon index.val
      (Nat.le_of_lt index.isLt)) :
    ∀ᵐ next ∂schedule.definition73GrowingHistoryStepKernel hpath p index epsilon history,
      next ∈ prefixContactSet schedule hpath p epsilon (index.val + 1)
        (Nat.succ_le_of_lt index.isLt) := by
  have happend : Measurable (fun output : Definition73LocalPhaseTimeOutput d =>
      definition73GrowingHistoryAppend index.val (history, output)) :=
    (measurable_definition73GrowingHistoryAppend index.val).comp
      (measurable_const.prodMk measurable_id)
  rw [schedule.definition73GrowingHistoryStepKernel_apply]
  apply (ae_map_iff happend.aemeasurable
    (measurableSet_prefixContactSet schedule hpath p epsilon (index.val + 1)
      (Nat.succ_le_of_lt index.isLt))).mpr
  have localContact := ae_definition73PhaseTimeRegularContactKernel_support
    (M.atomKind (schedule.atomAt index)) epsilon
    (schedule.definition73CausalHistoryIncomingPhasePair hpath p index
      (definition73GrowingHistoryPhaseProjection index.val history))
  change ∀ᵐ output ∂definition73PhaseTimeRegularContactKernel d
      (M.atomKind (schedule.atomAt index))
      (epsilon, schedule.definition73CausalHistoryIncomingPhasePair hpath p index
        (definition73GrowingHistoryPhaseProjection index.val history)),
    definition73GrowingHistoryAppend index.val (history, output) ∈
      prefixContactSet schedule hpath p epsilon (index.val + 1) (Nat.succ_le_of_lt index.isLt)
  filter_upwards [localContact] with output houtput
  exact (prefixContactSet_append_iff schedule hpath p epsilon index history output).mpr
    ⟨contact, houtput⟩

/-- The actual full suffix preserves genuine contact at every supplied
contact prefix, with its own zero or infinite mass left unchanged. -/
theorem q1217_actual_suffix_preserves_contact
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (start remaining : ℕ) (hbound : start + remaining ≤ M.atomCount)
    (history : Definition73GrowingHistoryPrefix d M start)
    (contact : history ∈ prefixContactSet schedule hpath p epsilon start (by omega)) :
    ∀ᵐ later ∂growingHistorySuffixKernel schedule hpath p epsilon start remaining hbound history,
      later ∈ prefixContactSet schedule hpath p epsilon (start + remaining) hbound := by
  induction remaining with
  | zero =>
      rw [growingHistorySuffixKernel_zero]
      erw [Kernel.id_apply]
      exact (ae_dirac_iff (measurableSet_prefixContactSet schedule hpath p epsilon start hbound)).mpr
        contact
  | succ remaining ih =>
      rw [growingHistorySuffixKernel_succ]
      apply Kernel.ae_comp_of_ae_ae
        (measurableSet_prefixContactSet schedule hpath p epsilon (start + (remaining + 1)) hbound)
      filter_upwards [ih (by omega) contact] with middle hmiddle
      exact next_contact schedule hpath p epsilon ⟨start + remaining, by omega⟩ middle hmiddle

/-- At EVERY supplied live tuple, the actual backward-prefix/future law
simultaneously satisfies all previous and all extended contact equations.
Neither the live tuple nor the earlier marginal receives an AE exception. -/
theorem q1217_actual_conditional_history_contact
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) {epsilon : ℝ} (he : 0 < epsilon)
    (start remaining : ℕ) (hbound : start + remaining ≤ M.atomCount)
    (live : Definition73LinePhaseConfiguration d M) :
    ∀ᵐ pair ∂backwardPrefixFutureKernel schedule hpath p epsilon start remaining hbound live,
      pair.1 ∈ prefixContactSet schedule hpath p epsilon start (by omega) ∧
      pair.2 ∈ prefixContactSet schedule hpath p epsilon (start + remaining) hbound := by
  letI := isSFiniteKernel_backwardPrefixKernel (d := d)
    schedule hpath p epsilon start (by omega)
  letI := isSFiniteKernel_growingHistorySuffixKernel (d := d)
    schedule hpath p epsilon start remaining hbound
  unfold backwardPrefixFutureKernel
  apply Kernel.ae_compProd_of_ae_ae
    (((measurableSet_prefixContactSet schedule hpath p epsilon start (by omega)).preimage
      measurable_fst).inter
      ((measurableSet_prefixContactSet schedule hpath p epsilon (start + remaining) hbound).preimage
        measurable_snd))
  filter_upwards [backwardPrefixKernel_ae_contact schedule hpath p he start (by omega) live]
    with earlier hearlier
  change ∀ᵐ later ∂growingHistorySuffixKernel schedule hpath p epsilon start remaining hbound earlier,
    earlier ∈ prefixContactSet schedule hpath p epsilon start (by omega) ∧
    later ∈ prefixContactSet schedule hpath p epsilon (start + remaining) hbound
  filter_upwards [q1217_actual_suffix_preserves_contact schedule hpath p epsilon
    start remaining hbound earlier hearlier] with later hlater
  exact ⟨hearlier, hlater⟩

end

end Boltzmann.HardSphere
