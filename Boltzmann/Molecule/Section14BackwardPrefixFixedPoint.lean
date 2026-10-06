module

public import Boltzmann.Molecule.Section14BackwardLocalFixedPoint
public import Boltzmann.Molecule.Definition73BackwardPrefixContactSupport

/-!
# Exact mass of the existing backward history on its contact locus

Section 14's root-segment comparison needs equality of the native measures,
including their mass. Induction on the existing finite backward recursion
uses the original strict contacts and exact local reversal. Every consistent
prefix is recovered as its Dirac measure at its actual live boundary.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14BackwardFixedPoint
open Classical MeasureTheory ProbabilityTheory
open BackwardPrefixBase BackwardPrefixSuccessor BackwardPrefixJoint
open BackwardPrefixContactSupport LiveLineJointReversal
open scoped ENNReal
noncomputable section

/-- The original backward recursion has mass one and recovers the entire
original history when evaluated at the live boundary of an actual contact
history. This is proved from its local laws, not inferred from support. -/
theorem backwardPrefixKernel_at_contact_history {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon)
    (count : ℕ) (bound : count ≤ M.atomCount)
    (history : Definition73GrowingHistoryPrefix d M count)
    (contact : history ∈ prefixContactSet schedule path presentations epsilon count bound) :
    backwardPrefixKernel schedule path presentations epsilon count bound
      (schedule.definition73GrowingLivePhaseReader path presentations count bound history) =
        Measure.dirac history := by
  induction count with
  | zero =>
      rw [backwardPrefixKernel_zero, backwardPrefixZero, Kernel.deterministic_apply,
        backwardZeroHistory_actualZeroLive]
  | succ count ih =>
      let index : Fin M.atomCount := ⟨count, Nat.lt_of_succ_le bound⟩
      let past : Definition73GrowingHistoryPrefix d M count := (history.1, Fin.init history.2)
      let output := history.2 (Fin.last count)
      have rebuild : definition73GrowingHistoryAppend count (past, output) = history := by
        simp only [definition73GrowingHistoryAppend, past, output, Fin.snoc_init_self, Prod.mk.eta]
      rw [← rebuild] at contact ⊢
      have parts := (prefixContactSet_append_iff schedule path presentations epsilon
        index past output).mp contact
      have inputEq := schedule.definition73CausalHistoryIncomingPhasePair_eq_growingLive
        path presentations index past
      change schedule.definition73CausalHistoryIncomingPhasePair path presentations index
        (definition73GrowingHistoryPhaseProjection count past) =
          actualTopOutputPair schedule presentations index
            (schedule.definition73GrowingLivePhaseReader path presentations count
              (Nat.le_of_lt index.isLt) past) at inputEq
      rw [inputEq] at parts
      let previous := schedule.definition73GrowingLivePhaseReader path presentations count
        (Nat.le_of_lt index.isLt) past
      let owners := actualBottomOwnerPair schedule presentations index
      let current := Function.update (Function.update previous owners.1 output.1.1)
        owners.2 output.1.2
      have liveAppend : schedule.definition73GrowingLivePhaseReader path presentations
          (count + 1) bound (definition73GrowingHistoryAppend count (past, output)) = current :=
        schedule.definition73GrowingLivePhaseReader_append path presentations index past output
      have localLaw : actualReverseLiveKernel schedule path presentations index epsilon current =
          Measure.dirac (output.2, previous) := by
        dsimp only [current]
        rw [parts.2.2.2]
        exact actualReverseLiveKernel_at_forward_contact schedule path presentations index
          positive previous output.2 parts.2.1 parts.2.2.1
      have topPair : actualTopOutputPair schedule presentations index current = output.1 :=
        update_pair _ _ (actualBottomOwnerPair_distinct schedule path presentations index) _ _
      have oldLaw := ih (Nat.le_of_lt index.isLt) past parts.1
      letI := isSFiniteKernel_backwardPrefixKernel (d := d)
        schedule path presentations epsilon count (Nat.le_of_lt index.isLt)
      rw [backwardPrefixKernel_succ, liveAppend]
      apply Measure.ext_of_lintegral
      intro Q hQ
      rw [lintegral_backwardPrefixSuccessor schedule path presentations index epsilon _ current
        (Q := fun pair => Q pair.2) (hQ.comp measurable_snd), localLaw, lintegral_dirac,
        oldLaw]
      change (∫⁻ earlier, Q (definition73GrowingHistoryAppend count
        (earlier, (actualTopOutputPair schedule presentations index current, output.2)))
          ∂Measure.dirac past) = _
      rw [topPair, Prod.mk.eta]
      have hm : Measurable (fun earlier : Definition73GrowingHistoryPrefix d M count =>
          Q (definition73GrowingHistoryAppend count (earlier, output))) :=
        hQ.comp ((measurable_definition73GrowingHistoryAppend count).comp
          (measurable_id.prodMk measurable_const))
      rw [lintegral_dirac' past hm, lintegral_dirac' _ hQ]

end
end Boltzmann.Molecule.Section14BackwardFixedPoint
