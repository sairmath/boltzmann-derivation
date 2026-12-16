module

public import Boltzmann.Estimates.Prop97ActualEmptyContextStaticGain
public import Boltzmann.Estimates.Prop1217ActualPrimitivePortCellSplitting
public import Boltzmann.Estimates.Prop1217ActualPrimitivePortCellSplittingSourceClauses
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses

/-!
# Actual mixed 33 charges on an empty physical restriction

The fixed ports of each 33A and the highest-C end pair of each 33B are
chosen from the actual component before support points. An empty
restriction therefore makes these actual components good. This supplies
the static all-33 initial-charge injection and removes literal final bad
33A indices without selecting a point, tally, profile or refiner.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Actual fixed ports, followed by a vacuous support-wide time inequality. -/
private theorem empty_support_thirtyThreeA_good {data : MoleculeData}
    (wf : data.WellFormed) {d : ℕ} (ctx : GoodnessContext d data.incidence)
    (blank : ctx.restriction = ∅) (X : data.incidence.CutComponent)
    (shape : X.IsThirtyThreeA) : ctx.IsGoodThirtyThreeA X := by
  obtain ⟨first, second, different, atoms, firstPort, secondPort,
      firstFixed, firstOwner, secondFixed, secondOwner, _firstUnique, _secondUnique⟩ :=
    q1217_actual_thirtyThreeA_fixed_pair_ports wf X shape
  refine ⟨shape, first, second, different, atoms, firstPort, secondPort,
    firstFixed, firstOwner, secondFixed, secondOwner, Or.inr (Or.inr (Or.inl ?_))⟩
  intro point member
  rw [blank] at member
  exact member.elim

/-- Every literal final bad index disappears on this same empty context. -/
theorem q97_actual_empty_support_final_bad_eq_empty {data : MoleculeData}
    (wf : data.WellFormed) {d : ℕ} (gain : InitialGainSet data)
    (ctx : GoodnessContext d data.incidence) (blank : ctx.restriction = ∅)
    (mol : data.incidence.CutMolecule) : q1217FinalBadIndices data gain ctx mol = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro index member
  obtain ⟨_univ, shape, notGood⟩ := Finset.mem_filter.mp member
  apply notGood
  exact InitialGainGoodness.Component.good_of_old gain ctx
    (Or.inr (Or.inl
      (empty_support_thirtyThreeA_good wf ctx blank _ shape)))

/-- The published same-tally empty-context injection is reused once.
Its old-good indices are corrected charges at those same list positions. -/
theorem q97_actual_empty_support_static_thirtyThree_charge_count
    (N : LabeledMolecule) (regular : N.data.incidence.IsRegular)
    (noTwo : N.data.incidence.NoTwoOvSegments) {d : ℕ}
    (gain : InitialGainSet N.data) (ctx : GoodnessContext d N.data.incidence)
    (blank : ctx.restriction = ∅) (T : N.data.incidence.proposition1217Tally) :
    T.steps.countP (fun sa => decide (N.data.incidence.PieceIsThirtyThree sa.1 sa.2)) ≤
      (q1217ActualRefinementChargedPositions gain ctx
        ⟨q1217TallyComponents T, ctx.restriction⟩).card := by
  have credit := q97_actual_empty_context_tally_thirtyThree_credit
    N.data N.wellFormed regular noTwo T ctx blank
  have sameContext :
      ({ctx with restriction := ctx.restriction} : GoodnessContext d N.data.incidence) = ctx := by
    cases ctx
    rfl
  have subset : ctx.goodIndices (q1217TallyComponents T) ⊆
      q1217ActualRefinementChargedPositions gain ctx
        ⟨q1217TallyComponents T, ctx.restriction⟩ := by
    intro index member
    obtain ⟨bound, X, atX, oldGood⟩ := Finset.mem_filter.mp member
    apply Finset.mem_filter.mpr
    refine ⟨bound, X, atX, Or.inl ?_⟩
    rw [sameContext]
    exact InitialGainGoodness.Component.good_of_old gain ctx oldGood
  exact credit.trans ((ctx.goodCount_eq_card_goodIndices (q1217TallyComponents T)).trans_le
    (Finset.card_le_card subset))

end
end Boltzmann.HardSphere
