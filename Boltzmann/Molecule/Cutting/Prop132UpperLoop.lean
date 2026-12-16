module

public import Boltzmann.Molecule.Cutting.Prop132UpperRound

/-!
# Exhausting the original 2CONNUP upper layer

Repeated original upper phases and whole-state degree-two cleanup form
one literal loop trace and one original elementary Run. Each round
strictly reduces the whole state and spends its Four outputs against the
actual decrease in upper full components. Their telescoping bound is
proved on this same complete execution.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Repetition of Definition13.1(2)--(4) until the upper layer is empty. -/
inductive proposition132UpperLoopTrace (M : RawIncidence) (source : M.proposition1217UD) :
    M.proposition1217UD → List (Finset M.Atom × Finset M.Atom) → M.proposition1217UD → Prop
  | nil (U : M.proposition1217UD) (empty : U.upper = ∅) :
      proposition132UpperLoopTrace M source U [] U
  | cons {U W V : M.proposition1217UD}
      {roundSteps rest : List (Finset M.Atom × Finset M.Atom)}
      (roundTrace : M.proposition132UpperRoundTrace source U roundSteps W)
      (tail : proposition132UpperLoopTrace M source W rest V) :
      proposition132UpperLoopTrace M source U (roundSteps ++ rest) V

/-- Construct the complete original upper loop and its full-component
Four budget, retaining the fixed source connection set in every round. -/
theorem p132_upper_loop_exists
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} (source current : M.proposition1217UD)
    (canonical : M.proposition1217IsCanonicalUD hbond current)
    (lower : current.lower = source.lower ∩ current.state) :
    ∃ (R : M.proposition1217Run) (V : M.proposition1217UD),
      R.start = current.state ∧ R.remaining = V.state ∧
      M.proposition132UpperLoopTrace source current R.steps V ∧
      V.state ⊆ current.state ∧ V.upper = current.upper ∩ V.state ∧ V.lower = current.lower ∩ V.state ∧
      V.upper = ∅ ∧ M.proposition1217IsCanonicalUD hbond V ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      R.fourCount + M.proposition1217FullComponentNumber V ≤ M.proposition1217FullComponentNumber current := by
  classical
  induction bound : current.state.card using Nat.strong_induction_on generalizing current with
  | h bound ih =>
      by_cases empty : current.upper = ∅
      · refine ⟨M.p1218_emptyRun current.state, current, rfl, rfl, .nil current empty,
          Finset.Subset.refl _, ?_, ?_, empty, canonical, ?_, ?_⟩
        · exact (Finset.inter_eq_left.mpr (proposition1217_upper_subset_state current)).symm
        · exact (Finset.inter_eq_left.mpr (proposition1217_lower_subset_state current)).symm
        · simp [p1218_emptyRun]
        · change 0 + M.proposition1217FullComponentNumber current ≤ M.proposition1217FullComponentNumber current
          omega
      · obtain ⟨P, W, pStart, pEnd, roundTrace, wSubset, smaller, wUpper, wLower,
            wCanonical, pShapes, pBudget⟩ :=
          p132_upper_round_exists path acyclic regular noTwo top bottom source current canonical lower
            (Finset.nonempty_iff_ne_empty.mpr empty)
        have sourceLower : W.lower = source.lower ∩ W.state := by
          rw [wLower, lower, Finset.inter_assoc, Finset.inter_eq_right.mpr wSubset]
        obtain ⟨Q, V, qStart, qEnd, tail, vSubset, vUpper, vLower, exhausted,
            vCanonical, qShapes, qBudget⟩ :=
          ih W.state.card (by omega) W wCanonical sourceLower rfl
        have middle : Q.start = P.remaining := qStart.trans pEnd.symm
        let R := P.appendRun Q middle
        refine ⟨R, V, pStart, (P.appendRun_remaining Q middle).trans qEnd,
          .cons roundTrace tail, vSubset.trans wSubset, ?_, ?_, exhausted, vCanonical, ?_, ?_⟩
        · rw [vUpper, wUpper, Finset.inter_assoc, Finset.inter_eq_right.mpr vSubset]
        · rw [vLower, wLower, Finset.inter_assoc, Finset.inter_eq_right.mpr vSubset]
        · intro sa member
          change sa ∈ P.steps ++ Q.steps at member
          exact (List.mem_append.mp member).elim (pShapes sa) (qShapes sa)
        · change (P.appendRun Q middle).fourCount + _ ≤ _
          rw [proposition1217Run.appendRun_fourCount]
          omega

/-- The same produced upper execution has neither forbidden class, and
its whole Four cost is at most its own original upper full-component count. -/
theorem p132_upper_loop_noExceptional
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} (source current : M.proposition1217UD)
    (canonical : M.proposition1217IsCanonicalUD hbond current)
    (lower : current.lower = source.lower ∩ current.state) :
    ∃ (R : M.proposition1217Run) (V : M.proposition1217UD),
      R.start = current.state ∧ R.remaining = V.state ∧ M.proposition132UpperLoopTrace source current R.steps V ∧
      V.state ⊆ current.state ∧ V.upper = current.upper ∩ V.state ∧ V.lower = current.lower ∩ V.state ∧
      V.upper = ∅ ∧ M.proposition1217IsCanonicalUD hbond V ∧
      (∀ sa ∈ R.steps, ¬ M.PieceIsThirtyThreeB sa.1 sa.2 ∧ ¬ M.PieceIsFortyFour sa.1 sa.2) ∧
      R.fourCount ≤ M.proposition1217FullComponentNumber current := by
  obtain ⟨R, V, start, remaining, trace, subset, upper, lower, empty, finalCanonical, shapes, budget⟩ :=
    p132_upper_loop_exists path acyclic regular noTwo top bottom source current canonical lower
  exact ⟨R, V, start, remaining, trace, subset, upper, lower, empty, finalCanonical,
    fun sa member => p132_shape_noExceptional (shapes sa member), (Nat.le_add_right _ _).trans budget⟩

end Boltzmann.Molecule.RawIncidence
