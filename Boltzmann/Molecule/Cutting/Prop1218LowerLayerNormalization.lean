module

public import Boltzmann.Molecule.Cutting.Prop1218LowerLayerRepairStep

/-!
# Finite lower repair with whole-state degrees and surviving upper atoms

Induction is on the actual lower carrier. Every macro records the original
fewest-bonds pair selection or priority-respecting triple split. The whole
state is restricted after each Run, retaining its original UD partition.
The resulting finite Run reaches actual lower properness, preserves all
upper atoms, and charges its lower atom cost to its own 33 pieces.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The chronological MAINUD (4)--(5) trace, with whole state and lower
carrier separate at every step. Termination means actual lower properness. -/
inductive proposition1218LowerLayerRepairTrace (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) :
    Finset M.Atom → Finset M.Atom → List (Finset M.Atom × Finset M.Atom) →
      Finset M.Atom → Finset M.Atom → Prop
  | nil {S L : Finset M.Atom} (proper : M.proposition1218StageThreeOvProper hbond S L) :
      proposition1218LowerLayerRepairTrace M hbond S L [] S L
  | cons {S L mid midL T K : Finset M.Atom}
      {head rest : List (Finset M.Atom × Finset M.Atom)}
      (step : M.proposition1218LowerLayerRepairStep S L head mid midL)
      (tail : proposition1218LowerLayerRepairTrace M hbond mid midL rest T K) :
      proposition1218LowerLayerRepairTrace M hbond S L (head ++ rest) T K

/-- Source lower single-loss geometry constructs a finite original Run
with the literal selection trace, actual terminal properness, no Four,
no degree-two lower atoms at any recorded state, and its own atom budget.
All original upper atoms survive; no terminal certificate is an input. -/
theorem p1218_lowerLayer_normalization_exists
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {R : Finset M.Atom} {U : M.proposition1217UD}
    (state : M.proposition1218LowerLayerNearProper hbond R U.state U.lower)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b) :
    ∃ Q : M.proposition1217Run, Q.start = U.state ∧
      M.proposition1218LowerLayerRepairTrace hbond U.state U.lower Q.steps
        Q.remaining (U.lower ∩ Q.remaining) ∧
      M.proposition1218StageThreeOvProper hbond Q.remaining (U.lower ∩ Q.remaining) ∧
      M.proposition1218LowerLayerNearProper hbond R Q.remaining (U.lower ∩ Q.remaining) ∧
      (∀ sa ∈ Q.steps, M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsThirtyThree sa.1 sa.2) ∧
      Q.fourCount = 0 ∧
      (∀ sa ∈ Q.steps, sa.2 ⊆ U.lower) ∧
      (∀ sa ∈ Q.steps, ∀ q ∈ U.lower ∩ sa.1, M.degreeIn sa.1 q = 3 ∨ M.degreeIn sa.1 q = 4) ∧
      (∀ q ∈ U.lower ∩ Q.remaining, M.degreeIn Q.remaining q = 3 ∨ M.degreeIn Q.remaining q = 4) ∧
      U.lower.card ≤ (U.lower ∩ Q.remaining).card +
        3 * Q.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) ∧
      Q.remaining \ U.lower = U.upper := by
  classical
  induction bound : U.lower.card using Nat.strong_induction_on generalizing U with
  | h bound ih =>
      by_cases proper : M.proposition1218StageThreeOvProper hbond U.state U.lower
      · let Q := M.p1218_emptyRun U.state
        have lower : U.lower ∩ Q.remaining = U.lower :=
          Finset.inter_eq_left.mpr state.carrier
        refine ⟨Q, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [lower]
          exact .nil proper
        · rw [lower]
          exact proper
        · rw [lower]
          exact state
        · simp [Q, p1218_emptyRun]
        · rfl
        · simp [Q, p1218_emptyRun]
        · simp [Q, p1218_emptyRun]
        · rw [lower]
          exact p1218_lowerLayer_nearProper_degrees state
        · rw [lower, ← bound]
          change U.lower.card ≤ U.lower.card
          exact le_rfl
        · exact p1218_state_sdiff_lower U
      · obtain ⟨P, pStart, pTrace, next, smaller, pCost, pShapes, pFour, pCount, pCuts, pDegrees⟩ :=
          p1218_lowerLayer_repair_step_exists path acyclic regular noTwo state noReverse proper
        have pSubset : P.remaining ⊆ U.state := pStart ▸ p1218_remaining_subset P.start P.steps
        let V := U.restrict P.remaining pSubset
        have vState : M.proposition1218LowerLayerNearProper hbond R V.state V.lower := next
        have vNoReverse : ∀ a ∈ V.lower, ∀ b ∈ V.upper, ¬ M.Parent a b := by
          intro a ha b hb
          exact noReverse a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1
        obtain ⟨Q, qStart, qTrace, qProper, qState, qShapes, qFour, qCuts, qDegrees, qTerminal, qCost, _⟩ :=
          ih V.lower.card (by change (U.lower ∩ P.remaining).card < _; omega) vState vNoReverse rfl
        have qStartP : Q.start = P.remaining := qStart
        have qSubset : Q.remaining ⊆ P.remaining := qStartP ▸ p1218_remaining_subset Q.start Q.steps
        have lower : V.lower ∩ Q.remaining = U.lower ∩ Q.remaining := by
          change (U.lower ∩ P.remaining) ∩ Q.remaining = U.lower ∩ Q.remaining
          ext q
          simp only [Finset.mem_inter]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, qSubset h.2⟩, h.2⟩⟩
        let E := P.appendRun Q qStart
        have remaining : E.remaining = Q.remaining := P.appendRun_remaining Q qStart
        have cuts : ∀ sa ∈ E.steps, sa.2 ⊆ U.lower := by
          intro sa member
          rcases List.mem_append.mp member with first | last
          · exact pCuts sa first
          · exact (qCuts sa last).trans Finset.inter_subset_left
        refine ⟨E, pStart, ?_, ?_, ?_, ?_, ?_, cuts, ?_, ?_, ?_, ?_⟩
        · change M.proposition1218LowerLayerRepairTrace hbond U.state U.lower
            (P.steps ++ Q.steps) E.remaining (U.lower ∩ E.remaining)
          rw [remaining, ← lower]
          exact .cons pTrace qTrace
        · rw [remaining, ← lower]
          exact qProper
        · rw [remaining, ← lower]
          exact qState
        · intro sa member
          exact (List.mem_append.mp member).elim (pShapes sa) (qShapes sa)
        · change (P.appendRun Q qStart).fourCount = 0
          rw [proposition1217Run.appendRun_fourCount, pFour, qFour, Nat.zero_add]
        · intro sa member q alive
          rcases List.mem_append.mp member with first | last
          · exact pDegrees sa first q alive
          · have saSubset : sa.1 ⊆ P.remaining :=
              qStartP ▸ proposition1217_state_subset_of_mem Q.chain Q.piece_subset Q.head last
            apply qDegrees sa last q
            exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
              ⟨(Finset.mem_inter.mp alive).1, saSubset (Finset.mem_inter.mp alive).2⟩,
              (Finset.mem_inter.mp alive).2⟩
        · rw [remaining, ← lower]
          exact qTerminal
        · rw [← bound, remaining]
          change U.lower.card ≤ (U.lower ∩ Q.remaining).card +
            3 * (P.steps ++ Q.steps).countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2))
          rw [List.countP_append, pCount]
          rw [lower] at qCost
          change (U.lower ∩ P.remaining).card ≤ _ at qCost
          omega
        · have outside := p1218_remaining_outside U.lower E.start E.steps cuts
          change E.remaining \ U.lower = E.start \ U.lower at outside
          rw [show E.start = U.state from pStart, p1218_state_sdiff_lower] at outside
          exact outside

end Boltzmann.Molecule.RawIncidence
