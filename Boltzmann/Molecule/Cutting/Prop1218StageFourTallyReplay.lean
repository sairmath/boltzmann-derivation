module

public import Boltzmann.Molecule.Cutting.Prop1218ActualCutTallyComposition
public import Boltzmann.Molecule.Cutting.Prop1218ActualFreeReplayLower
public import Boltzmann.Molecule.Cutting.Prop1218StageFourActualIteration

/-!
# Replay the recorded Stage 4 physical cuts on the original input

Induct on the given mixed physical trace. At each recorded cut, compose
its existing fixed tally with the one recursively replayed free tally.
Thus the original input has one complete tally with the exact sum of all
recorded Four costs and at least the terminal tally's actual pair count.
33B pieces remain in the original lower layer through every literal
free-output decoder. The physical source and terminal producers are never rerun.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- Replay a given actual Stage 4 trace and a given terminal complete tally
on that trace's original input. Four costs add exactly along the original
recorded native tallies, the actual terminal 33 count survives, and the
33B lower-layer location is inherited by that same original tally. -/
theorem p1218_stageFour_actual_trace_original_tally
    {data last : MoleculeData} {U : data.incidence.proposition1217UD}
    {V : last.incidence.proposition1217UD}
    {tallies : List (Σ output : MoleculeData, output.incidence.proposition1217Tally)} {n : ℕ}
    (trace : proposition1218StageFourActualTrace data U tallies last V n) :
    data.incidence.IsRegular →
    (∀ entry ∈ tallies, entry.2.start = Finset.univ ∧ entry.2.thirtyThreeBCount = 0 ∧ entry.2.fortyFourCount = 0) →
    ∀ terminal : last.incidence.proposition1217Tally,
      terminal.start = Finset.univ → terminal.fortyFourCount = 0 →
      (∀ sa ∈ terminal.steps, last.incidence.PieceIsThirtyThreeB sa.1 sa.2 → sa.2 ⊆ V.lower) →
      ∃ T : data.incidence.proposition1217Tally,
        T.start = Finset.univ ∧ T.fortyFourCount = 0 ∧
        T.fourCount = (tallies.map (fun entry => entry.2.fourCount)).sum + terminal.fourCount ∧
        terminal.steps.countP (fun sa => decide (last.incidence.PieceIsThirtyThree sa.1 sa.2)) ≤
          T.steps.countP (fun sa => decide (data.incidence.PieceIsThirtyThree sa.1 sa.2)) ∧
        (∀ sa ∈ T.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
          data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThree sa.1 sa.2) ∧
        (∀ sa ∈ T.steps, data.incidence.PieceIsThirtyThreeB sa.1 sa.2 → sa.2 ⊆ U.lower) := by
  induction trace with
  | nil data U =>
      intro _ _ terminal start no44 terminalLower
      refine ⟨terminal, start, no44, by simp, le_refl _, ?_, terminalLower⟩
      intro sa member
      rcases terminal.elementary sa member with two | three | four | pair | bad
      · exact Or.inl two
      · exact Or.inr (Or.inl three)
      · exact Or.inr (Or.inr (Or.inl four))
      · exact Or.inr (Or.inr (Or.inr pair))
      · exact False.elim ((List.countP_eq_zero.mp no44 sa member) (decide_eq_true bad))
  | fixed data wf hbond U whole A inside full e boundary tally start rest ih =>
      intro regular valid terminal terminalStart terminalNo44 terminalLower
      have head := valid _ List.mem_cons_self
      have tailValid := fun entry member => valid entry (List.mem_cons_of_mem _ member)
      obtain ⟨tailT, tailStart, tailNo44, tailCost, tailGain, _, tailLower⟩ :=
        ih (generalCutOutputData_isRegular data wf Aᶜ regular true)
          tailValid terminal terminalStart terminalNo44 terminalLower
      obtain ⟨P, Q, T, _, _, pSteps, _, _, _, _, tStart, _, _, no44, cost, gain, shapes, located⟩ :=
        p1218_actual_cut_tallies_compose data wf regular A tailT tally
          tailStart tailNo44 start head.2.1 head.2.2
      have pLower := p1218_stageFour_free_replay_thirtyThreeB_lower
        data wf regular U whole A tailT P tailNo44 pSteps tailLower
      refine ⟨T, tStart, no44, ?_, tailGain.trans gain, shapes, ?_⟩
      · simp only [List.map_cons, List.sum_cons]
        rw [cost, tailCost]
        omega
      · intro sa member isB
        exact pLower sa (located sa member isB).1 isB
  | isolated data wf hbond U whole A inside nonempty boundary tally start rest ih =>
      intro regular valid terminal terminalStart terminalNo44 terminalLower
      have head := valid _ List.mem_cons_self
      have tailValid := fun entry member => valid entry (List.mem_cons_of_mem _ member)
      obtain ⟨tailT, tailStart, tailNo44, tailCost, tailGain, _, tailLower⟩ :=
        ih (generalCutOutputData_isRegular data wf Aᶜ regular true)
          tailValid terminal terminalStart terminalNo44 terminalLower
      obtain ⟨P, Q, T, _, _, pSteps, _, _, _, _, tStart, _, _, no44, cost, gain, shapes, located⟩ :=
        p1218_actual_cut_tallies_compose data wf regular A tailT tally
          tailStart tailNo44 start head.2.1 head.2.2
      have pLower := p1218_stageFour_free_replay_thirtyThreeB_lower
        data wf regular U whole A tailT P tailNo44 pSteps tailLower
      refine ⟨T, tStart, no44, ?_, tailGain.trans gain, shapes, ?_⟩
      · simp only [List.map_cons, List.sum_cons]
        rw [cost, tailCost]
        omega
      · intro sa member isB
        exact pLower sa (located sa member isB).1 isB

/-- The same replayed original tally has physical 33B goodness under the
original D, using the original lower weak count. Under original Reduction 1,
all its 33 pieces are good and the terminal actual pair gain survives in
its original-D good count. No terminal-D Reduction 1 is required. -/
theorem p1218_stageFour_actual_trace_original_good_tally
    {data last : MoleculeData} (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    {U : data.incidence.proposition1217UD} (whole : U.state = Finset.univ)
    {V : last.incidence.proposition1217UD}
    {tallies : List (Σ output : MoleculeData, output.incidence.proposition1217Tally)} {n : ℕ}
    (trace : proposition1218StageFourActualTrace data U tallies last V n)
    (valid : ∀ entry ∈ tallies, entry.2.start = Finset.univ ∧
      entry.2.thirtyThreeBCount = 0 ∧ entry.2.fortyFourCount = 0)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (noWeak : data.incidence.definition1216WeakDegeneracyCount D U.lower = 0)
    (reductionOne : ∀ S : Finset data.incidence.Atom, S ⊆ U.state →
      ∀ A : Finset data.incidence.Atom, A ⊆ S → data.incidence.PieceIsThirtyThreeA S A →
        data.incidence.IsGoodPiece S A D)
    (terminal : last.incidence.proposition1217Tally)
    (terminalStart : terminal.start = Finset.univ) (terminalNo44 : terminal.fortyFourCount = 0)
    (terminalLower : ∀ sa ∈ terminal.steps, last.incidence.PieceIsThirtyThreeB sa.1 sa.2 → sa.2 ⊆ V.lower) :
    ∃ T : data.incidence.proposition1217Tally,
      T.start = U.state ∧ T.fortyFourCount = 0 ∧
      T.fourCount = (tallies.map (fun entry => entry.2.fourCount)).sum + terminal.fourCount ∧
      terminal.steps.countP (fun sa => decide (last.incidence.PieceIsThirtyThree sa.1 sa.2)) ≤
        T.goodCount D ∧
      (∀ sa ∈ T.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
        data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThree sa.1 sa.2) ∧
      (∀ sa ∈ T.steps, data.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
        sa.2 ⊆ U.lower ∧ data.incidence.IsGoodPiece sa.1 sa.2 D) ∧
      (∀ sa ∈ T.steps, data.incidence.PieceIsThirtyThree sa.1 sa.2 →
        data.incidence.IsGoodPiece sa.1 sa.2 D) := by
  obtain ⟨T, start, no44, cost, gain, shapes, located⟩ :=
    p1218_stageFour_actual_trace_original_tally trace regular valid
      terminal terminalStart terminalNo44 terminalLower
  have originalStart : T.start = U.state := start.trans whole.symm
  have goodB : ∀ sa ∈ T.steps, data.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
      data.incidence.IsGoodPiece sa.1 sa.2 D := by
    intro sa member shape
    exact p1218_lower_thirtyThreeB_isGoodPiece wf.linePathWellFormed wf.parentAcyclic
      regular noTwo wf.atomsHaveTwoTopPorts D noWeak (located sa member shape) shape
  have allGood : ∀ sa ∈ T.steps, data.incidence.PieceIsThirtyThree sa.1 sa.2 →
      data.incidence.IsGoodPiece sa.1 sa.2 D := by
    intro sa member shape
    by_cases typeA : data.incidence.PieceIsThirtyThreeA sa.1 sa.2
    · have current : sa.1 ⊆ U.state := originalStart ▸
        proposition1217_state_subset_of_mem T.chain T.piece_subset T.head member
      exact reductionOne sa.1 current sa.2 (T.piece_subset sa member) typeA
    · exact goodB sa member ⟨shape, typeA⟩
  have pairGood : T.steps.countP (fun sa => decide (data.incidence.PieceIsThirtyThree sa.1 sa.2)) ≤
      T.goodCount D := by
    apply List.countP_mono_left
    intro sa member shape
    exact decide_eq_true (allGood sa member (of_decide_eq_true shape))
  exact ⟨T, originalStart, no44, cost, gain.trans pairGood, shapes,
    fun sa member shape => ⟨located sa member shape, goodB sa member shape⟩, allGood⟩

end Boltzmann.Molecule.RawIncidence
