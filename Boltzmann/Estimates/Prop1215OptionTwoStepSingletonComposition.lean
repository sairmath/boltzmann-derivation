module

public import Boltzmann.Estimates.Prop1215ActualRegionalSingletonComposition
public import Boltzmann.Estimates.Prop1215OptionTwoActualComponentStep

/-!
# Preserve the original lower singleton region through one actual step

Compose the supplied component and exact remainder tallies, retaining
their cost and no-exceptional properties. The remainder's native lower
labels are read literally, so every original lower atom is still cut in
a Three/Four singleton on the source carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

private theorem compose
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A V : Finset data.incidence.Atom) :
    let free := generalCutOutputData data wf A true
    let fixed := generalCutOutputData data wf A false
    let fa := generalCutOutputAtomEquiv data wf A true
    let ga := generalCutOutputAtomEquiv data wf A false
    ∀ (F : free.incidence.proposition1217Tally) (G : fixed.incidence.proposition1217Tally),
      F.start = Finset.univ → F.thirtyThreeBCount = 0 → F.fortyFourCount = 0 →
      G.start = Finset.univ → G.thirtyThreeBCount = 0 → G.fortyFourCount = 0 →
      q1215SingletonsOn free.incidence F.steps (Finset.univ.filter (fun a => (fa a).val ∈ V)) →
      q1215SingletonsOn fixed.incidence G.steps (Finset.univ.filter (fun a => (ga a).val ∈ V)) →
      ∃ T : data.incidence.proposition1217Tally,
        T.start = Finset.univ ∧ T.fourCount = F.fourCount + G.fourCount ∧
        T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧ q1215SingletonsOn data.incidence T.steps V := by
  have result := q1215_actual_cut_tallies_compose_no_exceptional data wf regular Aᶜ
  have regional := q1215_actual_cut_replay_singletons_on data wf regular Aᶜ V
  dsimp only at result regional
  have same : Aᶜᶜ = A := by ext a; simp
  rw [same] at result regional
  intro free fixed fa ga F G fStart fNoB fNo44 gStart gNoB gNo44 fShapes gShapes
  obtain ⟨P, Q, T, _pStart, _pEnd, pSteps, _qStart, qSteps,
      start, steps, cost, noB, no44, _shapes⟩ :=
    result F G fStart fNoB fNo44 gStart gNoB gNo44
  refine ⟨T, start, cost, noB, no44, ?_⟩
  rw [steps, pSteps, qSteps]
  exact regional F G fShapes gShapes

/-- One genuine component step preserves the source lower Three/Four
singleton condition when the exact retained-output tally has that
condition on its native lower labels. -/
theorem q1215_option2_actual_step_singleton_tally_compose
    {data next : MoleculeData} (regular : data.incidence.IsRegular)
    {U : data.incidence.proposition1217UD} {W : next.incidence.proposition1217UD}
    {entry : Σ output : MoleculeData, output.incidence.proposition1217Tally} {k : ℕ}
    (step : q1215OptionTwoActualComponentStep data U entry next W k)
    (shapes : ∀ sa ∈ entry.2.steps,
      entry.1.incidence.PieceIsThree sa.1 sa.2 ∨ entry.1.incidence.PieceIsFour sa.1 sa.2)
    (tailT : next.incidence.proposition1217Tally)
    (tailStart : tailT.start = Finset.univ) (tailNoB : tailT.thirtyThreeBCount = 0)
    (tailNo44 : tailT.fortyFourCount = 0)
    (tailShapes : q1215SingletonsOn next.incidence tailT.steps W.lower) :
    ∃ T : data.incidence.proposition1217Tally,
      T.start = Finset.univ ∧ T.fourCount = entry.2.fourCount + tailT.fourCount ∧
      T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      q1215SingletonsOn data.incidence T.steps U.lower := by
  classical
  have excludes (sa) (member : sa ∈ entry.2.steps) := p1218_lower_finish_noExceptional
    (Or.inr ((shapes sa member).elim Or.inl (fun h => Or.inr (Or.inl h))) :
      entry.1.incidence.PieceIsTwo sa.1 sa.2 ∨ entry.1.incidence.PieceIsThree sa.1 sa.2 ∨
        entry.1.incidence.PieceIsFour sa.1 sa.2 ∨ entry.1.incidence.PieceIsThirtyThreeA sa.1 sa.2)
  have entryNoB : entry.2.thirtyThreeBCount = 0 := by
    apply List.countP_eq_zero.mpr
    intro sa member
    simpa only [decide_eq_true_eq] using (excludes sa member).1
  have entryNo44 : entry.2.fortyFourCount = 0 := by
    apply List.countP_eq_zero.mpr
    intro sa member
    simpa only [decide_eq_true_eq] using (excludes sa member).2
  cases step with
  | fixed wf U whole c chosen fin E run finish start recorded =>
      obtain ⟨T, tStart, cost, noB, no44, region⟩ :=
        compose data wf regular (data.incidence.componentOfClass U.lower c)ᶜ U.lower tailT E
          tailStart tailNoB tailNo44 start entryNoB entryNo44 tailShapes
          (fun sa member _ _ _ => shapes sa member)
      exact ⟨T, tStart, cost.trans (Nat.add_comm _ _), noB, no44, region⟩
  | free wf U whole c chosen fin E run finish start recorded =>
      let A := data.incidence.componentOfClass U.lower c
      let atoms := generalCutOutputAtomEquiv data wf (U.afterFreeCut A).stateᶜ false
      have tailRegion : q1215SingletonsOn _ tailT.steps
          (Finset.univ.filter (fun a => (atoms a).val ∈ U.lower)) := by
        intro sa member a lower inPiece
        apply tailShapes sa member a _ inPiece
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        change (atoms a).val ∈ U.lower ∩ (U.afterFreeCut A).state
        exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp lower).2, by simpa using (atoms a).property⟩
      have selection : (U.afterFreeCut A).stateᶜ = A := by
        change (U.state \ A)ᶜ = A
        rw [whole]
        ext a
        simp
      have auxiliary (B : Finset data.incidence.Atom) (same : B = A) :
          let fixed := generalCutOutputData data wf B false
          let ga := generalCutOutputAtomEquiv data wf B false
          ∀ G : fixed.incidence.proposition1217Tally,
            G.start = Finset.univ → G.thirtyThreeBCount = 0 → G.fortyFourCount = 0 →
            q1215SingletonsOn fixed.incidence G.steps (Finset.univ.filter (fun a => (ga a).val ∈ U.lower)) →
            ∃ T : data.incidence.proposition1217Tally,
              T.start = Finset.univ ∧ T.fourCount = E.fourCount + G.fourCount ∧
              T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧ q1215SingletonsOn data.incidence T.steps U.lower := by
        subst B
        intro fixed ga G gStart gNoB gNo44 gShapes
        exact compose data wf regular A U.lower E G start entryNoB entryNo44 gStart gNoB gNo44
          (fun sa member _ _ _ => shapes sa member) gShapes
      exact auxiliary _ selection tailT tailStart tailNoB tailNo44 tailRegion

end Boltzmann.HardSphere
