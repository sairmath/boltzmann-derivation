module

public import Boltzmann.Estimates.Prop1215ActualCutNoExceptional
public import Boltzmann.Estimates.Prop1215OptionTwoActualComponentStep

/-!
# Compose one actual Option 2 component with its exact retained output

In the fixed decision the retained free branch is replayed first; in the
free decision the component itself is replayed first. The supplied native
component and retained-output tallies give one original complete tally,
with additive Four cost and no exceptional pieces.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

private theorem compose
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A : Finset data.incidence.Atom) :
    ∀ (F : (generalCutOutputData data wf A true).incidence.proposition1217Tally)
      (G : (generalCutOutputData data wf A false).incidence.proposition1217Tally),
      F.start = Finset.univ → F.thirtyThreeBCount = 0 → F.fortyFourCount = 0 →
      G.start = Finset.univ → G.thirtyThreeBCount = 0 → G.fortyFourCount = 0 →
      ∃ T : data.incidence.proposition1217Tally,
        T.start = Finset.univ ∧ T.fourCount = F.fourCount + G.fourCount ∧
        T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 := by
  have result := q1215_actual_cut_tallies_compose_no_exceptional data wf regular Aᶜ
  dsimp only at result
  have same : Aᶜᶜ = A := by ext a; simp
  rw [same] at result
  intro F G fStart fNoB fNo44 gStart gNoB gNo44
  obtain ⟨_P, _Q, T, _pStart, _pEnd, _pSteps, _qStart, _qSteps,
      start, _steps, cost, noB, no44, _shapes⟩ :=
    result F G fStart fNoB fNo44 gStart gNoB gNo44
  exact ⟨T, start, cost, noB, no44⟩

/-- Combine the given component tally and the given tally on its exact
next carrier. Singleton shape is supplied by the actual producer, rather
than inferred from the bare component-step relation. -/
theorem q1215_option2_actual_step_tally_compose
    {data next : MoleculeData} (regular : data.incidence.IsRegular)
    {U : data.incidence.proposition1217UD} {W : next.incidence.proposition1217UD}
    {entry : Σ output : MoleculeData, output.incidence.proposition1217Tally} {k : ℕ}
    (step : q1215OptionTwoActualComponentStep data U entry next W k)
    (shapes : ∀ sa ∈ entry.2.steps,
      entry.1.incidence.PieceIsThree sa.1 sa.2 ∨ entry.1.incidence.PieceIsFour sa.1 sa.2)
    (tailT : next.incidence.proposition1217Tally)
    (tailStart : tailT.start = Finset.univ) (tailNoB : tailT.thirtyThreeBCount = 0)
    (tailNo44 : tailT.fortyFourCount = 0) :
    ∃ T : data.incidence.proposition1217Tally,
      T.start = Finset.univ ∧ T.fourCount = entry.2.fourCount + tailT.fourCount ∧
      T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 := by
  classical
  have entryNoB : entry.2.thirtyThreeBCount = 0 := by
    apply List.countP_eq_zero.mpr
    intro sa member
    have allowed : entry.1.incidence.PieceIsTwo sa.1 sa.2 ∨ entry.1.incidence.PieceIsThree sa.1 sa.2 ∨
        entry.1.incidence.PieceIsFour sa.1 sa.2 ∨ entry.1.incidence.PieceIsThirtyThreeA sa.1 sa.2 :=
      Or.inr ((shapes sa member).elim Or.inl (fun h => Or.inr (Or.inl h)))
    simpa only [decide_eq_true_eq] using (p1218_lower_finish_noExceptional allowed).1
  have entryNo44 : entry.2.fortyFourCount = 0 := by
    apply List.countP_eq_zero.mpr
    intro sa member
    have allowed : entry.1.incidence.PieceIsTwo sa.1 sa.2 ∨ entry.1.incidence.PieceIsThree sa.1 sa.2 ∨
        entry.1.incidence.PieceIsFour sa.1 sa.2 ∨ entry.1.incidence.PieceIsThirtyThreeA sa.1 sa.2 :=
      Or.inr ((shapes sa member).elim Or.inl (fun h => Or.inr (Or.inl h)))
    simpa only [decide_eq_true_eq] using (p1218_lower_finish_noExceptional allowed).2
  cases step with
  | fixed wf U whole c chosen fin E run finish start recorded =>
      obtain ⟨T, tStart, cost, noB, no44⟩ :=
        compose data wf regular (data.incidence.componentOfClass U.lower c)ᶜ tailT E
          tailStart tailNoB tailNo44 start entryNoB entryNo44
      exact ⟨T, tStart, cost.trans (Nat.add_comm _ _), noB, no44⟩
  | free wf U whole c chosen fin E run finish start recorded =>
      let A := data.incidence.componentOfClass U.lower c
      have selection : (U.afterFreeCut A).stateᶜ = A := by
        change (U.state \ A)ᶜ = A
        rw [whole]
        ext a
        simp
      have auxiliary (B : Finset data.incidence.Atom) (same : B = A) :
          ∀ G : (generalCutOutputData data wf B false).incidence.proposition1217Tally,
            G.start = Finset.univ → G.thirtyThreeBCount = 0 → G.fortyFourCount = 0 →
            ∃ T : data.incidence.proposition1217Tally,
              T.start = Finset.univ ∧ T.fourCount = E.fourCount + G.fourCount ∧
              T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 := by
        subst B
        intro G gStart gNoB gNo44
        exact compose data wf regular A E G start entryNoB entryNo44 gStart gNoB gNo44
      exact auxiliary _ selection tailT tailStart tailNoB tailNo44

end Boltzmann.HardSphere
