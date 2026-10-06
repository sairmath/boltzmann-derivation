module

public import Boltzmann.Molecule.Cutting.Prop1218SelectPartStandaloneOriginalRun
public import Boltzmann.Molecule.Cutting.Prop1218SelectFamilyStandaloneFour

/-!
# Original family Run retaining the actual standalone executions

Choose each actual counted execution, its complete native tally and its
literal original replay together. The existing SELECT separation proof
rebases those same original part runs after earlier parts, and the existing
assembler concatenates them. The combined Four counter is the sum of the
chosen actual counters and obeys their original seed budget.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open MoleculeData.GeneralCutComponents

/-- Produce one original chronological SELECT-family Run while retaining
each actual standalone execution and the exact ordered original replay of
its own native tally. The same native counters determine the combined Run. -/
theorem p1218_selectFamily_standalone_original_run
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    {hbond : data.incidence.BondOrientationWellFormed}
    {U : data.incidence.proposition1217UD}
    (canonical : data.incidence.proposition1217IsCanonicalUD hbond U)
    {Y : Finset data.incidence.Atom} {family : Finset (Finset data.incidence.Atom)} {n : ℕ}
    (output : data.incidence.proposition1218StageThreeSelectOutput U Y family n) :
    let M := data.incidence
    let F := generalCutOutputData data wf U.stateᶜ false
    let wfF := generalCutOutputData_wellFormed data wf U.stateᶜ false
    let atomsF := generalCutOutputAtomEquiv data wf U.stateᶜ false
    let selected := fun A : Finset M.Atom =>
      Finset.univ.filter (fun a : F.incidence.Atom => (atomsF a).val ∈ A)
    let G := fun A => generalCutOutputData F wfF (selected A) true
    let decode := fun (A : Finset M.Atom) (a : (G A).incidence.Atom) =>
      (atomsF ((generalCutOutputAtomEquiv F wfF (selected A) true) a).val).val
    ∃ (R : M.proposition1217Run) (f : Finset M.Atom → ℕ) (Q : Finset M.Atom → M.proposition1217Run),
      R.start = U.state ∧ R.remaining = U.state \ family.biUnion id ∧
      R.fourCount = family.sum f ∧ R.fourCount ≤ Y.card ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      ∀ A ∈ family,
        (Q A).start = U.state ∧ (Q A).remaining = U.state \ A ∧ (Q A).fourCount = f A ∧
        (∀ sa ∈ (Q A).steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
          M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
        f A ≤ 1 ∧ (0 < f A → ∀ a ∈ A, M.degreeIn U.state a = 4) ∧
        ∃ (fin : DownState (G A).incidence) (t p : ℕ)
          (tally : (G A).incidence.proposition1217Tally),
          (G A).incidence.DownCountedRun ⟨Finset.univ, ∅, ∅⟩ fin t (f A) p ∧ fin.remaining = ∅ ∧
          tally.start = Finset.univ ∧ tally.fourCount = f A ∧
          tally.thirtyThreeBCount = 0 ∧ tally.fortyFourCount = 0 ∧
          (Q A).steps = tally.steps.map
            (fun sa => (U.state \ (A \ sa.1.image (decode A)), sa.2.image (decode A))) := by
  classical
  intro M F wfF atomsF selected G decode
  let Native (A : Finset M.Atom) (f : ℕ) (Q : M.proposition1217Run) : Prop :=
    ∃ (fin : DownState (G A).incidence) (t p : ℕ)
      (tally : (G A).incidence.proposition1217Tally),
      (G A).incidence.DownCountedRun ⟨Finset.univ, ∅, ∅⟩ fin t f p ∧ fin.remaining = ∅ ∧
      tally.start = Finset.univ ∧ tally.fourCount = f ∧
      tally.thirtyThreeBCount = 0 ∧ tally.fortyFourCount = 0 ∧
      Q.steps = tally.steps.map
        (fun sa => (U.state \ (A \ sa.1.image (decode A)), sa.2.image (decode A)))
  have pieces : ∀ A : Finset M.Atom, ∃ (f : ℕ) (Q : M.proposition1217Run), A ∈ family →
      Q.start = U.state ∧ Q.remaining = U.state \ A ∧ Q.fourCount = f ∧
      (∀ sa ∈ Q.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      f ≤ 1 ∧ (0 < f → ∀ a ∈ A, M.degreeIn U.state a = 4) ∧ Native A f Q := by
    intro A
    by_cases part : A ∈ family
    · obtain ⟨fin, t, f, p, tally, Q, run, finished, start, four, no33B, no44,
        qStart, qRemaining, qSteps, qFour, shapes, unit, positive⟩ :=
        p1218_selectPart_standalone_original_run data wf regular noTwo canonical output part
      exact ⟨f, Q, fun _ => ⟨qStart, qRemaining, qFour, shapes, unit, positive,
        fin, t, p, tally, run, finished, start, four, no33B, no44, qSteps⟩⟩
    · exact ⟨0, M.p1218_emptyRun U.state, fun member => False.elim (part member)⟩
  choose f Q chosen using pieces
  have parts : ∀ A ∈ family,
      (Q A).start = U.state ∧ (Q A).remaining = U.state \ A ∧ (Q A).fourCount = f A ∧
      (∀ sa ∈ (Q A).steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) := by
    intro A part
    obtain ⟨start, remaining, four, shapes, _⟩ := chosen A part
    exact ⟨start, remaining, four, shapes⟩
  have bound : family.sum f ≤ Y.card := p1218_selectOutput_fourCounts_le_seed_card output f
    (fun A part => ⟨(chosen A part).2.2.2.2.1, (chosen A part).2.2.2.2.2.1⟩)
  obtain ⟨_, _, _, _, _, partsFamily, terminal, _⟩ := output
  obtain ⟨R, start, remaining, four, shapes⟩ := p1218_selectFamily_assemble_original_runs
    wf.linePathWellFormed partsFamily terminal Q f parts family (fun _ member => member)
  exact ⟨R, f, Q, start, remaining, four, four.le.trans bound, shapes, chosen⟩

end Boltzmann.Molecule.RawIncidence
