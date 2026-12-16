module

public import Boltzmann.Molecule.Cutting.Prop1218SelectPartStandaloneFour
public import Boltzmann.Molecule.Cutting.Prop1218StageThreeSelectFourBound

/-!
# The actual standalone SELECT-family Four budget

Choose one produced native counted execution and complete tally for each
actual standalone selected part. Keep its exact Four counter throughout
the original disjoint-seed charge. The sum of these actual counters is at
most the original seed budget. No family of executions or counters is an
input, and no raw-incidence execution is substituted for an actual output.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open MoleculeData.GeneralCutComponents

/-- The original canonical SELECT source produces actual standalone
executions and complete tallies for all its parts. Their own Four counters
sum to at most the original seed count. -/
theorem p1218_selectFamily_standalone_tallies_four_bound
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    {hbond : data.incidence.BondOrientationWellFormed}
    {U : data.incidence.proposition1217UD}
    (canonical : data.incidence.proposition1217IsCanonicalUD hbond U)
    {Y : Finset data.incidence.Atom} {family : Finset (Finset data.incidence.Atom)} {n : ℕ}
    (output : data.incidence.proposition1218StageThreeSelectOutput U Y family n) :
    let F := generalCutOutputData data wf U.stateᶜ false
    let wfF := generalCutOutputData_wellFormed data wf U.stateᶜ false
    let atomsF := generalCutOutputAtomEquiv data wf U.stateᶜ false
    let selected := fun A : Finset data.incidence.Atom =>
      Finset.univ.filter (fun a : F.incidence.Atom => (atomsF a).val ∈ A)
    let G := fun A => generalCutOutputData F wfF (selected A) true
    ∃ f : Finset data.incidence.Atom → ℕ,
      family.sum f ≤ Y.card ∧
      ∀ A ∈ family,
        f A ≤ 1 ∧ (0 < f A → ∀ a ∈ A, data.incidence.degreeIn U.state a = 4) ∧
        ∃ (fin : DownState (G A).incidence) (t p : ℕ)
          (tally : (G A).incidence.proposition1217Tally),
          (G A).incidence.DownCountedRun ⟨Finset.univ, ∅, ∅⟩ fin t (f A) p ∧
          fin.remaining = ∅ ∧ tally.start = Finset.univ ∧ tally.fourCount = f A ∧
          tally.thirtyThreeBCount = 0 ∧ tally.fortyFourCount = 0 := by
  classical
  intro F wfF atomsF selected G
  have perPart : ∀ A : Finset data.incidence.Atom, ∃ f : ℕ,
      A ∈ family →
        f ≤ 1 ∧ (0 < f → ∀ a ∈ A, data.incidence.degreeIn U.state a = 4) ∧
        ∃ (fin : DownState (G A).incidence) (t p : ℕ)
          (tally : (G A).incidence.proposition1217Tally),
          (G A).incidence.DownCountedRun ⟨Finset.univ, ∅, ∅⟩ fin t f p ∧
          fin.remaining = ∅ ∧ tally.start = Finset.univ ∧ tally.fourCount = f ∧
          tally.thirtyThreeBCount = 0 ∧ tally.fortyFourCount = 0 := by
    intro A
    by_cases part : A ∈ family
    · obtain ⟨fin, t, f, p, tally, run, finished, start, four, no33B, no44, unit, positive⟩ :=
        p1218_selectPart_standalone_tally_four_bound data wf regular noTwo canonical output part
      exact ⟨f, fun _ => ⟨unit, positive, fin, t, p, tally,
        run, finished, start, four, no33B, no44⟩⟩
    · exact ⟨0, fun member => False.elim (part member)⟩
  choose f chosen using perPart
  refine ⟨f, ?_, chosen⟩
  exact p1218_selectOutput_fourCounts_le_seed_card output f
    (fun A part => ⟨(chosen A part).1, (chosen A part).2.1⟩)

end Boltzmann.Molecule.RawIncidence
