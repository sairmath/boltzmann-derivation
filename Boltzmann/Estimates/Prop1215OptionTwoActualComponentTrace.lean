module

public import Boltzmann.Estimates.Prop1215OptionTwoActualComponentStep

/-!
# A terminating sequence on the changing actual component carrier

Concatenate genuine component steps, using each exact retained output as
the next source. Native atom-cardinality induction exhausts the lower set.
The trace counts its actual free decisions, and the same native tallies
have exactly this total Four count. Identification of these changing
decisions with the unchanged original G is a separate transport step.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- A chronological chain of actual component cuts, with their own native
original-DOWN tallies and exact intervening molecule carriers. -/
inductive q1215OptionTwoActualComponentTrace :
    (data : MoleculeData) → data.incidence.proposition1217UD →
    List (Σ output : MoleculeData, output.incidence.proposition1217Tally) →
    (last : MoleculeData) → last.incidence.proposition1217UD → ℕ → Prop
  | nil (data : MoleculeData) (U : data.incidence.proposition1217UD) :
      q1215OptionTwoActualComponentTrace data U [] data U 0
  | cons {data next last : MoleculeData}
      {U : data.incidence.proposition1217UD} {W : next.incidence.proposition1217UD}
      {Z : last.incidence.proposition1217UD}
      {entry : Σ output : MoleculeData, output.incidence.proposition1217Tally}
      {tail : List (Σ output : MoleculeData, output.incidence.proposition1217Tally)} {k n : ℕ}
      (step : q1215OptionTwoActualComponentStep data U entry next W k)
      (rest : q1215OptionTwoActualComponentTrace next W tail last Z n) :
      q1215OptionTwoActualComponentTrace data U (entry :: tail) last Z (k + n)

/-- Construct a finite actual component chronology exhausting lower.
Every generated native DOWN consists of singleton pieces, and their same
Four counters sum to the trace's actual number of free decisions. -/
theorem q1215_option2_actual_component_iteration
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ data.incidence.Parent a b)
    (full : data.incidence.r106IsFullIn U.state U.lower)
    (forest : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation U.lower)
    (noTop : data.incidence.NoCTopFixedEndIn U.state U.upper) :
    ∃ (last : MoleculeData) (_wfLast : last.WellFormed) (Z : last.incidence.proposition1217UD)
        (tallies : List (Σ output : MoleculeData, output.incidence.proposition1217Tally)) (n : ℕ),
      q1215OptionTwoActualComponentTrace data U tallies last Z n ∧
      Z.state = Finset.univ ∧ Z.lower = ∅ ∧ Z.upper = Finset.univ ∧
      last.incidence.IsRegular ∧ last.incidence.NoTwoOvSegments ∧
      last.incidence.NoCTopFixedEndIn Z.state Z.upper ∧
      (∀ entry ∈ tallies, entry.2.start = Finset.univ ∧
        (∀ sa ∈ entry.2.steps, entry.1.incidence.PieceIsThree sa.1 sa.2 ∨ entry.1.incidence.PieceIsFour sa.1 sa.2)) ∧
      (tallies.map (fun entry => entry.2.fourCount)).sum = n := by
  classical
  induction fuel : Fintype.card data.incidence.Atom using Nat.strong_induction_on generalizing data with
  | h bound ih =>
      by_cases empty : U.lower = ∅
      · have upper : U.upper = Finset.univ := by
          have cover := U.union_eq
          rw [empty, Finset.union_empty, whole] at cover
          exact cover
        exact ⟨data, wf, U, [], 0, .nil data U, whole, empty, upper, regular, noTwo, noTop,
          fun _ member => False.elim (List.not_mem_nil member), rfl⟩
      · obtain ⟨a, member⟩ := Finset.nonempty_iff_ne_empty.mpr empty
        let c := data.incidence.atomBondComponent U.lower ⟨a, member⟩
        obtain ⟨next, wfNext, W, entry, k, step, wWhole, regNext, noTwoNext, directionNext,
            fullNext, forestNext, noTopNext, shrink, start, four, shapes, _fixedShapes⟩ :=
          q1215_option2_actual_component_step data wf regular noTwo U whole noReverse full forest noTop c
        have smaller : Fintype.card next.incidence.Atom < bound := shrink.trans_eq fuel
        obtain ⟨last, wfLast, Z, tail, n, trace, zWhole, lowerEmpty, upperWhole, regLast, noTwoLast,
            noTopLast, valid, sum⟩ :=
          ih (Fintype.card next.incidence.Atom) smaller next wfNext regNext noTwoNext W wWhole
            directionNext fullNext forestNext noTopNext rfl
        refine ⟨last, wfLast, Z, entry :: tail, k + n, .cons step trace, zWhole, lowerEmpty, upperWhole,
          regLast, noTwoLast, noTopLast, ?_, ?_⟩
        · intro item itemMember
          rcases List.mem_cons.mp itemMember with rfl | later
          · exact ⟨start, shapes⟩
          · exact valid item later
        · simp only [List.map_cons, List.sum_cons, four, sum]

end Boltzmann.HardSphere
