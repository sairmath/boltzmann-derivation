module

public import Boltzmann.Molecule.Cutting.Section15GrowthOriginalTracePlan

/-!
# Exceptional-shape exclusions on the extracted original growth records

Source: Proposition 15.1 case (1), page 186. The original record list is
the extraction from the SAME actual complete growth plan. Its absence of
33B and 44 follows positionwise from that actual executor's proved shape
profile; neither an arbitrary record sequence nor its exclusions are
supplied to the complete-plan theorem. Full original carrier, NoTwo and
the qualified two-sided cleanup scope are unchanged. No physical Good
predicate is inferred from an A shape.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

theorem Section15GrowthOriginalExtraction.noExceptional {S T : Finset M.Atom}
    {outputs : List MoleculeData}
    (extraction : M.Section15GrowthOriginalExtraction S T outputs)
    (excluded : ∀ output ∈ outputs,
      ¬ output.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFortyFour Finset.univ Finset.univ) :
    ∀ entry ∈ extraction.records,
      ¬ M.PieceIsThirtyThreeB entry.1 entry.2 ∧ ¬ M.PieceIsFortyFour entry.1 entry.2 := by
  have paired := extraction.shapes
  generalize recordsEq : extraction.records = records at paired ⊢
  clear extraction recordsEq
  revert excluded
  induction paired with
  | nil => simp
  | @cons output entry outputs records head tail ih =>
    intro excluded old member
    rcases List.mem_cons.mp member with rfl | later
    · have actual := excluded output List.mem_cons_self
      exact ⟨fun shape => actual.1 (head.thirtyThreeB.mpr shape),
        fun shape => actual.2 (head.2.2.2.2.mpr shape)⟩
    · exact ih (fun next inside => excluded next (List.mem_cons_of_mem _ inside)) old later

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

/-- The actual constructed complete growth plan has no exceptional
original 33B or 44 records, without any final-shape premise. -/
theorem section15GrowthOriginalExtraction_noExceptional
    (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (full : data.incidence.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments)
    {h : data.incidence.BondOrientationWellFormed}
    {n m : data.incidence.Atom} {A : Finset data.incidence.Atom}
    {added : List data.incidence.Atom} (plan : data.incidence.Section15GrowthExecutionPlan h A)
    (growth : data.incidence.Section15OneBondGrowth h {n} added A)
    (w : data.incidence.Section15TransversalWitness A)
    (active : m ∈ data.incidence.section15XZero h A) :
    let extraction := data.section15GrowthOriginalExtraction wf allC full noTwo plan growth w active
    ∀ entry ∈ extraction.records,
      ¬ data.incidence.PieceIsThirtyThreeB entry.1 entry.2 ∧
      ¬ data.incidence.PieceIsFortyFour entry.1 entry.2 := by
  let extraction := data.section15GrowthOriginalExtraction wf allC full noTwo plan growth w active
  have profile := (data.section15GrowthExecution_spec wf allC full noTwo plan growth w active).1
  exact extraction.noExceptional (fun output member => (profile.2.2.2.2 output member).2)

end
end Boltzmann.Molecule.MoleculeData
