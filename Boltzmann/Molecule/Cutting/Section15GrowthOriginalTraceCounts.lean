module

public import Boltzmann.Molecule.Cutting.Section15GrowthOriginalTracePlan
public import Boltzmann.Molecule.Cutting.Section15RepairedATraceShapes
public import Boltzmann.Molecule.Cutting.Section15FinalScaleGrowth

/-!
# Positive elementary original growth records and exact shape counts

Source: Proposition 15.1 case (1), page 186. Counts are transported from
the SAME complete growth execution through its positionwise original
record extraction. The long-chain conclusion constructs the activation
partner and plan; it does not assume an arbitrary trace or final count.
Full original carrier and structural NoTwo remain explicit. The A count
is a shape count, not physical Good; mixed cleanup retains its qualified
two-sided order. Subsequent source-cell repair is a separate construction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

theorem Section15GrowthOriginalExtraction.elementary {S T : Finset M.Atom}
    {outputs : List MoleculeData}
    (extraction : M.Section15GrowthOriginalExtraction S T outputs)
    (elementary : ∀ output ∈ outputs,
      output.incidence.PieceIsElementary Finset.univ Finset.univ) :
    ∀ entry ∈ extraction.records, M.PieceIsElementary entry.1 entry.2 := by
  have paired := extraction.shapes
  generalize recordsEq : extraction.records = records at paired ⊢
  clear extraction recordsEq
  revert elementary
  induction paired with
  | nil => simp
  | @cons output entry outputs records head tail ih =>
    intro elementary old member
    rcases List.mem_cons.mp member with rfl | later
    · exact head.1.mp (elementary output List.mem_cons_self)
    · exact ih (fun next inside => elementary next (List.mem_cons_of_mem _ inside)) old later

theorem Section15GrowthOriginalExtraction.four_count {S T : Finset M.Atom}
    {outputs : List MoleculeData}
    (extraction : M.Section15GrowthOriginalExtraction S T outputs) :
    (extraction.records.filter fun entry => decide (M.PieceIsFour entry.1 entry.2)).length =
      section15ActualOutputCount (fun N => N.PieceIsFour Finset.univ Finset.univ) outputs :=
  (section15ActualOutputCount_eq_of_forall₂
    (fun N => N.PieceIsFour Finset.univ Finset.univ)
    (fun entry : Finset M.Atom × Finset M.Atom => M.PieceIsFour entry.1 entry.2)
    (extraction.shapes.imp (fun _ _ shape => shape.2.1))).symm

theorem Section15GrowthOriginalExtraction.a_count {S T : Finset M.Atom}
    {outputs : List MoleculeData}
    (extraction : M.Section15GrowthOriginalExtraction S T outputs) :
    (extraction.records.filter fun entry => decide (M.PieceIsThirtyThreeA entry.1 entry.2)).length =
      section15ActualOutputCount (fun N => N.PieceIsThirtyThreeA Finset.univ Finset.univ) outputs :=
  (section15ActualOutputCount_eq_of_forall₂
    (fun N => N.PieceIsThirtyThreeA Finset.univ Finset.univ)
    (fun entry : Finset M.Atom × Finset M.Atom => M.PieceIsThirtyThreeA entry.1 entry.2)
    (extraction.shapes.imp (fun _ _ shape => shape.2.2.2.1))).symm

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

variable (data : MoleculeData) (wf : data.WellFormed)
  (allC : data.IsCMolecule) (full : data.incidence.IsFull)
  (noTwo : data.incidence.NoTwoOvSegments)
  {h : data.incidence.BondOrientationWellFormed}
  {n m : data.incidence.Atom} {A : Finset data.incidence.Atom}
  {added : List data.incidence.Atom} (plan : data.incidence.Section15GrowthExecutionPlan h A)
  (growth : data.incidence.Section15OneBondGrowth h {n} added A)
  (w : data.incidence.Section15TransversalWitness A)
  (active : m ∈ data.incidence.section15XZero h A)

theorem section15GrowthOriginalExtraction_spec :
    let extraction := data.section15GrowthOriginalExtraction wf allC full noTwo plan growth w active
    (∀ entry ∈ extraction.records, data.incidence.PieceIsElementary entry.1 entry.2) ∧
      (∀ entry ∈ extraction.records, ∀ q ∈ entry.2,
        0 < data.incidence.pieceDegree entry.1 entry.2 q) ∧
      (extraction.records.filter fun entry =>
        decide (data.incidence.PieceIsThirtyThreeA entry.1 entry.2)).length = 1 + plan.activeCount ∧
      (extraction.records.filter fun entry =>
        decide (data.incidence.PieceIsFour entry.1 entry.2)).length = 1 := by
  let extraction := data.section15GrowthOriginalExtraction wf allC full noTwo plan growth w active
  have profile := (data.section15GrowthExecution_spec wf allC full noTwo plan growth w active).1
  have elementary := extraction.elementary (fun output member => (profile.2.2.2.2 output member).1)
  exact ⟨elementary, (fun entry member _ inside =>
    data.incidence.section15_elementary_degree_positive (elementary entry member) inside),
    extraction.a_count.trans profile.2.2.2.1, extraction.four_count.trans profile.2.2.1⟩

/-- The actual long closure chain constructs its original full-state trace
with at least D A-records and exactly one Four-record. No physical good
classification or external cutting-sequence witness is a premise. -/
theorem section15GrowthOriginalExtraction_exists_long
    {steps : List (Finset data.incidence.Atom × Finset data.incidence.Atom × List data.incidence.Atom)}
    (chain : data.incidence.Section15ClosureGrowth h A steps Finset.univ)
    (d : ℕ) (dimension : 2 ≤ d) (long : section15FinalD d ≤ steps.length) :
    ∃ (m : data.incidence.Atom) (activation : m ∈ data.incidence.section15XZero h A)
      (chosen : data.incidence.Section15GrowthExecutionPlan h A),
      let extraction := data.section15GrowthOriginalExtraction wf allC full noTwo
        chosen growth w activation
      data.incidence.Section15OptionOneOriginalTrace Finset.univ extraction.records ∅ ∧
      (∀ entry ∈ extraction.records, data.incidence.PieceIsElementary entry.1 entry.2) ∧
      (∀ entry ∈ extraction.records, ∀ q ∈ entry.2,
        0 < data.incidence.pieceDegree entry.1 entry.2 q) ∧
      section15FinalD d ≤ (extraction.records.filter fun entry =>
        decide (data.incidence.PieceIsThirtyThreeA entry.1 entry.2)).length ∧
      (extraction.records.filter fun entry =>
        decide (data.incidence.PieceIsFour entry.1 entry.2)).length = 1 := by
  have positive : 0 < steps.length := by
    have bound := section15FinalD_base_le d dimension
    omega
  have activeSet : data.incidence.section15XZero h A ≠ ∅ := by
    cases chain with
    | nil => simp at positive
    | cons activation _ _ => exact activation
  obtain ⟨m, activation⟩ := Finset.nonempty_iff_ne_empty.mpr activeSet
  have outside := ((data.incidence.mem_section15XZero h A m).mp activation).1
  have notFull : A ≠ Finset.univ := fun same => outside (same.symm ▸ Finset.mem_univ m)
  obtain ⟨chosen, length⟩ := chain.exists_executionPlan wf.atomsHaveTwoTopPorts
    wf.atomsHaveTwoBottomPorts rfl w
  rw [ite_eq_right notFull] at length
  let extraction := data.section15GrowthOriginalExtraction wf allC full noTwo
    chosen growth w activation
  have spec := data.section15GrowthOriginalExtraction_spec wf allC full noTwo
    chosen growth w activation
  refine ⟨m, activation, chosen, extraction.trace, spec.1, spec.2.1, ?_, spec.2.2.2⟩
  rw [spec.2.2.1]
  omega

end
end Boltzmann.Molecule.MoleculeData
