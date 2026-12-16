module

public import Boltzmann.Molecule.Cutting.Section15GrowthNativePositions
public import Boltzmann.Molecule.Cutting.Section15FinalGrowthCasesSelectionGrowth

/-!
# Exact actual native A-position and Bad counts for the growth execution

Source: Proposition15.1 case(1), page186; Bad is the independent native
Definition9.4 predicate. Counts are on actual component positions of the
constructed complete tree, including its proved component-empty last leaf.
The A-position count is a SHAPE count and is deliberately not renamed Good.
All conclusions retain full original carrier, original native connectedness
and structural NoTwo. No generic final score or tree is supplied as an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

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
  (active : m ∈ data.incidence.section15XZero h A) (d : ℕ)
  (native : Subsingleton data.incidence.MoleculeComponent)

theorem section15GrowthQualifiedNative_exact_counts :
    let inventory := data.section15GrowthQualifiedNativeInventory wf allC full noTwo
      plan growth w active d native
    section15GrowthNativeShapeCount inventory
        (fun M => M.PieceIsThirtyThreeA Finset.univ Finset.univ) = 1 + plan.activeCount ∧
      section15QualifiedNativeBadCount inventory = 1 := by
  let inventory := data.section15GrowthQualifiedNativeInventory wf allC full noTwo
    plan growth w active d native
  let actual := data.section15GrowthExecution wf allC full noTwo plan growth w active
  have profile := (data.section15GrowthExecution_spec wf allC full noTwo plan growth w active).1
  have exhausted := (data.section15GrowthExecution_spec wf allC full noTwo plan growth w active).2
  have invariant := data.section15GrowthNativeOutputs_invariants wf allC full noTwo plan growth w active d native
  have count (shape : RawIncidence → Prop)
      (positive : ∀ M, shape M → 0 < M.atomCount)
      (terminal : ¬ shape actual.remainder.incidence) :
      section15GrowthNativeShapeCount inventory shape = section15ActualOutputCount shape actual.outputs := by
    rw [section15GrowthNativeShapeCount_eq_filter inventory shape (fun output member holds =>
      inventory.native_of_positive_atoms output member (invariant output member).1
        (positive output.1.1.incidence holds))]
    change ((data.section15GrowthNativeOutputs wf allC full noTwo plan growth w active d).map
      (fun output => output.1.1) |>.filter (fun output => decide (shape output.incidence))).length = _
    rw [data.section15GrowthNativeOutputs_data]
    simp only [List.filter_append, List.length_append, List.filter_singleton]
    dsimp only [actual] at terminal ⊢
    simp [terminal, section15ActualOutputCount]
  have positiveA (M : RawIncidence) (shape : M.PieceIsThirtyThreeA Finset.univ Finset.univ) :
      0 < M.atomCount := by
    have card := M.card_eq_two_of_pieceIsThirtyThree shape.1
    simpa only [Finset.card_univ, Identity.card] using (show 0 < (Finset.univ : Finset M.Atom).card by omega)
  have positiveFour (M : RawIncidence) (shape : M.PieceIsFour Finset.univ Finset.univ) :
      0 < M.atomCount := by
    have card := M.card_eq_one_of_pieceIsFour shape
    simpa only [Finset.card_univ, Identity.card] using (show 0 < (Finset.univ : Finset M.Atom).card by omega)
  have noA : ¬ actual.remainder.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ := by
    intro shape
    have positive := positiveA _ shape
    change actual.remainder.incidence.atomCount = 0 at exhausted
    omega
  have noFour : ¬ actual.remainder.incidence.PieceIsFour Finset.univ Finset.univ := by
    intro shape
    have positive := positiveFour _ shape
    change actual.remainder.incidence.atomCount = 0 at exhausted
    omega
  have pairCount := (count _ positiveA noA).trans profile.2.2.2.1
  have fourCount := (count _ positiveFour noFour).trans profile.2.2.1
  have bad := section15GrowthNativeBadCount_eq_four inventory
    (fun output member => (invariant output member).2.2.2)
  exact ⟨pairCount, bad.trans fourCount⟩

/-- The source long chain constructs the native inventory and its exact
native Bad count. Its A count is not yet a physical-good lower bound. -/
theorem section15GrowthQualifiedNative_exists_long
    {steps : List (Finset data.incidence.Atom × Finset data.incidence.Atom × List data.incidence.Atom)}
    (chain : data.incidence.Section15ClosureGrowth h A steps Finset.univ)
    (dimension : 2 ≤ d) (long : section15FinalD d ≤ steps.length) :
    ∃ (m : data.incidence.Atom) (activation : m ∈ data.incidence.section15XZero h A)
      (chosen : data.incidence.Section15GrowthExecutionPlan h A),
      let inventory := data.section15GrowthQualifiedNativeInventory wf allC full noTwo
        chosen growth w activation d native
      section15FinalD d ≤ section15GrowthNativeShapeCount inventory
        (fun M => M.PieceIsThirtyThreeA Finset.univ Finset.univ) ∧
      section15QualifiedNativeBadCount inventory = 1 := by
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
  have counts := data.section15GrowthQualifiedNative_exact_counts wf allC full noTwo
    chosen growth w activation d native
  refine ⟨m, activation, chosen, ?_, counts.2⟩
  rw [counts.1]
  omega

end
end Boltzmann.Molecule.MoleculeData
