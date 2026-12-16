module

public import Boltzmann.Molecule.Cutting.Section15GrowthExecutionInitial

/-!
# Original complete-molecule growth execution from the Figure 68 chain

Locked source context: arXiv:2408.07818v3, Proposition 15.1 case (1),
pages 185--186. This entry point starts at the actual original complete
molecule and constructs its initial incidence map. From the recorded
initial tree and Figure 68 chain it constructs the partner choices and
complete execution, proving global exact Two/Three/Four/A counts.

The result remains explicitly full-working-carrier and active-initial-case.
The two-sided cleanup is a legal existential alternative, not the printed
global-lowest algorithm's identity. No physical-goodness, subcase count,
or unrestricted original Proposition 15.1 conclusion is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

/-- Start the complete constructed sequence at the actual original
molecule, with no caller-supplied initial output or incidence map. -/
def section15GrowthExecution (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (full : data.incidence.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments)
    {h : data.incidence.BondOrientationWellFormed}
    {n m : data.incidence.Atom} {A : Finset data.incidence.Atom}
    {added : List data.incidence.Atom} (plan : data.incidence.Section15GrowthExecutionPlan h A)
    (growth : data.incidence.Section15OneBondGrowth h {n} added A)
    (w : data.incidence.Section15TransversalWitness A)
    (active : m ∈ data.incidence.section15XZero h A) :
    data.incidence.ToyCutMainResult (Finset.univ \ Finset.univ) :=
  plan.complete_actual wf.linePathWellFormed wf.parentAcyclic allC full
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts noTwo growth w active
    data wf data.incidence.toyCutInitialStateMap

/-- Global actual counts and exhausted original atom carrier. All shape
counts concern this exact actual sequence, including its terminal phase. -/
theorem section15GrowthExecution_spec (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (full : data.incidence.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments)
    {h : data.incidence.BondOrientationWellFormed}
    {n m : data.incidence.Atom} {A : Finset data.incidence.Atom}
    {added : List data.incidence.Atom} (plan : data.incidence.Section15GrowthExecutionPlan h A)
    (growth : data.incidence.Section15OneBondGrowth h {n} added A)
    (w : data.incidence.Section15TransversalWitness A)
    (active : m ∈ data.incidence.section15XZero h A) :
    let actual := data.section15GrowthExecution wf allC full noTwo plan growth w active
    Section15GrowthOutputProfile actual.outputs
      ((data.incidence.section15X h A).card - 1 + plan.twoCount)
      (added.length - 1 + plan.threeCount) 1 (1 + plan.activeCount) ∧
      actual.remainder.incidence.atomCount = 0 := by
  refine ⟨plan.complete_actual_profile wf.linePathWellFormed wf.parentAcyclic allC full
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts noTwo growth w active data wf
    data.incidence.toyCutInitialStateMap, ?_⟩
  simpa only [Finset.sdiff_self, Finset.card_empty] using data.incidence.toyCutMainResult_atomCount _
    (data.section15GrowthExecution wf allC full noTwo plan growth w active)

/-- The recorded graph chain constructs a complete actual execution with
one Four and exactly one A for every active source stage. The initial
partner and plan are produced, not supplied as count certificates. -/
theorem section15GrowthExecution_exists_from_chain (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (full : data.incidence.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments)
    {h : data.incidence.BondOrientationWellFormed}
    {n : data.incidence.Atom} {A : Finset data.incidence.Atom}
    {added : List data.incidence.Atom}
    {steps : List (Finset data.incidence.Atom × Finset data.incidence.Atom × List data.incidence.Atom)}
    (growth : data.incidence.Section15OneBondGrowth h {n} added A)
    (w : data.incidence.Section15TransversalWitness A)
    (activeSet : data.incidence.section15XZero h A ≠ ∅)
    (chain : data.incidence.Section15ClosureGrowth h A steps Finset.univ) :
    ∃ (m : data.incidence.Atom) (active : m ∈ data.incidence.section15XZero h A)
      (plan : data.incidence.Section15GrowthExecutionPlan h A),
      let actual := data.section15GrowthExecution wf allC full noTwo plan growth w active
      Section15GrowthOutputProfile actual.outputs
        ((data.incidence.section15X h A).card - 1 + plan.twoCount)
        (added.length - 1 + plan.threeCount) 1 steps.length ∧
        actual.remainder.incidence.atomCount = 0 := by
  obtain ⟨m, active⟩ := Finset.nonempty_iff_ne_empty.mpr activeSet
  have outside := ((data.incidence.mem_section15XZero h A m).mp active).1
  have notFull : A ≠ Finset.univ := fun equal => outside (equal.symm ▸ Finset.mem_univ m)
  obtain ⟨plan, count⟩ := chain.exists_executionPlan wf.atomsHaveTwoTopPorts
    wf.atomsHaveTwoBottomPorts rfl w
  rw [ite_eq_right notFull] at count
  have count' : 1 + plan.activeCount = steps.length := by omega
  refine ⟨m, active, plan, ?_⟩
  have result := data.section15GrowthExecution_spec wf allC full noTwo plan growth w active
  simpa only [count'] using result

end
end Boltzmann.Molecule.MoleculeData
