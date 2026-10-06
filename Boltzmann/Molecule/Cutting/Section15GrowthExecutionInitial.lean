module

public import Boltzmann.Molecule.Cutting.Section15GrowthExecutionCounts
public import Boltzmann.Molecule.Cutting.Section15GrowthExecutionCountsInitial

/-!
# Complete actual cutting sequence including the initial tree

Locked source context: arXiv:2408.07818v3, Proposition 15.1 case (1),
pages 185--186. The actual original initial replay is followed by qualified
two-sided closure cleanup and the complete actual growth plan. No phase
restarts from an unrelated molecule or assumes output counts. This is an
order-qualified existential cutting construction, not physical goodness
and not identity with the printed global-lowest cleanup instruction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

/-- The existing actual initial phase with its proved exact survivor index. -/
def Section15OneBondGrowth.initial_actual
    {h : M.BondOrientationWellFormed}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (noTwo : M.NoTwoOvSegments) {n m : M.Atom} {A : Finset M.Atom} {added : List M.Atom}
    (growth : M.Section15OneBondGrowth h {n} added A) (active : m ∈ M.section15XZero h A)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece Finset.univ Finset.univ).ToyCutIncidenceMap data.incidence) :
    M.ToyCutMainResult (Finset.univ \ insert m A) :=
  growth.initialCut_exact_remaining path acyclic allC full top bottom noTwo active ▸
    M.section15GrowthCutPhase_actual allC m Finset.univ (n :: added) data wf stateMap

private theorem result_transport_outputs {S T : Finset M.Atom}
    (h : S = T) (result : M.ToyCutMainResult S) :
    (h ▸ result).outputs = result.outputs := by subst T; rfl

/-- The complete original-carrier actual execution, including the initial
tree. All well-formedness and state maps are produced by those same cuts. -/
def Section15GrowthExecutionPlan.complete_actual
    {h : M.BondOrientationWellFormed}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (noTwo : M.NoTwoOvSegments) {n m : M.Atom} {A : Finset M.Atom} {added : List M.Atom}
    (plan : M.Section15GrowthExecutionPlan h A)
    (growth : M.Section15OneBondGrowth h {n} added A)
    (w : M.Section15TransversalWitness A) (active : m ∈ M.section15XZero h A)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece Finset.univ Finset.univ).ToyCutIncidenceMap data.incidence) :
    M.ToyCutMainResult (Finset.univ \ Finset.univ) :=
  let first := growth.initial_actual path acyclic allC full top bottom noTwo active data wf stateMap
  let cleanup := M.section15ClosureCutAfterPartner h acyclic allC top bottom w active
    first.remainder first.remainderWellFormed first.stateMap
  let later := plan.actual path acyclic allC full top bottom noTwo
    cleanup.remainder cleanup.remainderWellFormed cleanup.stateMap
  { outputs := first.outputs ++ (cleanup.outputs ++ later.outputs)
    remainder := later.remainder
    outputsWellFormed := by
      intro output member
      rcases List.mem_append.mp member with initial | rest
      · exact first.outputsWellFormed output initial
      rcases List.mem_append.mp rest with middle | last
      · exact cleanup.outputsWellFormed output middle
      · exact later.outputsWellFormed output last
    remainderWellFormed := later.remainderWellFormed
    stateMap := later.stateMap }

/-- Exact global actual shape counts, with one Four and one A per active
stage, for this same constructed complete order-qualified execution. -/
theorem Section15GrowthExecutionPlan.complete_actual_profile
    {h : M.BondOrientationWellFormed}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (noTwo : M.NoTwoOvSegments) {n m : M.Atom} {A : Finset M.Atom} {added : List M.Atom}
    (plan : M.Section15GrowthExecutionPlan h A)
    (growth : M.Section15OneBondGrowth h {n} added A)
    (w : M.Section15TransversalWitness A) (active : m ∈ M.section15XZero h A)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece Finset.univ Finset.univ).ToyCutIncidenceMap data.incidence) :
    Section15GrowthOutputProfile
      (plan.complete_actual path acyclic allC full top bottom noTwo growth w active data wf stateMap).outputs
      ((M.section15X h A).card - 1 + plan.twoCount)
      (added.length - 1 + plan.threeCount) 1 (1 + plan.activeCount) := by
  let first := growth.initial_actual path acyclic allC full top bottom noTwo active data wf stateMap
  let cleanup := M.section15ClosureCutAfterPartner h acyclic allC top bottom w active
    first.remainder first.remainderWellFormed first.stateMap
  have firstProfile : Section15GrowthOutputProfile first.outputs 0 (added.length - 1) 1 1 := by
    dsimp only [first, Section15OneBondGrowth.initial_actual]
    rw [result_transport_outputs]
    exact growth.initialCut_actual_profile path acyclic allC full top bottom noTwo w active
      data wf stateMap
  have middleShapes := M.section15ClosureCutAfterPartner_spec h path acyclic allC full top bottom
    w active first.remainder first.remainderWellFormed first.stateMap
  have middle : Section15GrowthOutputProfile cleanup.outputs ((M.section15X h A).card - 1) 0 0 0 :=
    section15Growth_profile_of_twos _ _ middleShapes.1
      (fun output member => (middleShapes.2.2.1 output member).1)
  have last := plan.actual_profile path acyclic allC full top bottom noTwo
    cleanup.remainder cleanup.remainderWellFormed cleanup.stateMap
  have combined := firstProfile.append (middle.append last)
  simpa only [Section15GrowthExecutionPlan.complete_actual, Nat.zero_add, Nat.add_zero] using combined

end
end Boltzmann.Molecule.RawIncidence
