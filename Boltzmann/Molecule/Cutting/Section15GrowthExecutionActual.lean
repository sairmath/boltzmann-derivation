module

public import Boltzmann.Molecule.Cutting.Section15GrowthExecutionPlan

/-!
# The literal actual growth/cleanup execution

Locked source context: arXiv:2408.07818v3, Proposition 15.1 case (1),
pages 185--186. Every phase executes existing actual original-state cuts.
The next phase consumes the preceding actual remainder and incidence map;
there is no surrogate molecule or restart on a newly free working carrier.
The qualified two-sided cleanup order remains explicit in the plan.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

/-- Existing paired growth replay, transported only along its proved
exact original survivor equation. The output list is unchanged. -/
def Section15OneBondGrowth.paired_actual
    {h : M.BondOrientationWellFormed}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (noTwo : M.NoTwoOvSegments) {A B : Finset M.Atom} {added : List M.Atom}
    (growth : M.Section15OneBondGrowth h (M.section15X h A ∪ A) added B)
    {m : M.Atom} (active : m ∈ M.section15XZero h B)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece (Finset.univ \ (M.section15X h A ∪ A))
      (Finset.univ \ (M.section15X h A ∪ A))).ToyCutIncidenceMap data.incidence) :
    M.ToyCutMainResult (Finset.univ \ insert m B) :=
  growth.cutPhase_exact_remaining path acyclic allC full top bottom noTwo active ▸
    M.section15GrowthCutPhase_actual allC m (Finset.univ \ (M.section15X h A ∪ A))
      added data wf stateMap

private theorem result_transport_outputs {S T : Finset M.Atom}
    (h : S = T) (result : M.ToyCutMainResult S) :
    (h ▸ result).outputs = result.outputs := by subst T; rfl

theorem Section15OneBondGrowth.paired_actual_outputs
    {h : M.BondOrientationWellFormed}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (noTwo : M.NoTwoOvSegments) {A B : Finset M.Atom} {added : List M.Atom}
    (growth : M.Section15OneBondGrowth h (M.section15X h A ∪ A) added B)
    {m : M.Atom} (active : m ∈ M.section15XZero h B)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece (Finset.univ \ (M.section15X h A ∪ A))
      (Finset.univ \ (M.section15X h A ∪ A))).ToyCutIncidenceMap data.incidence) :
    (growth.paired_actual path acyclic allC full top bottom noTwo active data wf stateMap).outputs =
      (M.section15GrowthCutPhase_actual allC m (Finset.univ \ (M.section15X h A ∪ A))
        added data wf stateMap).outputs := by
  unfold paired_actual
  rw [result_transport_outputs]

/-- Complete actual plan execution, with the same original-carrier map
threaded through every paired growth, singleton closure and terminal cut. -/
def Section15GrowthExecutionPlan.actual
    {h : M.BondOrientationWellFormed}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (noTwo : M.NoTwoOvSegments) {A : Finset M.Atom}
    (plan : M.Section15GrowthExecutionPlan h A)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece (Finset.univ \ (M.section15X h A ∪ A))
      (Finset.univ \ (M.section15X h A ∪ A))).ToyCutIncidenceMap data.incidence) :
    M.ToyCutMainResult (Finset.univ \ Finset.univ) :=
  match plan with
  | .finish _ growth => growth.singleton_actual allC data wf stateMap
  | .active _ growth w m activation tail =>
      let paired := growth.paired_actual path acyclic allC full top bottom noTwo activation
        data wf stateMap
      let cleanup := M.section15ClosureCutAfterPartner h acyclic allC top bottom w activation
        paired.remainder paired.remainderWellFormed paired.stateMap
      let later := tail.actual path acyclic allC full top bottom noTwo
        cleanup.remainder cleanup.remainderWellFormed cleanup.stateMap
      { outputs := paired.outputs ++ (cleanup.outputs ++ later.outputs)
        remainder := later.remainder
        outputsWellFormed := by
          intro output member
          rcases List.mem_append.mp member with first | afterFirst
          · exact paired.outputsWellFormed output first
          rcases List.mem_append.mp afterFirst with middle | last
          · exact cleanup.outputsWellFormed output middle
          · exact later.outputsWellFormed output last
        remainderWellFormed := later.remainderWellFormed
        stateMap := later.stateMap }

/-- The actual complete plan exhausts exactly the original atom carrier. -/
theorem Section15GrowthExecutionPlan.actual_remainder_atomCount
    {h : M.BondOrientationWellFormed}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (noTwo : M.NoTwoOvSegments) {A : Finset M.Atom}
    (plan : M.Section15GrowthExecutionPlan h A)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece (Finset.univ \ (M.section15X h A ∪ A))
      (Finset.univ \ (M.section15X h A ∪ A))).ToyCutIncidenceMap data.incidence) :
    (plan.actual path acyclic allC full top bottom noTwo data wf stateMap).remainder.incidence.atomCount = 0 := by
  simpa only [Finset.sdiff_self, Finset.card_empty] using M.toyCutMainResult_atomCount _
    (plan.actual path acyclic allC full top bottom noTwo data wf stateMap)

end
end Boltzmann.Molecule.RawIncidence
