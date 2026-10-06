module

public import Boltzmann.Molecule.Cutting.Section15GrowthOriginalTraceSingleton
public import Boltzmann.Molecule.Cutting.Section15GrowthExecutionComplete

/-!
# Original trace extracted from the same complete growth plan

Source: Proposition 15.1 case (1), page 186. Every recursive continuation
uses the actual preceding remainder and original-state incidence map.
The resulting chronological records start at the whole original carrier
and end at the empty set. Their shape relation is positionwise with the
unchanged baseline complete execution; no arbitrary trace is requested.
The qualified two-sided cleanup order is retained explicitly.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

def Section15GrowthExecutionPlan.originalActual
    {h : M.BondOrientationWellFormed}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (noTwo : M.NoTwoOvSegments) {A : Finset M.Atom}
    (plan : M.Section15GrowthExecutionPlan h A)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece (Finset.univ \ (M.section15X h A ∪ A))
      (Finset.univ \ (M.section15X h A ∪ A))).ToyCutIncidenceMap data.incidence) :
    M.Section15GrowthOriginalExtraction (Finset.univ \ (M.section15X h A ∪ A))
      (Finset.univ \ Finset.univ)
      (plan.actual path acyclic allC full top bottom noTwo data wf stateMap).outputs :=
  match plan with
  | .finish _ growth => growth.originalSingleton path allC data wf stateMap
  | .active _ growth w _ activation tail =>
      let paired := growth.paired_actual path acyclic allC full top bottom noTwo activation data wf stateMap
      let first := growth.originalPaired path acyclic allC full top bottom noTwo activation
        data wf stateMap
      let cleanup := M.section15ClosureCutAfterPartner h acyclic allC top bottom w activation
        paired.remainder paired.remainderWellFormed paired.stateMap
      let middle := M.section15GrowthOriginalCleanup h path acyclic allC top bottom w activation
        paired.remainder paired.remainderWellFormed paired.stateMap
      let last := tail.originalActual path acyclic allC full top bottom noTwo
        cleanup.remainder cleanup.remainderWellFormed cleanup.stateMap
      first.append (middle.append last)

def Section15GrowthExecutionPlan.originalComplete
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
    M.Section15GrowthOriginalExtraction Finset.univ (Finset.univ \ Finset.univ)
      (plan.complete_actual path acyclic allC full top bottom noTwo growth w active data wf stateMap).outputs :=
  let initial := growth.initial_actual path acyclic allC full top bottom noTwo active data wf stateMap
  let first := growth.originalInitial path acyclic allC full top bottom noTwo active data wf stateMap
  let cleanup := M.section15ClosureCutAfterPartner h acyclic allC top bottom w active
    initial.remainder initial.remainderWellFormed initial.stateMap
  let middle := M.section15GrowthOriginalCleanup h path acyclic allC top bottom w active
    initial.remainder initial.remainderWellFormed initial.stateMap
  let last := plan.originalActual path acyclic allC full top bottom noTwo
    cleanup.remainder cleanup.remainderWellFormed cleanup.stateMap
  first.append (middle.append last)

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

/-- Exact original full-state records of the same complete actual plan. -/
def section15GrowthOriginalExtraction (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (full : data.incidence.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments)
    {h : data.incidence.BondOrientationWellFormed}
    {n m : data.incidence.Atom} {A : Finset data.incidence.Atom}
    {added : List data.incidence.Atom} (plan : data.incidence.Section15GrowthExecutionPlan h A)
    (growth : data.incidence.Section15OneBondGrowth h {n} added A)
    (w : data.incidence.Section15TransversalWitness A)
    (active : m ∈ data.incidence.section15XZero h A) :
    data.incidence.Section15GrowthOriginalExtraction Finset.univ ∅
      (data.section15GrowthExecution wf allC full noTwo plan growth w active).outputs := by
  exact Finset.sdiff_self (Finset.univ : Finset data.incidence.Atom) ▸
    plan.originalComplete wf.linePathWellFormed wf.parentAcyclic allC full
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts noTwo growth w active
      data wf data.incidence.toyCutInitialStateMap

end
end Boltzmann.Molecule.MoleculeData
