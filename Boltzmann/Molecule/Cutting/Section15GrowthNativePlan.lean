module

public import Boltzmann.Molecule.Cutting.Section15GrowthNativePhases

/-!
# Complete actual growth plan with one common-source native cut tree

Source: Proposition15.1 case(1), page186; cut order is Definition8.16.
The native tree is recursively constructed from the same paired, cleanup
and terminal executors. Each continuation consumes the preceding actual
remainder AND its exact reader. No phase or residual is discarded.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section
open Classical

theorem Section15GrowthNativeExecution.leaves_data {source : RawIncidence} {d : ℕ}
    {input : ToyCutReadOutput source d} {outputs : List MoleculeData} {remainder : MoleculeData}
    (native : Section15GrowthNativeExecution source d input outputs remainder) :
    native.tree.leaves.map Sigma.fst = outputs ++ [remainder] := by
  rw [native.leaves_eq, List.map_append, List.map_singleton, native.emitted_data]

namespace RawIncidence
variable {M : RawIncidence}

def Section15GrowthExecutionPlan.nativeActual
    {h : M.BondOrientationWellFormed}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (noTwo : M.NoTwoOvSegments) {A : Finset M.Atom}
    (plan : M.Section15GrowthExecutionPlan h A)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece (Finset.univ \ (M.section15X h A ∪ A))
      (Finset.univ \ (M.section15X h A ∪ A))).ToyCutIncidenceMap data.incidence)
    (source : RawIncidence) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    Section15GrowthNativeExecution source d ⟨data, reader⟩
      (plan.actual path acyclic allC full top bottom noTwo data wf stateMap).outputs
      (plan.actual path acyclic allC full top bottom noTwo data wf stateMap).remainder :=
  match plan with
  | .finish _ growth => growth.nativeSingleton allC data wf stateMap source d reader
  | .active _ growth w _ activation tail =>
      let paired := growth.paired_actual path acyclic allC full top bottom noTwo activation data wf stateMap
      let first := growth.nativePaired path acyclic allC full top bottom noTwo activation
        data wf stateMap source d reader
      let cleanup := M.section15ClosureCutAfterPartner h acyclic allC top bottom w activation
        paired.remainder paired.remainderWellFormed paired.stateMap
      let middle := M.section15GrowthNativeCleanup h acyclic allC top bottom w activation
        paired.remainder paired.remainderWellFormed paired.stateMap source d first.remainderReader
      let last := tail.nativeActual path acyclic allC full top bottom noTwo
        cleanup.remainder cleanup.remainderWellFormed cleanup.stateMap source d middle.remainderReader
      first.append (middle.append last)

def Section15GrowthExecutionPlan.nativeComplete
    {h : M.BondOrientationWellFormed}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (noTwo : M.NoTwoOvSegments) {n m : M.Atom} {A : Finset M.Atom} {added : List M.Atom}
    (plan : M.Section15GrowthExecutionPlan h A)
    (growth : M.Section15OneBondGrowth h {n} added A)
    (w : M.Section15TransversalWitness A) (active : m ∈ M.section15XZero h A)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece Finset.univ Finset.univ).ToyCutIncidenceMap data.incidence)
    (source : RawIncidence) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    Section15GrowthNativeExecution source d ⟨data, reader⟩
      (plan.complete_actual path acyclic allC full top bottom noTwo growth w active data wf stateMap).outputs
      (plan.complete_actual path acyclic allC full top bottom noTwo growth w active data wf stateMap).remainder :=
  let initial := growth.initial_actual path acyclic allC full top bottom noTwo active data wf stateMap
  let first := growth.nativeInitial path acyclic allC full top bottom noTwo active
    data wf stateMap source d reader
  let cleanup := M.section15ClosureCutAfterPartner h acyclic allC top bottom w active
    initial.remainder initial.remainderWellFormed initial.stateMap
  let middle := M.section15GrowthNativeCleanup h acyclic allC top bottom w active
    initial.remainder initial.remainderWellFormed initial.stateMap source d first.remainderReader
  let last := plan.nativeActual path acyclic allC full top bottom noTwo
    cleanup.remainder cleanup.remainderWellFormed cleanup.stateMap source d middle.remainderReader
  first.append (middle.append last)

end RawIncidence

namespace MoleculeData
open RawIncidence

/-- Attach the literal full native tree to the unchanged original complete
growth execution. Its starting reader is exactly the identity. -/
def section15GrowthNativeExecution (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (full : data.incidence.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments)
    {h : data.incidence.BondOrientationWellFormed}
    {n m : data.incidence.Atom} {A : Finset data.incidence.Atom}
    {added : List data.incidence.Atom} (plan : data.incidence.Section15GrowthExecutionPlan h A)
    (growth : data.incidence.Section15OneBondGrowth h {n} added A)
    (w : data.incidence.Section15TransversalWitness A)
    (active : m ∈ data.incidence.section15XZero h A) (d : ℕ) :
    Section15GrowthNativeExecution data.incidence d ⟨data, id⟩
      (data.section15GrowthExecution wf allC full noTwo plan growth w active).outputs
      (data.section15GrowthExecution wf allC full noTwo plan growth w active).remainder :=
  plan.nativeComplete wf.linePathWellFormed wf.parentAcyclic allC full
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts noTwo growth w active
    data wf data.incidence.toyCutInitialStateMap data.incidence d id

end MoleculeData
end
end Boltzmann.Molecule
