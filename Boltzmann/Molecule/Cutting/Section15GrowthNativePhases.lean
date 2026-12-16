module

public import Boltzmann.Molecule.Cutting.Section15GrowthNativeCore

/-!
# Literal native trees for every original growth phase

Source: Proposition15.1 case(1), page186, and Definition8.16 cut order.
Each constructor below attaches readers and a real cut tree to the SAME
existing phase result. Only proved original-survivor equalities are used
for transport. In particular cleanup does not recut the whole carrier or
substitute a free surrogate molecule. Every saved final fixed leaf remains.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

def section15GrowthNativePhase (M : RawIncidence) (allC : M.IsCMolecule)
    (m : M.Atom) (S : Finset M.Atom) (added : List M.Atom)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (source : RawIncidence) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    Section15GrowthNativeExecution source d ⟨data, reader⟩
      (M.section15GrowthCutPhase_actual allC m S added data wf stateMap).outputs
      (M.section15GrowthCutPhase_actual allC m S added data wf stateMap).remainder :=
  section15GrowthNativeTransport (M.section15GrowthCutPhase_remaining_fold m S added) _
    (M.section15GrowthNativeMain allC S data wf stateMap
      ((M.section15GrowthCutPhase m S added).1.map Prod.snd) source d reader)

def Section15OneBondGrowth.nativePaired
    {h : M.BondOrientationWellFormed}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (noTwo : M.NoTwoOvSegments) {A B : Finset M.Atom} {added : List M.Atom}
    (growth : M.Section15OneBondGrowth h (M.section15X h A ∪ A) added B)
    {m : M.Atom} (active : m ∈ M.section15XZero h B)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece (Finset.univ \ (M.section15X h A ∪ A))
      (Finset.univ \ (M.section15X h A ∪ A))).ToyCutIncidenceMap data.incidence)
    (source : RawIncidence) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    Section15GrowthNativeExecution source d ⟨data, reader⟩
      (growth.paired_actual path acyclic allC full top bottom noTwo active data wf stateMap).outputs
      (growth.paired_actual path acyclic allC full top bottom noTwo active data wf stateMap).remainder :=
  section15GrowthNativeTransport
    (growth.cutPhase_exact_remaining path acyclic allC full top bottom noTwo active) _
    (M.section15GrowthNativePhase allC m (Finset.univ \ (M.section15X h A ∪ A))
      added data wf stateMap source d reader)

def Section15OneBondGrowth.nativeInitial
    {h : M.BondOrientationWellFormed}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (noTwo : M.NoTwoOvSegments) {n m : M.Atom} {A : Finset M.Atom} {added : List M.Atom}
    (growth : M.Section15OneBondGrowth h {n} added A) (active : m ∈ M.section15XZero h A)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece Finset.univ Finset.univ).ToyCutIncidenceMap data.incidence)
    (source : RawIncidence) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    Section15GrowthNativeExecution source d ⟨data, reader⟩
      (growth.initial_actual path acyclic allC full top bottom noTwo active data wf stateMap).outputs
      (growth.initial_actual path acyclic allC full top bottom noTwo active data wf stateMap).remainder :=
  section15GrowthNativeTransport
    (growth.initialCut_exact_remaining path acyclic allC full top bottom noTwo active) _
    (M.section15GrowthNativePhase allC m Finset.univ (n :: added) data wf stateMap source d reader)

def Section15OneBondGrowth.nativeSingleton
    {h : M.BondOrientationWellFormed} (allC : M.IsCMolecule)
    {C B : Finset M.Atom} {added : List M.Atom}
    (growth : M.Section15OneBondGrowth h C added B)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece (Finset.univ \ C) (Finset.univ \ C)).ToyCutIncidenceMap
      data.incidence)
    (source : RawIncidence) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    Section15GrowthNativeExecution source d ⟨data, reader⟩
      (growth.singleton_actual allC data wf stateMap).outputs
      (growth.singleton_actual allC data wf stateMap).remainder :=
  section15GrowthNativeTransport growth.singleton_remaining_fold _
    (M.section15GrowthNativeMain allC (Finset.univ \ C) data wf stateMap
      (added.map (ToyMainAction.upperSingle (M := M))) source d reader)

def Section15ClosureCutRun.nativeActual {h : M.BondOrientationWellFormed}
    (allC : M.IsCMolecule) {A C D : Finset M.Atom} {order : List M.Atom}
    (run : M.Section15ClosureCutRun h A C order D)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece (Finset.univ \ C) (Finset.univ \ C)).ToyCutIncidenceMap
      data.incidence)
    (source : RawIncidence) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    Section15GrowthNativeExecution source d ⟨data, reader⟩
      (run.actual allC data wf stateMap).outputs (run.actual allC data wf stateMap).remainder :=
  section15GrowthNativeTransport run.remaining_fold _
    (M.section15GrowthNativeMain allC (Finset.univ \ C) data wf stateMap
      (order.map (ToyMainAction.upperSingle (M := M))) source d reader)

def section15GrowthNativeCleanup (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {A : Finset M.Atom} (w : M.Section15TransversalWitness A)
    {m : M.Atom} (active : m ∈ M.section15XZero h A)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece (Finset.univ \ insert m A)
      (Finset.univ \ insert m A)).ToyCutIncidenceMap data.incidence)
    (source : RawIncidence) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    Section15GrowthNativeExecution source d ⟨data, reader⟩
      (M.section15ClosureCutAfterPartner h acyclic allC top bottom w active data wf stateMap).outputs
      (M.section15ClosureCutAfterPartner h acyclic allC top bottom w active data wf stateMap).remainder :=
  (M.section15ClosureCutAfterPartnerOrder_spec h acyclic top bottom w active).nativeActual
    allC data wf stateMap source d reader

end
end Boltzmann.Molecule.RawIncidence
