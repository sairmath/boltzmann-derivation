module

public import Boltzmann.Molecule.Cutting.Section15InitialCut

/-!
# Actual initial-tree cutting outputs and exact counts

Locked source: arXiv:2408.07818v3, Proposition 15.1 case (1), pages
185--186. The same literal executor cuts the initial lowest atom and then
the recorded growth list. The initial full-state cut is a {4}; singleton
saturation reduces the remainder to the already proved growth phase.
Actual whole-output shape counts are one {4} and one {33A} in the active
case. No physical-goodness, X-cleanup, or global subcase count is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

/-- Positionwise actual-output correspondence for the source initial tree
order, including its genuinely first singleton {4}. -/
theorem Section15OneBondGrowth.initialCut_actual_output_shapes
    {orientation : M.BondOrientationWellFormed}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {n m : M.Atom} {A : Finset M.Atom} {added : List M.Atom}
    (growth : M.Section15OneBondGrowth orientation {n} added A)
    (active : m ∈ M.section15XZero orientation A)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece Finset.univ Finset.univ).ToyCutIncidenceMap data.incidence) :
    List.Forall₂ (fun output entry =>
      M.Section15TransOutputShapes output entry.1 entry.2.atoms)
      (M.section15GrowthCutPhase_actual allC m Finset.univ (n :: added) data wf stateMap).outputs
      (M.section15GrowthCutPhase m Finset.univ (n :: added)).1 := by
  have outside := ((M.mem_section15XZero orientation A m).mp active).1
  have removed : Disjoint (Finset.univ \ {n}) ({n} : Finset M.Atom) :=
    Finset.disjoint_left.mpr (fun _ member old => (Finset.mem_sdiff.mp member).2 old)
  have tail := growth.cutPhase_valid_no_four path acyclic allC top bottom outside removed
    (Finset.sdiff_subset_sdiff_left _ (Finset.subset_univ _))
  apply M.section15GrowthCutPhase_actual_output_shapes path allC m Finset.univ (n :: added)
  intro entry member
  rw [M.section15InitialCut_trace_eq path acyclic full top bottom] at member
  rcases List.mem_cons.mp member with rfl | later
  · exact Finset.subset_univ _
  · exact (tail entry later).2.1

/-- Exactly one actual {4} and one actual {33A} arise in the active
initial-tree phase. Both counts use the same complete-molecule replay. -/
theorem Section15OneBondGrowth.initialCut_actual_exact_counts
    {orientation : M.BondOrientationWellFormed}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (noTwo : M.NoTwoOvSegments) {n m : M.Atom} {A : Finset M.Atom} {added : List M.Atom}
    (growth : M.Section15OneBondGrowth orientation {n} added A)
    (w : M.Section15TransversalWitness A)
    (active : m ∈ M.section15XZero orientation A)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece Finset.univ Finset.univ).ToyCutIncidenceMap data.incidence) :
    let outputs := (M.section15GrowthCutPhase_actual allC m Finset.univ (n :: added)
      data wf stateMap).outputs
    section15ActualOutputCount (fun N => N.PieceIsThirtyThreeA Finset.univ Finset.univ) outputs = 1 ∧
      section15ActualOutputCount (fun N => N.PieceIsFour Finset.univ Finset.univ) outputs = 1 := by
  have closed : M.section15X orientation {n} ∪ {n} = {n} := by
    rw [M.section15InitialCut_singleton_X_empty orientation allC noTwo n, Finset.empty_union]
  have saturated : M.Section15OneBondGrowth orientation
      (M.section15X orientation {n} ∪ {n}) added A := closed.symm ▸ growth
  let actualFirst := M.toyCutStateSelection Finset.univ stateMap {n}
  let nextData := (data.toyCutMacroExecution wf actualFirst []).2
  let nextWF := (data.toyCutMacroExecution_wellFormed wf actualFirst []).2
  let nextMap := M.toyCutStateTransition Finset.univ stateMap allC wf {n}
  have actualTailCounts := saturated.cutPhase_actual_exact_counts path acyclic allC full top bottom
    noTwo w active
  rw [closed] at actualTailCounts
  have tailCounts := actualTailCounts nextData nextWF nextMap
  have outside := ((M.mem_section15XZero orientation A m).mp active).1
  have removed : Disjoint (Finset.univ \ {n}) ({n} : Finset M.Atom) :=
    Finset.disjoint_left.mpr (fun _ member old => (Finset.mem_sdiff.mp member).2 old)
  have validTail := growth.cutPhase_valid_no_four path acyclic allC top bottom outside removed
    (Finset.sdiff_subset_sdiff_left _ (Finset.subset_univ _))
  have pairedTail := M.section15GrowthCutPhase_actual_output_shapes path allC m (Finset.univ \ {n}) added
    (fun entry member => (validTail entry member).2.1) nextData nextWF nextMap
  have tail33 := section15ActualOutputCount_eq_of_forall₂
    (fun N => N.PieceIsThirtyThreeA Finset.univ Finset.univ)
    (fun entry : Finset M.Atom × ToyMainAction M => M.PieceIsThirtyThreeA entry.1 entry.2.atoms)
    (pairedTail.imp (fun _ _ h => h.2.2.2.1))
  have tail4 := section15ActualOutputCount_eq_of_forall₂
    (fun N => N.PieceIsFour Finset.univ Finset.univ)
    (fun entry : Finset M.Atom × ToyMainAction M => M.PieceIsFour entry.1 entry.2.atoms)
    (pairedTail.imp (fun _ _ h => h.2.1))
  dsimp only at tailCounts ⊢
  rw [tail33, tail4] at tailCounts
  have paired := growth.initialCut_actual_output_shapes path acyclic allC full top bottom
    active data wf stateMap
  have whole33 := section15ActualOutputCount_eq_of_forall₂
    (fun N => N.PieceIsThirtyThreeA Finset.univ Finset.univ)
    (fun entry : Finset M.Atom × ToyMainAction M => M.PieceIsThirtyThreeA entry.1 entry.2.atoms)
    (paired.imp (fun _ _ h => h.2.2.2.1))
  have whole4 := section15ActualOutputCount_eq_of_forall₂
    (fun N => N.PieceIsFour Finset.univ Finset.univ)
    (fun entry : Finset M.Atom × ToyMainAction M => M.PieceIsFour entry.1 entry.2.atoms)
    (paired.imp (fun _ _ h => h.2.1))
  have firstNot33 : ¬ M.PieceIsThirtyThreeA Finset.univ {n} := by
    intro shape
    have card := M.card_eq_two_of_pieceIsThirtyThree shape.1
    simp only [Finset.card_singleton] at card
    omega
  have first4 := M.section15InitialCut_first_four path acyclic allC full top bottom n
  constructor
  · rw [whole33, M.section15InitialCut_trace_eq path acyclic full top bottom]
    rw [List.filter_cons_of_neg (by
      simpa only [ToyMainAction.atoms, decide_eq_true_eq] using firstNot33)]
    exact tailCounts.1
  · rw [whole4, M.section15InitialCut_trace_eq path acyclic full top bottom]
    rw [List.filter_cons_of_pos (by
      simpa only [ToyMainAction.atoms, decide_eq_true_eq] using first4)]
    change ((M.section15GrowthCutPhase m (Finset.univ \ {n}) added).1.filter
      (fun entry => M.PieceIsFour entry.1 entry.2.atoms)).length + 1 = 1
    rw [tailCounts.2]

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData

/-- Start the exact source initial order at the actual original complete
molecule, constructing its initial incidence map instead of requesting it. -/
noncomputable def section15InitialCut (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (n m : data.incidence.Atom) (added : List data.incidence.Atom) :
    data.incidence.ToyCutMainResult
      (data.incidence.section15GrowthCutPhase m Finset.univ (n :: added)).2 :=
  data.incidence.section15GrowthCutPhase_actual allC m Finset.univ (n :: added)
    data wf data.incidence.toyCutInitialStateMap

/-- The actual original initial-phase executor inherits the proved exact
counts, with no caller-supplied output or current-state correspondence. -/
theorem section15InitialCut_exact_counts (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (full : data.incidence.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments)
    (orientation : data.incidence.BondOrientationWellFormed)
    {n m : data.incidence.Atom} {A : Finset data.incidence.Atom} {added : List data.incidence.Atom}
    (growth : data.incidence.Section15OneBondGrowth orientation {n} added A)
    (w : data.incidence.Section15TransversalWitness A)
    (active : m ∈ data.incidence.section15XZero orientation A) :
    RawIncidence.section15ActualOutputCount
      (fun N => N.PieceIsThirtyThreeA Finset.univ Finset.univ)
      (data.section15InitialCut wf allC n m added).outputs = 1 ∧
    RawIncidence.section15ActualOutputCount (fun N => N.PieceIsFour Finset.univ Finset.univ)
      (data.section15InitialCut wf allC n m added).outputs = 1 := by
  exact growth.initialCut_actual_exact_counts wf.linePathWellFormed wf.parentAcyclic allC full
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts noTwo w active data wf
    data.incidence.toyCutInitialStateMap

end Boltzmann.Molecule.MoleculeData
