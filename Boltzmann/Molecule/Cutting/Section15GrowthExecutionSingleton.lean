module

public import Boltzmann.Molecule.Cutting.Section15ClosureCutAfterPartner

/-!
# The singleton terminal growth phase

Locked source context: arXiv:2408.07818v3, Proposition 15.1, pages
185--186. When the recorded extension reaches the entire molecule there
is no exterior activation partner. Every one-bond insertion is therefore
cut singly. Its degree-three property and actual complete output type are
proved from the full original carrier and the genuine unique prefix bond.
This adapter does not assume an exterior atom outside the terminal base.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

/-- Exact survivors for the singleton replay of the recorded insertion list. -/
theorem Section15OneBondGrowth.singleton_remaining_fold
    {h : M.BondOrientationWellFormed} {C B : Finset M.Atom} {added : List M.Atom}
    (growth : M.Section15OneBondGrowth h C added B) :
    (added.map (ToyMainAction.upperSingle (M := M))).foldl
      (fun S op => S \ op.atoms) (Finset.univ \ C) = Finset.univ \ B := by
  induction growth with
  | nil => rfl
  | @cons C B rest n fresh bond attached unique transversal tail ih =>
      have next : (Finset.univ \ C) \ ({n} : Finset M.Atom) = Finset.univ \ insert n C := by
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton,
          Finset.mem_insert]
        tauto
      simpa only [List.map_cons, List.foldl_cons, ToyMainAction.atoms, next] using ih

/-- Actual singleton replay on the unchanged recorded original carriers. -/
def Section15OneBondGrowth.singleton_actual
    {h : M.BondOrientationWellFormed} (allC : M.IsCMolecule)
    {C B : Finset M.Atom} {added : List M.Atom}
    (growth : M.Section15OneBondGrowth h C added B)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece (Finset.univ \ C) (Finset.univ \ C)).ToyCutIncidenceMap
      data.incidence) : M.ToyCutMainResult (Finset.univ \ B) :=
  growth.singleton_remaining_fold ▸ M.toyCutMainActions allC (Finset.univ \ C) data wf stateMap
    (added.map (ToyMainAction.upperSingle (M := M)))

/-- Each actual singleton output is a three-molecule, including a terminal
extension with final base equal to the whole original atom carrier. -/
theorem Section15OneBondGrowth.singleton_output_threes
    {h : M.BondOrientationWellFormed}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (noTwo : M.NoTwoOvSegments) {C B : Finset M.Atom} {added : List M.Atom}
    (growth : M.Section15OneBondGrowth h C added B)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece (Finset.univ \ C) (Finset.univ \ C)).ToyCutIncidenceMap
      data.incidence) :
    let outputs := (M.toyCutMainActions allC (Finset.univ \ C) data wf stateMap
      (added.map (ToyMainAction.upperSingle (M := M)))).outputs
    outputs.length = added.length ∧ ∀ output ∈ outputs,
      output.incidence.PieceIsThree Finset.univ Finset.univ := by
  induction growth generalizing data with
  | nil =>
      dsimp only
      rw [List.map_nil, toyCutMainActions]
      simp
  | @cons C B rest n fresh bond attached unique transversal tail ih =>
      have inS : n ∈ Finset.univ \ C := by simp [fresh]
      have degree := M.section15GrowthCut_degree_eq_three h path acyclic allC full top bottom
        noTwo fresh bond attached unique
      have source := M.pieceIsThree_of_degreeIn_eq_three path
        (M.isRegular_of_isCMolecule allC) degree
      have head := (M.section15GrowthCut_actual_free_three (Finset.univ \ C) stateMap path allC wf
        {n} (Finset.singleton_subset_iff.mpr inS)).mpr source
      have nextCarrier : (Finset.univ \ C) \ ({n} : Finset M.Atom) = Finset.univ \ insert n C := by
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton,
          Finset.mem_insert]
        tauto
      rw [← nextCarrier] at ih
      let selected := M.toyCutStateSelection (Finset.univ \ C) stateMap {n}
      have later := ih (data.toyCutMacroExecution wf selected []).2
        (data.toyCutMacroExecution_wellFormed wf selected []).2
        (M.toyCutStateTransition (Finset.univ \ C) stateMap allC wf {n})
      dsimp only
      rw [List.map_cons, toyCutMainActions, dite_eq_right (by simp [ToyMainAction.atoms])]
      simp only [ToyMainAction.refinement, ToyMainAction.atoms, List.dropLast_singleton,
        List.map_nil, MoleculeData.toyCutMacroExecution_nil, List.singleton_append,
        List.length_cons]
      refine ⟨congrArg Nat.succ later.1, ?_⟩
      intro output member
      rcases List.mem_cons.mp member with rfl | member
      · exact head
      · exact later.2 output member

private theorem result_transport_outputs {S T : Finset M.Atom}
    (h : S = T) (result : M.ToyCutMainResult S) :
    (h ▸ result).outputs = result.outputs := by subst T; rfl

/-- Named singleton replay: exact output length and actual three-types. -/
theorem Section15OneBondGrowth.singleton_actual_threes
    {h : M.BondOrientationWellFormed}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (noTwo : M.NoTwoOvSegments) {C B : Finset M.Atom} {added : List M.Atom}
    (growth : M.Section15OneBondGrowth h C added B)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece (Finset.univ \ C) (Finset.univ \ C)).ToyCutIncidenceMap
      data.incidence) :
    (growth.singleton_actual allC data wf stateMap).outputs.length = added.length ∧
      ∀ output ∈ (growth.singleton_actual allC data wf stateMap).outputs,
        output.incidence.PieceIsThree Finset.univ Finset.univ := by
  unfold singleton_actual
  rw [result_transport_outputs]
  exact growth.singleton_output_threes path acyclic allC full top bottom noTwo data wf stateMap

end
end Boltzmann.Molecule.RawIncidence
