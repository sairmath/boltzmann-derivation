module

public import Boltzmann.Molecule.Cutting.Section15MaintrDnStepShapes
public import Boltzmann.Molecule.Cutting.Section15MaintrDnCoreShapes

/-!
# Forty-four exclusion on actual MAINTRDN local outputs

Source: arXiv:2408.07818v3, dual Proposition 15.10, pages 184--185.
The proof acts on the actual ORIGINAL macro executor. Unsplit branches
use original shape transport; a greedy triple's first actual inner free
output has one original atom, and its second actual fixed output is
thirty-three. Both original decoders and all ordered outputs are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

/-- The actual macro-first output of every source core step excludes
forty-four, including the original triple's free-then-fixed refinement. -/
theorem section15MaintrDnCoreStep_actual_noFortyFour
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed) {A S T : Finset M.Atom}
    (w : M.Section15TransversalWitness A) {op : ToyMainAction M.toyReverse}
    (step : M.toyReverse.Section15MaintrUpCoreStep (M.toyReverse_bondOrientation orientation) A S op T)
    (seedGone : Disjoint S (M.toyReverse.section15XPlusZero (M.toyReverse_bondOrientation orientation) A))
    (noTop : M.toyReverse.NoCTopFixedEndIn S
      (S ∩ M.toyReverse.section15XPlus (M.toyReverse_bondOrientation orientation) A))
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence) :
    ∀ output ∈ (data.toyCutMacroExecution wf (M.toyCutStateSelection S stateMap (M.section15UnreverseAction op).atoms)
      ((M.section15UnreverseAction op).refinement.dropLast.map (M.toyCutStateSelection S stateMap))).1,
      ¬ output.incidence.PieceIsFortyFour Finset.univ Finset.univ := by
  have shapes := section15MaintrDnCoreStep_original_refinement_shapes path acyclic allC noTwo
    top bottom orientation w step seedGone noTop
  have inside : (M.section15UnreverseAction op).atoms ⊆ S := by
    rw [M.section15UnreverseAction_atoms]
    exact step.atoms_subset.trans Finset.inter_subset_left
  have single (C : Finset M.Atom) (equal : (M.section15UnreverseAction op).atoms = C) (refined : (M.section15UnreverseAction op).refinement = [C]) :
      ∀ output ∈ (data.toyCutMacroExecution wf (M.toyCutStateSelection S stateMap (M.section15UnreverseAction op).atoms)
        ((M.section15UnreverseAction op).refinement.dropLast.map (M.toyCutStateSelection S stateMap))).1,
        ¬ output.incidence.PieceIsFortyFour Finset.univ Finset.univ := by
    have original := shapes (⟨S, ∅, ∅⟩, C) (by
      simp only [ToyMainAction.entries, refined, toyRefinementEntries, List.mem_cons,
        List.not_mem_nil, or_false])
    have transported := M.section15Trans_actual_free_shapes S stateMap path allC wf C (equal ▸ inside)
    simp only [equal, refined, List.dropLast_singleton, List.map_nil,
      MoleculeData.toyCutMacroExecution_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    exact fun four => M.section15MaintrCore_shapes_noFortyFour original (transported.2.2.2.2.mp four)
  cases op with
  | bookkeeping => cases step
  | upperSingle n => exact single {n} rfl rfl
  | upperPair n p => exact single {n,p} rfl rfl
  | upperSplitPair n p => cases step
  | lowerSingle n => exact single {n} rfl rfl
  | lowerGreedy greedy =>
      cases greedy with
      | pair r s => exact single {r,s} rfl rfl
      | triple r s t =>
          have paired := M.toyCutMainAction_shapes S stateMap path allC wf ∅ ∅
            (.lowerGreedy (.triple r s t)) inside step.refinement_pairwise
          let selected := M.toyCutStateSelection S stateMap {r,s,t}
          let first := M.toyCutStateSelection S stateMap {r}
          have smaller : first ⊆ selected := by
            intro a member
            apply (M.mem_toyCutStateSelection S stateMap _ a).mpr
            have original := (M.mem_toyCutStateSelection S stateMap _ a).mp member
            simp only [Finset.mem_singleton] at original
            simp only [original, Finset.mem_insert, Finset.mem_singleton, true_or]
          have rInside : {r} ⊆ S := (by simp : ({r} : Finset M.Atom) ⊆ {r,s,t}).trans inside
          have card := data.section15MaintrCore_inner_free_atomCount wf selected first smaller
          rw [M.section15MaintrCore_selection_card S stateMap {r} rInside, Finset.card_singleton] at card
          have actualPair := paired
          simp only [ToyMainAction.atoms, ToyGreedyAction.atoms, Finset.insert_ne_empty,
            ite_false, ToyMainAction.refinement, ToyGreedyAction.refinement,
            List.dropLast_cons_cons, List.dropLast_singleton, List.map_cons, List.map_nil,
            MoleculeData.toyCutMacroExecution_singleton, ToyMainAction.entries, toyRefinementEntries,
            List.forall₂_cons] at actualPair
          cases step with
          | repair _ legal =>
              have sourcePair := (M.toyReverse.toy_greedyTriple_refinement_shape
                (M.toyReverse_linePath path) (M.toyReverse_parentAcyclic acyclic) allC
                (M.toyReverse_noTwoOvSegments noTwo) legal).2
              have originalPair := (M.toyReverse_pieceIsThirtyThree allC _ _).mp sourcePair
              have finalPair := actualPair.2.1.2.2.mpr
                (by simpa only [Finset.sdiff_singleton_eq_erase] using originalPair)
              simp only [section15UnreverseAction, ToyMainAction.atoms, ToyGreedyAction.atoms, ToyMainAction.refinement,
                ToyGreedyAction.refinement, List.dropLast_cons_cons, List.dropLast_singleton,
                List.map_cons, List.map_nil, MoleculeData.toyCutMacroExecution_singleton,
                List.mem_cons, List.not_mem_nil, or_false]
              intro output member
              rcases member with rfl | rfl
              · intro four
                have two := card_eq_two_of_pieceIsFortyFour _ four
                simp only [Finset.card_univ, Identity.card] at two
                exact (by decide : (1 : ℕ) ≠ 2) (card.symm.trans two)
              · exact section15MaintrCore_shapes_noFortyFour (Or.inr (Or.inr finalPair))

/-- Every chronological original macro-first output of the reversed
control run excludes 44; the actual fixed branch is passed to the next step. -/
theorem section15MaintrDnCoreRun_actual_actions_noFortyFour
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed) {A S T : Finset M.Atom}
    (w : M.Section15TransversalWitness A)
    {steps : List (Finset M.Atom × ToyMainAction M.toyReverse)}
    (run : M.toyReverse.Section15MaintrUpCoreRun (M.toyReverse_bondOrientation orientation) A S steps T)
    (seedGone : Disjoint S (M.toyReverse.section15XPlusZero (M.toyReverse_bondOrientation orientation) A))
    (noTop : M.toyReverse.NoCTopFixedEndIn S
      (S ∩ M.toyReverse.section15XPlus (M.toyReverse_bondOrientation orientation) A))
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence) :
    ∀ output ∈ (M.toyCutMainActions allC S data wf stateMap
      (M.section15MaintrDnOriginalActions steps)).outputs,
      ¬ output.incidence.PieceIsFortyFour Finset.univ Finset.univ := by
  revert data
  induction run using @Section15MaintrCoreRun.rec M.toyReverse A
      (M.toyReverse.section15XPlus (M.toyReverse_bondOrientation orientation) A) with
  | nil =>
      intro data wf stateMap
      rw [section15MaintrDnOriginalActions, List.map_nil, toyCutMainActions]
      simp
  | @cons S T V op steps step tail ih =>
      intro data wf stateMap
      let original := M.section15UnreverseAction op
      have nonempty : original.atoms ≠ ∅ := by
        rw [M.section15UnreverseAction_atoms]
        exact step.atoms_nonempty.ne_empty
      have head := section15MaintrDnCoreStep_actual_noFortyFour path acyclic allC noTwo
        top bottom orientation w step seedGone noTop data wf stateMap
      have nextSeed : Disjoint T
          (M.toyReverse.section15XPlusZero (M.toyReverse_bondOrientation orientation) A) := by
        rw [step.remaining_eq]
        exact seedGone.mono_left Finset.sdiff_subset
      have nextTop := step.noTop (M.toyReverse_linePath path) (M.toyReverse_parentAcyclic acyclic) allC
        (M.toyReverse.section15MaintrCore_noReverse (M.toyReverse_bondOrientation orientation)
          (M.toyReverse_twoTopPorts bottom) (M.toyReverse_twoBottomPorts top) w.toyReverse) noTop
      have later := ih nextSeed nextTop
      rw [step.remaining_eq, ← M.section15UnreverseAction_atoms op] at later
      let selected := M.toyCutStateSelection S stateMap original.atoms
      let inner := original.refinement.dropLast.map (M.toyCutStateSelection S stateMap)
      have rest := later (data.toyCutMacroExecution wf selected inner).2
        (data.toyCutMacroExecution_wellFormed wf selected inner).2
        (M.toyCutStateTransition S stateMap allC wf original.atoms)
      rw [section15MaintrDnOriginalActions, List.map_cons, toyCutMainActions, dite_eq_right nonempty]
      intro output member
      rcases List.mem_append.mp member with first | last
      · exact head output first
      · exact rest output last

private theorem core_cast_outputs {S T : Finset M.Atom}
    (equal : S = T) (result : M.ToyCutMainResult S) :
    (equal ▸ result).outputs = result.outputs := by subst T; rfl

/-- Forty-four exclusion applies to the exact actual original core replay,
including all internally refined outputs and retained multiplicities. -/
theorem section15MaintrDnCoreRun_actual_noFortyFour
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed) {A S T : Finset M.Atom}
    (w : M.Section15TransversalWitness A)
    {steps : List (Finset M.Atom × ToyMainAction M.toyReverse)}
    (run : M.toyReverse.Section15MaintrUpCoreRun (M.toyReverse_bondOrientation orientation) A S steps T)
    (seedGone : Disjoint S (M.toyReverse.section15XPlusZero (M.toyReverse_bondOrientation orientation) A))
    (noTop : M.toyReverse.NoCTopFixedEndIn S
      (S ∩ M.toyReverse.section15XPlus (M.toyReverse_bondOrientation orientation) A))
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence) :
    ∀ output ∈ (M.section15MaintrDnCoreActualReplay allC run data wf stateMap).outputs,
      ¬ output.incidence.PieceIsFortyFour Finset.univ Finset.univ := by
  unfold section15MaintrDnCoreActualReplay
  rw [core_cast_outputs]
  exact section15MaintrDnCoreRun_actual_actions_noFortyFour path acyclic allC noTwo
    top bottom orientation w run seedGone noTop data wf stateMap

end
end Boltzmann.Molecule.RawIncidence
