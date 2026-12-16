module

public import Boltzmann.Molecule.Cutting.Section15MaintrDnRefinements
public import Boltzmann.Molecule.Cutting.Section15MaintrDnCoreSource

/-!
# Same-output original shape correspondence for MAINTRDN's central core

Source: arXiv:2408.07818v3, the dual of Definition 15.9 Option 2(3)--(4)
and Proposition 15.10, pages 184--185. The unchanged original-data macro
executor is compared positionwise with its chosen reversed-control
refinements. Original pre-states, selected atoms and every internal fixed
output of a greedy triple are retained. No reversed complete molecule or
arbitrary output correspondence is supplied as an assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

/-- Every actual original output is paired with its exact original
pre-state and cut atoms in the same chosen reversed-control refinement list. -/
theorem section15MaintrDnCoreRun_actual_action_shapes
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    {A U S T : Finset M.Atom} {steps : List (Finset M.Atom × ToyMainAction M.toyReverse)}
    (run : M.toyReverse.Section15MaintrCoreRun A U S steps T)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence) :
    List.Forall₂ (fun output (entry : UpState M.toyReverse × Finset M.Atom) =>
      (output.incidence.PieceIsElementary Finset.univ Finset.univ ↔ M.PieceIsElementary entry.1.remaining entry.2) ∧
      (output.incidence.PieceIsFour Finset.univ Finset.univ ↔ M.PieceIsFour entry.1.remaining entry.2) ∧
      (output.incidence.PieceIsThirtyThree Finset.univ Finset.univ ↔ M.PieceIsThirtyThree entry.1.remaining entry.2))
      (M.toyCutMainActions allC S data wf stateMap (M.section15MaintrDnOriginalActions steps)).outputs
      (section15MaintrCoreRefinements (M := M.toyReverse) steps) := by
  revert data
  induction run using @Section15MaintrCoreRun.rec M.toyReverse A U with
  | nil =>
      intro data wf stateMap
      simp only [section15MaintrCoreRefinements, List.flatMap_nil]
      rw [section15MaintrDnOriginalActions, List.map_nil, toyCutMainActions]
      exact List.Forall₂.nil
  | @cons S T V op steps step tail ih =>
      intro data wf stateMap
      let original := M.section15UnreverseAction op
      have nonempty : original.atoms ≠ ∅ := by
        rw [M.section15UnreverseAction_atoms]
        exact step.atoms_nonempty.ne_empty
      have inside : original.atoms ⊆ S := by
        rw [M.section15UnreverseAction_atoms]
        exact step.atoms_subset.trans Finset.inter_subset_left
      have disjoint : original.refinement.Pairwise Disjoint := by
        rw [M.section15UnreverseAction_refinement]
        exact step.refinement_pairwise
      have localShapes := M.toyCutMainAction_shapes S stateMap path allC wf ∅ ∅ original inside disjoint
      rw [ite_eq_right nonempty] at localShapes
      change List.Forall₂ _ _
        ((M.section15UnreverseAction op).entries (M.section15MaintrDnOriginalState ⟨S, ∅, ∅⟩)) at localShapes
      rw [M.section15MaintrDn_action_entries] at localShapes
      have localPaired := List.forall₂_map_right_iff.mp localShapes
      rw [step.remaining_eq, ← M.section15UnreverseAction_atoms op] at ih
      let selection := M.toyCutStateSelection S stateMap original.atoms
      let inner := original.refinement.dropLast.map (M.toyCutStateSelection S stateMap)
      have later := ih (data.toyCutMacroExecution wf selection inner).2
        (data.toyCutMacroExecution_wellFormed wf selection inner).2
        (M.toyCutStateTransition S stateMap allC wf original.atoms)
      simp only [section15MaintrCoreRefinements, List.flatMap_cons]
      rw [section15MaintrDnOriginalActions, List.map_cons, toyCutMainActions,
        dite_eq_right nonempty]
      exact List.rel_append localPaired later

/-- Reverse control's proved source alternatives are interpreted on the
same original incidence, before any actual-output cardinality argument. -/
theorem section15MaintrDnCoreRun_original_refinement_shapes
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed) {A S T : Finset M.Atom}
    (w : M.Section15TransversalWitness A)
    {steps : List (Finset M.Atom × ToyMainAction M.toyReverse)}
    (run : M.toyReverse.Section15MaintrUpCoreRun (M.toyReverse_bondOrientation orientation) A S steps T)
    (seedGone : Disjoint S (M.toyReverse.section15XPlusZero (M.toyReverse_bondOrientation orientation) A))
    (noTop : M.toyReverse.NoCTopFixedEndIn S
      (S ∩ M.toyReverse.section15XPlus (M.toyReverse_bondOrientation orientation) A)) :
    ∀ entry ∈ section15MaintrCoreRefinements (M := M.toyReverse) steps,
      M.PieceIsTwo entry.1.remaining entry.2 ∨ M.PieceIsThree entry.1.remaining entry.2 ∨
        M.PieceIsThirtyThree entry.1.remaining entry.2 := by
  have shapes := run.refinement_shapes (M.toyReverse_linePath path) (M.toyReverse_parentAcyclic acyclic)
    allC (M.toyReverse_noTwoOvSegments noTwo) (M.toyReverse_twoTopPorts bottom)
    (M.toyReverse_twoBottomPorts top) (M.toyReverse_bondOrientation orientation) w.toyReverse seedGone noTop
  simpa only [M.toyReverse_pieceIsTwo allC, M.toyReverse_pieceIsThree allC,
    M.toyReverse_pieceIsThirtyThree allC] using shapes

private theorem result_outputs {S T : Finset M.Atom}
    (equal : S = T) (result : M.ToyCutMainResult S) :
    (equal ▸ result).outputs = result.outputs := by subst T; rfl

/-- The actual ORIGINAL core replay is elementary and contributes no
four-shaped output. The reversed control proof never replaces its data. -/
theorem section15MaintrDnCoreRun_actual_elementary_noFour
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
      output.incidence.PieceIsElementary Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFour Finset.univ Finset.univ := by
  have paired := section15MaintrDnCoreRun_actual_action_shapes path allC run data wf stateMap
  have shapes := section15MaintrDnCoreRun_original_refinement_shapes path acyclic allC noTwo top bottom
    orientation w run seedGone noTop
  unfold section15MaintrDnCoreActualReplay
  rw [result_outputs]
  generalize hout : (M.toyCutMainActions allC S data wf stateMap
    (M.section15MaintrDnOriginalActions steps)).outputs = outputs at paired ⊢
  generalize hentry : section15MaintrCoreRefinements (M := M.toyReverse) steps = entries at paired shapes
  clear hout hentry
  induction paired with
  | nil => simp
  | @cons output entry outputs entries shapePair tail ih =>
      intro found member
      rcases List.mem_cons.mp member with rfl | later
      · have result := M.section15MaintrCore_shapes_noFour (shapes entry List.mem_cons_self)
        exact ⟨shapePair.1.mpr result.1, fun four => result.2 (shapePair.2.1.mp four)⟩
      · exact ih (fun entry member => shapes entry (List.mem_cons_of_mem _ member)) found later

end
end Boltzmann.Molecule.RawIncidence
