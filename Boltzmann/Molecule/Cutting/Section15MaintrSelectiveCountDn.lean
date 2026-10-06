module

public import Boltzmann.Molecule.Cutting.Section15MaintrSelectiveCountActual
public import Boltzmann.Molecule.Cutting.Section15MaintrDnCoreNoFortyFour

/-!
# Literal original MAINTRDN macro outputs for selective repair

Source: arXiv:2408.07818v3, dual Definition 15.9 Option 2 and
Proposition 15.10. Reversal selects control only. All emitted molecules,
readers, internal cuts and counted positions below are those of the
original actual macro. No physical trajectory is reversed, and no
native connectedness or final goodness premise is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}
variable (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
  (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
  (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
  (orientation : M.BondOrientationWellFormed) {A S T : Finset M.Atom}
  (w : M.Section15TransversalWitness A) {op : ToyMainAction M.toyReverse}
  (step : M.toyReverse.Section15MaintrUpCoreStep
    (M.toyReverse_bondOrientation orientation) A S op T)
  (seedGone : Disjoint S
    (M.toyReverse.section15XPlusZero (M.toyReverse_bondOrientation orientation) A))
  (noTop : M.toyReverse.NoCTopFixedEndIn S
    (S ∩ M.toyReverse.section15XPlus (M.toyReverse_bondOrientation orientation) A))
  (data : MoleculeData) (wf : data.WellFormed)
  (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
  (d : ℕ)
  (reader : Definition73AllEdgeRealAssociatedVariables d M →
    Definition73AllEdgeRealAssociatedVariables d data.incidence)

include path acyclic allC noTwo top bottom orientation w step seedGone noTop

/-- The original DN reader outputs are elementary and contain neither
four nor forty-four, including the actual inner fixed triple refinement. -/
theorem section15MaintrDnCoreStep_selective_actual_elementary_noFour_noFortyFour :
    ∀ output ∈ (data.toyCutMacroExecutionReaders wf
      (M.toyCutStateSelection S stateMap (M.section15UnreverseAction op).atoms)
      ((M.section15UnreverseAction op).refinement.dropLast.map
        (M.toyCutStateSelection S stateMap)) M d reader).1,
      output.1.incidence.PieceIsElementary Finset.univ Finset.univ ∧
      ¬ output.1.incidence.PieceIsFour Finset.univ Finset.univ ∧
      ¬ output.1.incidence.PieceIsFortyFour Finset.univ Finset.univ := by
  have inside : (M.section15UnreverseAction op).atoms ⊆ S := by
    rw [M.section15UnreverseAction_atoms]
    exact step.atoms_subset.trans Finset.inter_subset_left
  have disjoint : (M.section15UnreverseAction op).refinement.Pairwise Disjoint := by
    rw [M.section15UnreverseAction_refinement]
    exact step.refinement_pairwise
  have nonempty : (M.section15UnreverseAction op).atoms ≠ ∅ := by
    rw [M.section15UnreverseAction_atoms]
    exact step.atoms_nonempty.ne_empty
  have shapes := M.toyCutMainAction_shapes S stateMap path allC wf ∅ ∅
    (M.section15UnreverseAction op) inside disjoint
  rw [ite_eq_right nonempty] at shapes
  have original := section15MaintrDnCoreStep_original_refinement_shapes path acyclic allC noTwo
    top bottom orientation w step seedGone noTop
  have forgotten := congrArg Prod.fst (data.toyCutMacroExecutionReaders_forget wf
    (M.toyCutStateSelection S stateMap (M.section15UnreverseAction op).atoms)
    ((M.section15UnreverseAction op).refinement.dropLast.map
      (M.toyCutStateSelection S stateMap)) M d reader)
  dsimp only at forgotten
  intro output member
  have actual := List.mem_map_of_mem (f := Sigma.fst) member
  rw [forgotten] at actual
  obtain ⟨entry, recorded, related⟩ := section15_list_related shapes output.1 actual
  have source := M.section15MaintrCore_shapes_noFour (original entry recorded)
  exact ⟨related.1.mpr source.1, fun four => source.2 (related.2.1.mp four),
    section15MaintrDnCoreStep_actual_noFortyFour path acyclic allC noTwo top bottom
      orientation w step seedGone noTop data wf stateMap output.1 actual⟩

/-- The exact original DN outputs have only the source two, three and
thirty-three alternatives. This is not a native-component classifier. -/
theorem section15MaintrDnCoreStep_selective_actual_shapes :
    ∀ output ∈ (data.toyCutMacroExecutionReaders wf
      (M.toyCutStateSelection S stateMap (M.section15UnreverseAction op).atoms)
      ((M.section15UnreverseAction op).refinement.dropLast.map
        (M.toyCutStateSelection S stateMap)) M d reader).1,
      output.1.incidence.PieceIsTwo Finset.univ Finset.univ ∨
      output.1.incidence.PieceIsThree Finset.univ Finset.univ ∨
      output.1.incidence.PieceIsThirtyThree Finset.univ Finset.univ := by
  intro output member
  obtain ⟨elementary, noFour, noFortyFour⟩ :=
    section15MaintrDnCoreStep_selective_actual_elementary_noFour_noFortyFour path acyclic
      allC noTwo top bottom orientation w step seedGone noTop data wf stateMap d reader output member
  rcases elementary with two | three | four | pair | fortyFour
  · exact Or.inl two
  · exact Or.inr (Or.inl three)
  · exact False.elim (noFour four)
  · exact Or.inr (Or.inr pair)
  · exact False.elim (noFortyFour fortyFour)

/-- Original actual DN macro multiplicity equals the pair/greedy control
indicator. The counted molecule and its reader are not reversed. -/
theorem section15MaintrDnCoreStep_selective_actual_thirtyThree_count :
    ((data.toyCutMacroExecutionReaders wf
      (M.toyCutStateSelection S stateMap (M.section15UnreverseAction op).atoms)
      ((M.section15UnreverseAction op).refinement.dropLast.map
        (M.toyCutStateSelection S stateMap)) M d reader).1.filter
        fun output => decide (output.1.incidence.PieceIsThirtyThree Finset.univ Finset.univ)).length =
      if op.isPairOrGreedy then 1 else 0 := by
  have inside : (M.section15UnreverseAction op).atoms ⊆ S := by
    rw [M.section15UnreverseAction_atoms]
    exact step.atoms_subset.trans Finset.inter_subset_left
  have disjoint : (M.section15UnreverseAction op).refinement.Pairwise Disjoint := by
    rw [M.section15UnreverseAction_refinement]
    exact step.refinement_pairwise
  have nonempty : (M.section15UnreverseAction op).atoms ≠ ∅ := by
    rw [M.section15UnreverseAction_atoms]
    exact step.atoms_nonempty.ne_empty
  have shapes := M.toyCutMainAction_shapes S stateMap path allC wf ∅ ∅
    (M.section15UnreverseAction op) inside disjoint
  rw [ite_eq_right nonempty] at shapes
  have count := section15ActualOutputCount_eq_of_forall₂
    (fun R => R.PieceIsThirtyThree Finset.univ Finset.univ)
    (fun entry : UpState M × Finset M.Atom => M.PieceIsThirtyThree entry.1.remaining entry.2)
    (shapes.imp (fun _ _ shape => shape.2.2))
  have forgotten := congrArg Prod.fst (data.toyCutMacroExecutionReaders_forget wf
    (M.toyCutStateSelection S stateMap (M.section15UnreverseAction op).atoms)
    ((M.section15UnreverseAction op).refinement.dropLast.map
      (M.toyCutStateSelection S stateMap)) M d reader)
  dsimp only at forgotten
  rw [← forgotten] at count
  simp only [section15ActualOutputCount, List.filter_map, List.length_map] at count
  refine count.trans ?_
  have source := step.thirtyThree_count (M.toyReverse_linePath path)
    (M.toyReverse_parentAcyclic acyclic) allC (M.toyReverse_noTwoOvSegments noTwo)
    (M.toyReverse_twoTopPorts bottom) (M.toyReverse_twoBottomPorts top)
    (M.toyReverse_bondOrientation orientation) w.toyReverse seedGone noTop
  change M.toyUpCount M.PieceIsThirtyThree
    ((M.section15UnreverseAction op).entries (M.section15MaintrDnOriginalState ⟨S, ∅, ∅⟩)) = _
  rw [M.section15MaintrDn_action_entries]
  simp only [toyUpCount, List.filter_map, List.length_map, Function.comp_def, section15MaintrDnOriginalEntry,
    section15MaintrDnOriginalState, M.toyReverse_pieceIsThirtyThree allC] at source ⊢
  convert source using 1
  congr 1

/-- A paired DN control event yields an actual original emitted
thirty-three output to which original-reader goodness can be applied. -/
theorem section15MaintrDnCoreStep_selective_actual_exists_thirtyThree
    (paired : op.isPairOrGreedy = true) :
    ∃ output ∈ (data.toyCutMacroExecutionReaders wf
      (M.toyCutStateSelection S stateMap (M.section15UnreverseAction op).atoms)
      ((M.section15UnreverseAction op).refinement.dropLast.map
        (M.toyCutStateSelection S stateMap)) M d reader).1,
      output.1.incidence.PieceIsThirtyThree Finset.univ Finset.univ := by
  have count := section15MaintrDnCoreStep_selective_actual_thirtyThree_count path acyclic
    allC noTwo top bottom orientation w step seedGone noTop data wf stateMap d reader
  simp only [paired, ↓reduceIte] at count
  have nonempty := List.length_pos_iff.mp
    ((congrArg (fun n : ℕ => 0 < n) count).mpr (by decide : 0 < (1 : ℕ)))
  obtain ⟨output, member⟩ := List.exists_mem_of_ne_nil _ nonempty
  have found := List.mem_filter.mp member
  exact ⟨output, found.1, of_decide_eq_true found.2⟩

end
end Boltzmann.Molecule.RawIncidence
