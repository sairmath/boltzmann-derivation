module

public import Boltzmann.Molecule.Cutting.Section15MaintrConnectionCountsActual
public import Boltzmann.Molecule.Cutting.Section15MaintrCoreShapesNoFortyFour
public import Boltzmann.Molecule.Cutting.ToyCutExecutionReaders

/-!
# Literal unchanged MAINTRUP macro outputs for selective repair

Source: arXiv:2408.07818v3, Definition 15.9 Option 2 and Proposition 15.10.
These local transport results keep the original action's `refinement.dropLast`
and the supplied current reader. Pair multiplicity refers to the exact emitted
list, including the inner fixed output of a greedy triple. The saved outer
fixed output is not counted. No physical goodness, native connectedness or
native classification follows merely from the atom-shape predicates here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

/-- The literal reader-decorated macro has one output per retained
refinement entry: its internal free outputs followed by the inner fixed leaf. -/
theorem section15MaintrSelective_macro_length (S : Finset M.Atom)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (op : ToyMainAction M) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d M →
      Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    (data.toyCutMacroExecutionReaders wf
      (M.toyCutStateSelection S stateMap op.atoms)
      (op.refinement.dropLast.map (M.toyCutStateSelection S stateMap)) M d reader).1.length =
        op.refinement.dropLast.length + 1 := by
  have forgotten := congrArg Prod.fst (data.toyCutMacroExecutionReaders_forget wf
    (M.toyCutStateSelection S stateMap op.atoms)
    (op.refinement.dropLast.map (M.toyCutStateSelection S stateMap)) M d reader)
  have lengths := congrArg List.length forgotten
  simpa only [List.length_map, data.toyCutMacroExecution_length] using lengths

/-- Even the final inner fixed leaf is retained, so this actual macro
output list is never empty. -/
theorem section15MaintrSelective_macro_nonempty (S : Finset M.Atom)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (op : ToyMainAction M) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d M →
      Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    (data.toyCutMacroExecutionReaders wf
      (M.toyCutStateSelection S stateMap op.atoms)
      (op.refinement.dropLast.map (M.toyCutStateSelection S stateMap)) M d reader).1 ≠ [] := by
  have lengths := section15MaintrSelective_macro_length S data wf stateMap op d reader
  intro empty
  rw [empty, List.length_nil] at lengths
  omega

/-- All original MAINTR action refinements contain at most two emitted
pieces; no output or remainder is discarded to obtain this bound. -/
theorem section15MaintrSelective_macro_length_le_two (S : Finset M.Atom)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (op : ToyMainAction M) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d M →
      Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    (data.toyCutMacroExecutionReaders wf
      (M.toyCutStateSelection S stateMap op.atoms)
      (op.refinement.dropLast.map (M.toyCutStateSelection S stateMap)) M d reader).1.length ≤ 2 := by
  rw [section15MaintrSelective_macro_length S data wf stateMap op d reader]
  cases op with
  | lowerGreedy action => cases action <;> simp [ToyMainAction.refinement, ToyGreedyAction.refinement]
  | _ => simp [ToyMainAction.refinement]

variable (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
  (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
  (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
  (orientation : M.BondOrientationWellFormed) {A S T : Finset M.Atom}
  (w : M.Section15TransversalWitness A) {op : ToyMainAction M}
  (step : M.Section15MaintrUpCoreStep orientation A S op T)
  (seedGone : Disjoint S (M.section15XPlusZero orientation A))
  (noTop : M.NoCTopFixedEndIn S (S ∩ M.section15XPlus orientation A))
  (data : MoleculeData) (wf : data.WellFormed)
  (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
  (d : ℕ)
  (reader : Definition73AllEdgeRealAssociatedVariables d M →
    Definition73AllEdgeRealAssociatedVariables d data.incidence)

include path acyclic allC noTwo top bottom orientation w step seedGone noTop

/-- Every literal unchanged core output is elementary and excludes
four and forty-four. This is an actual atom-shape statement, not a
claim that all native components have already been classified. -/
theorem Section15MaintrCoreStep.selective_actual_elementary_noFour_noFortyFour :
    ∀ output ∈ (data.toyCutMacroExecutionReaders wf
      (M.toyCutStateSelection S stateMap op.atoms)
      (op.refinement.dropLast.map (M.toyCutStateSelection S stateMap)) M d reader).1,
      output.1.incidence.PieceIsElementary Finset.univ Finset.univ ∧
      ¬ output.1.incidence.PieceIsFour Finset.univ Finset.univ ∧
      ¬ output.1.incidence.PieceIsFortyFour Finset.univ Finset.univ := by
  have shapes := M.toyCutMainAction_shapes S stateMap path allC wf ∅ ∅ op
    (step.atoms_subset.trans Finset.inter_subset_left) step.refinement_pairwise
  rw [ite_eq_right step.atoms_nonempty.ne_empty] at shapes
  have original := step.refinement_shapes path acyclic allC noTwo top bottom orientation w seedGone noTop
  have forgotten := congrArg Prod.fst (data.toyCutMacroExecutionReaders_forget wf
    (M.toyCutStateSelection S stateMap op.atoms)
    (op.refinement.dropLast.map (M.toyCutStateSelection S stateMap)) M d reader)
  dsimp only at forgotten
  intro output member
  have actual := List.mem_map_of_mem (f := Sigma.fst) member
  rw [forgotten] at actual
  obtain ⟨entry, recorded, related⟩ := section15_list_related shapes output.1 actual
  have source := M.section15MaintrCore_shapes_noFour (original entry recorded)
  exact ⟨related.1.mpr source.1, fun four => source.2 (related.2.1.mp four),
    step.actual_noFortyFour path acyclic allC noTwo top bottom orientation w seedGone noTop
      data wf stateMap output.1 actual⟩

/-- The exact unchanged reader outputs have the original two/three/
thirty-three alternatives, with the greedy triple's inner fixed leaf retained. -/
theorem Section15MaintrCoreStep.selective_actual_shapes :
    ∀ output ∈ (data.toyCutMacroExecutionReaders wf
      (M.toyCutStateSelection S stateMap op.atoms)
      (op.refinement.dropLast.map (M.toyCutStateSelection S stateMap)) M d reader).1,
      output.1.incidence.PieceIsTwo Finset.univ Finset.univ ∨
      output.1.incidence.PieceIsThree Finset.univ Finset.univ ∨
      output.1.incidence.PieceIsThirtyThree Finset.univ Finset.univ := by
  intro output member
  obtain ⟨elementary, noFour, noFortyFour⟩ :=
    step.selective_actual_elementary_noFour_noFortyFour path acyclic allC noTwo top bottom
      orientation w seedGone noTop data wf stateMap d reader output member
  rcases elementary with two | three | four | pair | fortyFour
  · exact Or.inl two
  · exact Or.inr (Or.inl three)
  · exact False.elim (noFour four)
  · exact Or.inr (Or.inr pair)
  · exact False.elim (noFortyFour fortyFour)

/-- Exactly one actual emitted thirty-three molecule for a pair/greedy
action, and none for the source single actions. The original macro order
and current reader are unchanged. -/
theorem Section15MaintrCoreStep.selective_actual_thirtyThree_count :
    ((data.toyCutMacroExecutionReaders wf
      (M.toyCutStateSelection S stateMap op.atoms)
      (op.refinement.dropLast.map (M.toyCutStateSelection S stateMap)) M d reader).1.filter
        fun output => decide (output.1.incidence.PieceIsThirtyThree Finset.univ Finset.univ)).length =
      if op.isPairOrGreedy then 1 else 0 := by
  have shapes := M.toyCutMainAction_shapes S stateMap path allC wf ∅ ∅ op
    (step.atoms_subset.trans Finset.inter_subset_left) step.refinement_pairwise
  rw [ite_eq_right step.atoms_nonempty.ne_empty] at shapes
  have count := section15ActualOutputCount_eq_of_forall₂
    (fun R => R.PieceIsThirtyThree Finset.univ Finset.univ)
    (fun entry : UpState M × Finset M.Atom => M.PieceIsThirtyThree entry.1.remaining entry.2)
    (shapes.imp (fun _ _ shape => shape.2.2))
  have forgotten := congrArg Prod.fst (data.toyCutMacroExecutionReaders_forget wf
    (M.toyCutStateSelection S stateMap op.atoms)
    (op.refinement.dropLast.map (M.toyCutStateSelection S stateMap)) M d reader)
  dsimp only at forgotten
  rw [← forgotten] at count
  simp only [section15ActualOutputCount, List.filter_map, List.length_map] at count
  exact count.trans (step.thirtyThree_count path acyclic allC noTwo top bottom orientation w seedGone noTop)

/-- A pair/greedy source event provides a real emitted reader output,
not a numerical surrogate. For the unchanged non-upper branch this is the
output to which the existing source goodness theorem applies. -/
theorem Section15MaintrCoreStep.selective_actual_exists_thirtyThree
    (paired : op.isPairOrGreedy = true) :
    ∃ output ∈ (data.toyCutMacroExecutionReaders wf
      (M.toyCutStateSelection S stateMap op.atoms)
      (op.refinement.dropLast.map (M.toyCutStateSelection S stateMap)) M d reader).1,
      output.1.incidence.PieceIsThirtyThree Finset.univ Finset.univ := by
  have count := step.selective_actual_thirtyThree_count path acyclic allC noTwo top bottom
    orientation w seedGone noTop data wf stateMap d reader
  simp only [paired, ↓reduceIte] at count
  have nonempty := List.length_pos_iff.mp
    ((congrArg (fun n : ℕ => 0 < n) count).mpr (by decide : 0 < (1 : ℕ)))
  obtain ⟨output, member⟩ := List.exists_mem_of_ne_nil _ nonempty
  have found := List.mem_filter.mp member
  exact ⟨output, found.1, of_decide_eq_true found.2⟩

end
end Boltzmann.Molecule.RawIncidence
