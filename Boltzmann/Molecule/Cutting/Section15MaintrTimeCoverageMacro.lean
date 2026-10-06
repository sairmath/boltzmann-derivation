module

public import Boltzmann.Molecule.Cutting.Section15MaintrTimeCoverageCore
public import Boltzmann.Molecule.Cutting.Section15MaintrDnStepShapes

/-!
# Original-atom time coverage by the unchanged actual MAINTR core macro

Source: arXiv:2408.07818v3, Definition 15.9 Option 2 and Definition 9.4.
The source step derives elementary shapes of every actual macro output.
The actual free tree then supplies original-atom time witnesses at
nonfixed ports, including the genuine inner fixed leaf of a greedy
triple. UP and DN append the literal emitted list to an arbitrary
already established earlier cover. No emitted coverage, physical
goodness, native gain, or reversed physical trajectory is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

/-- Generic source-shape adapter for a literal original action. Output
elementarity and actual time witnesses are derived, not hypotheses. -/
theorem section15Maintr_action_time_coverage
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (S : Finset M.Atom) {data : MoleculeData} (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d M →
      Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (hReader : ∀ (p : (M.toyRefinementPiece S S).Port)
      (z : Definition73AllEdgeRealAssociatedVariables d M),
      (reader z).1 (data.incidence.portEdge (stateMap.ports p)) =
        z.1 (M.portEdge (M.toyFreePortEquiv S p).val) ∧
      (reader z).2 (data.incidence.portAtom (stateMap.ports p)) =
        z.2 (M.portAtom (M.toyFreePortEquiv S p).val))
    (op : ToyMainAction M) (inside : op.atoms ⊆ S)
    (disjoint : op.refinement.Pairwise Disjoint) (nonempty : op.atoms ≠ ∅)
    (original : ∀ entry ∈ op.entries ⟨S, ∅, ∅⟩,
      M.PieceIsElementary entry.1.remaining entry.2) :
    ∀ q ∈ op.atoms, ∃ output ∈ (data.toyCutMacroExecutionReaders wf
      (M.toyCutStateSelection S stateMap op.atoms)
      (op.refinement.dropLast.map (M.toyCutStateSelection S stateMap)) M d reader).1,
      ∃ p : output.1.incidence.Port,
        (output.1.incidence.edgeForm (output.1.incidence.portEdge p) = .nonemptyEnd .free ∨
          output.1.incidence.edgeForm (output.1.incidence.portEdge p) = .bond) ∧
        ∀ z, (output.2 z).2 (output.1.incidence.portAtom p) = z.2 q := by
  have shapes := M.toyCutMainAction_shapes S stateMap path allC wf ∅ ∅ op inside disjoint
  rw [ite_eq_right nonempty] at shapes
  have forgotten := congrArg Prod.fst (data.toyCutMacroExecutionReaders_forget wf
    (M.toyCutStateSelection S stateMap op.atoms)
    (op.refinement.dropLast.map (M.toyCutStateSelection S stateMap)) M d reader)
  dsimp only at forgotten
  apply M.section15Maintr_macro_time_coverage S stateMap allC wf d reader hReader op.atoms inside
  intro output member
  have actual := List.mem_map_of_mem (f := Sigma.fst) member
  rw [forgotten] at actual
  obtain ⟨entry, recorded, related⟩ := section15_list_related shapes output.1 actual
  exact related.1.mpr (original entry recorded)

variable (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
  (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
  (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
  (orientation : M.BondOrientationWellFormed) {A S T : Finset M.Atom}
  (w : M.Section15TransversalWitness A)
  (data : MoleculeData) (wf : data.WellFormed)
  (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
  (d : ℕ)
  (reader : Definition73AllEdgeRealAssociatedVariables d M →
    Definition73AllEdgeRealAssociatedVariables d data.incidence)
  (hReader : ∀ (p : (M.toyRefinementPiece S S).Port)
    (z : Definition73AllEdgeRealAssociatedVariables d M),
    (reader z).1 (data.incidence.portEdge (stateMap.ports p)) =
      z.1 (M.portEdge (M.toyFreePortEquiv S p).val) ∧
    (reader z).2 (data.incidence.portAtom (stateMap.ports p)) =
      z.2 (M.portAtom (M.toyFreePortEquiv S p).val))

include path acyclic allC noTwo top bottom w hReader

/-- Every original atom removed by this unchanged UP core macro has a
real emitted nonfixed port reading its original time. In particular this
applies to every nonupper step retained by selective A repair. -/
theorem Section15MaintrCoreStep.actual_time_coverage
    {op : ToyMainAction M} (step : M.Section15MaintrUpCoreStep orientation A S op T)
    (seedGone : Disjoint S (M.section15XPlusZero orientation A))
    (noTop : M.NoCTopFixedEndIn S (S ∩ M.section15XPlus orientation A)) :
    ∀ q ∈ op.atoms, ∃ output ∈ (data.toyCutMacroExecutionReaders wf
      (M.toyCutStateSelection S stateMap op.atoms)
      (op.refinement.dropLast.map (M.toyCutStateSelection S stateMap)) M d reader).1,
      ∃ p : output.1.incidence.Port,
        (output.1.incidence.edgeForm (output.1.incidence.portEdge p) = .nonemptyEnd .free ∨
          output.1.incidence.edgeForm (output.1.incidence.portEdge p) = .bond) ∧
        ∀ z, (output.2 z).2 (output.1.incidence.portAtom p) = z.2 q := by
  apply section15Maintr_action_time_coverage path allC S wf stateMap d reader hReader op
    (step.atoms_subset.trans Finset.inter_subset_left) step.refinement_pairwise step.atoms_nonempty.ne_empty
  intro entry member
  exact (section15MaintrCore_shapes_noFour
    (step.refinement_shapes path acyclic allC noTwo top bottom orientation w seedGone noTop entry member)).1

/-- Actual UP outputs extend the real chronological prior-time cover.
The prior is the caller's earlier repaired list, not a replay surrogate. -/
theorem Section15MaintrCoreStep.actual_prior_time_cover
    {op : ToyMainAction M} (step : M.Section15MaintrUpCoreStep orientation A S op T)
    (seedGone : Disjoint S (M.section15XPlusZero orientation A))
    (noTop : M.NoCTopFixedEndIn S (S ∩ M.section15XPlus orientation A))
    {prior : List (ToyCutReadOutput M d)}
    (cover : M.Section15NativePriorTimeCover d prior S) :
    M.Section15NativePriorTimeCover d
      (prior ++ (data.toyCutMacroExecutionReaders wf
        (M.toyCutStateSelection S stateMap op.atoms)
        (op.refinement.dropLast.map (M.toyCutStateSelection S stateMap)) M d reader).1) T := by
  rw [step.remaining_eq]
  exact cover.append (step.actual_time_coverage path acyclic allC noTwo top bottom orientation w
    data wf stateMap d reader hReader seedGone noTop)

/-- MAINTRDN uses its actual original-coordinate macro readers; only
the control action is un-reversed. No physical trajectory is reversed. -/
theorem section15MaintrDnCoreStep_actual_time_coverage
    {op : ToyMainAction M.toyReverse}
    (step : M.toyReverse.Section15MaintrUpCoreStep (M.toyReverse_bondOrientation orientation) A S op T)
    (seedGone : Disjoint S (M.toyReverse.section15XPlusZero (M.toyReverse_bondOrientation orientation) A))
    (noTop : M.toyReverse.NoCTopFixedEndIn S
      (S ∩ M.toyReverse.section15XPlus (M.toyReverse_bondOrientation orientation) A)) :
    ∀ q ∈ op.atoms, ∃ output ∈ (data.toyCutMacroExecutionReaders wf
      (M.toyCutStateSelection S stateMap (M.section15UnreverseAction op).atoms)
      ((M.section15UnreverseAction op).refinement.dropLast.map (M.toyCutStateSelection S stateMap))
      M d reader).1,
      ∃ p : output.1.incidence.Port,
        (output.1.incidence.edgeForm (output.1.incidence.portEdge p) = .nonemptyEnd .free ∨
          output.1.incidence.edgeForm (output.1.incidence.portEdge p) = .bond) ∧
        ∀ z, (output.2 z).2 (output.1.incidence.portAtom p) = z.2 q := by
  have inside : (M.section15UnreverseAction op).atoms ⊆ S := by
    rw [M.section15UnreverseAction_atoms]
    exact step.atoms_subset.trans Finset.inter_subset_left
  have disjoint : (M.section15UnreverseAction op).refinement.Pairwise Disjoint := by
    rw [M.section15UnreverseAction_refinement]
    exact step.refinement_pairwise
  have nonempty : (M.section15UnreverseAction op).atoms ≠ ∅ := by
    rw [M.section15UnreverseAction_atoms]
    exact step.atoms_nonempty.ne_empty
  have covered := section15Maintr_action_time_coverage path allC S wf stateMap d reader hReader
    (M.section15UnreverseAction op) inside disjoint nonempty (fun entry member =>
      (section15MaintrCore_shapes_noFour (section15MaintrDnCoreStep_original_refinement_shapes
        path acyclic allC noTwo top bottom orientation w step seedGone noTop entry member)).1)
  simpa only [M.section15UnreverseAction_atoms] using covered

/-- Actual original-coordinate DN outputs extend the caller's actual
earlier reader list at the original remaining-atom state. -/
theorem section15MaintrDnCoreStep_actual_prior_time_cover
    {op : ToyMainAction M.toyReverse}
    (step : M.toyReverse.Section15MaintrUpCoreStep (M.toyReverse_bondOrientation orientation) A S op T)
    (seedGone : Disjoint S (M.toyReverse.section15XPlusZero (M.toyReverse_bondOrientation orientation) A))
    (noTop : M.toyReverse.NoCTopFixedEndIn S
      (S ∩ M.toyReverse.section15XPlus (M.toyReverse_bondOrientation orientation) A))
    {prior : List (ToyCutReadOutput M d)}
    (cover : M.Section15NativePriorTimeCover d prior S) :
    M.Section15NativePriorTimeCover d
      (prior ++ (data.toyCutMacroExecutionReaders wf
        (M.toyCutStateSelection S stateMap (M.section15UnreverseAction op).atoms)
        ((M.section15UnreverseAction op).refinement.dropLast.map (M.toyCutStateSelection S stateMap))
        M d reader).1) T := by
  rw [step.remaining_eq]
  exact cover.append (section15MaintrDnCoreStep_actual_time_coverage path acyclic allC noTwo top bottom
    orientation w data wf stateMap d reader hReader step seedGone noTop)

end
end Boltzmann.Molecule.RawIncidence
