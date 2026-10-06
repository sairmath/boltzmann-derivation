module

public import Boltzmann.Molecule.Cutting.Section15MaintrCoreShapesNoFortyFour
public import Boltzmann.Molecule.Cutting.Section15MaintrUpCountsCore

/-!
# No forty-four output in the actual completed MAINTRUP core

Locked source: arXiv:2408.07818v3, Proposition 15.10, pages 184--185.
The local result is propagated through the same complete-molecule replay,
then instantiated at the proved componentwise source prefix. No local
shape, current fixed-end invariant, or output classification is assumed
by the final source wrapper. Physical thirty-three goodness is separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

private theorem core_output_cast {S T : Finset M.Atom}
    (equal : S = T) (result : M.ToyCutMainResult S) :
    (equal ▸ result).outputs = result.outputs := by subst T; rfl

/-- Every actual output of the original main-action fold excludes 44. -/
theorem Section15MaintrCoreRun.actual_actions_noFortyFour
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed) {A S T : Finset M.Atom}
    (w : M.Section15TransversalWitness A)
    {steps : List (Finset M.Atom × ToyMainAction M)}
    (run : M.Section15MaintrUpCoreRun orientation A S steps T)
    (seedGone : Disjoint S (M.section15XPlusZero orientation A))
    (noTop : M.NoCTopFixedEndIn S (S ∩ M.section15XPlus orientation A))
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence) :
    ∀ output ∈ (M.toyCutMainActions allC S data wf stateMap (steps.map Prod.snd)).outputs,
      ¬ output.incidence.PieceIsFortyFour Finset.univ Finset.univ := by
  revert data
  induction run with
  | nil =>
      intro data wf stateMap
      rw [List.map_nil, toyCutMainActions]
      simp
  | @cons S T V op steps step tail ih =>
      intro data wf stateMap
      have nonempty := step.atoms_nonempty.ne_empty
      have localShape := step.actual_noFortyFour path acyclic allC noTwo top bottom
        orientation w seedGone noTop data wf stateMap
      have nextSeed : Disjoint T (M.section15XPlusZero orientation A) := by
        rw [step.remaining_eq]
        exact seedGone.mono_left Finset.sdiff_subset
      have nextTop := step.noTop path acyclic allC
        (M.section15MaintrCore_noReverse orientation top bottom w) noTop
      have later := ih nextSeed nextTop
      rw [step.remaining_eq] at later
      let selection := M.toyCutStateSelection S stateMap op.atoms
      let inside := op.refinement.dropLast.map (M.toyCutStateSelection S stateMap)
      have rest := later (data.toyCutMacroExecution wf selection inside).2
        (data.toyCutMacroExecution_wellFormed wf selection inside).2
        (M.toyCutStateTransition S stateMap allC wf op.atoms)
      rw [List.map_cons, toyCutMainActions, dite_eq_right nonempty]
      intro output member
      exact (List.mem_append.mp member).elim (localShape output) (rest output)

/-- The selected replay, with its exact final carrier cast, excludes 44. -/
theorem Section15MaintrCoreRun.actual_noFortyFour
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed) {A S T : Finset M.Atom}
    (w : M.Section15TransversalWitness A)
    {steps : List (Finset M.Atom × ToyMainAction M)}
    (run : M.Section15MaintrUpCoreRun orientation A S steps T)
    (seedGone : Disjoint S (M.section15XPlusZero orientation A))
    (noTop : M.NoCTopFixedEndIn S (S ∩ M.section15XPlus orientation A))
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence) :
    ∀ output ∈ (M.section15MaintrCore_actual_replay allC run data wf stateMap).outputs,
      ¬ output.incidence.PieceIsFortyFour Finset.univ Finset.univ := by
  unfold section15MaintrCore_actual_replay
  rw [core_output_cast]
  exact run.actual_actions_noFortyFour path acyclic allC noTwo top bottom orientation w seedGone noTop data wf stateMap

/-- The literal actual central output classification, before aggregating
counts. Thirty-three B is a shape alternative, not physical goodness. -/
theorem Section15MaintrCoreRun.actual_piece_shapes
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed) {A S T : Finset M.Atom}
    (w : M.Section15TransversalWitness A)
    {steps : List (Finset M.Atom × ToyMainAction M)}
    (run : M.Section15MaintrUpCoreRun orientation A S steps T)
    (seedGone : Disjoint S (M.section15XPlusZero orientation A))
    (noTop : M.NoCTopFixedEndIn S (S ∩ M.section15XPlus orientation A))
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence) :
    ∀ output ∈ (M.section15MaintrCore_actual_replay allC run data wf stateMap).outputs,
      output.incidence.PieceIsTwo Finset.univ Finset.univ ∨
      output.incidence.PieceIsThree Finset.univ Finset.univ ∨
      output.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ ∨
      output.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ := by
  intro output member
  obtain ⟨elementary, noFour⟩ := run.actual_elementary_noFour path acyclic allC noTwo top bottom
    orientation w seedGone noTop data wf stateMap output member
  have noPairFour := run.actual_noFortyFour path acyclic allC noTwo top bottom
    orientation w seedGone noTop data wf stateMap output member
  rcases elementary with two | three | four | pair | pairFour
  · exact Or.inl two
  · exact Or.inr (Or.inl three)
  · exact False.elim (noFour four)
  · by_cases kindA : output.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ
    · exact Or.inr (Or.inr (Or.inl kindA))
    · exact Or.inr (Or.inr (Or.inr ⟨pair, kindA⟩))
  · exact False.elim (noPairFour pairFour)

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData
open RawIncidence
noncomputable section

private theorem source_output_cast {M : RawIncidence} {S T : Finset M.Atom}
    (equal : S = T) (result : M.ToyCutMainResult S) :
    (equal ▸ result).outputs = result.outputs := by subst T; rfl

/-- No actual forty-four piece is produced by the complete source core.
All current invariants come from the original executed prefix. -/
theorem section15MaintrUpCore_actual_fortyFour_count
    (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
    (orientation : data.incidence.BondOrientationWellFormed)
    {A : Finset data.incidence.Atom} (w : data.incidence.Section15TransversalWitness A)
    (full : data.incidence.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
    (connected : (data.incidence.bondSimpleGraph A).Preconnected)
    (upper : (data.incidence.section15XPlus orientation A).Nonempty)
    (extraMarks : Finset data.incidence.Atom) :
    section15ActualOutputCount (fun R => R.PieceIsFortyFour Finset.univ Finset.univ)
      (data.section15MaintrUpCoreActual wf allC orientation w full noTwo connected upper extraMarks).outputs = 0 := by
  let state := (data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks).finalState
  have source := (data.incidence.section15MaintrCoreExecution_spec A
    (data.incidence.section15XPlus orientation A) state.remaining).1.actual_noFortyFour
    wf.linePathWellFormed wf.parentAcyclic allC noTwo
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts orientation w
    (data.section15MaintrCore_initial_seedGone wf allC orientation noTwo extraMarks)
    (data.section15MaintrCore_initial_upper_noTop wf allC orientation w full noTwo extraMarks)
    state.data state.wellFormed state.stateMap
  unfold section15MaintrUpCoreActual
  rw [source_output_cast]
  exact section15ActualOutputCount_zero _ _ source

/-- Full original-source instantiation of the actual central shapes,
with current port invariants derived from the executed source prefix. -/
theorem section15MaintrUpCore_actual_piece_shapes
    (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
    (orientation : data.incidence.BondOrientationWellFormed)
    {A : Finset data.incidence.Atom} (w : data.incidence.Section15TransversalWitness A)
    (full : data.incidence.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
    (connected : (data.incidence.bondSimpleGraph A).Preconnected)
    (upper : (data.incidence.section15XPlus orientation A).Nonempty)
    (extraMarks : Finset data.incidence.Atom) :
    ∀ output ∈ (data.section15MaintrUpCoreActual wf allC orientation w full noTwo connected upper extraMarks).outputs,
      output.incidence.PieceIsTwo Finset.univ Finset.univ ∨
      output.incidence.PieceIsThree Finset.univ Finset.univ ∨
      output.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ ∨
      output.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ := by
  let state := (data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks).finalState
  have source := (data.incidence.section15MaintrCoreExecution_spec A
    (data.incidence.section15XPlus orientation A) state.remaining).1.actual_piece_shapes
    wf.linePathWellFormed wf.parentAcyclic allC noTwo
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts orientation w
    (data.section15MaintrCore_initial_seedGone wf allC orientation noTwo extraMarks)
    (data.section15MaintrCore_initial_upper_noTop wf allC orientation w full noTwo extraMarks)
    state.data state.wellFormed state.stateMap
  unfold section15MaintrUpCoreActual
  rw [source_output_cast]
  exact source

end
end Boltzmann.Molecule.MoleculeData
