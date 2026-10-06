module

public import Boltzmann.Molecule.Cutting.Section15MaintrCoreShapes
public import Boltzmann.Molecule.Cutting.Section15TransCentralActual

/-!
# Shape and NoTwo transport through the original MAINTRUP core executor

Locked source: arXiv:2408.07818v3, Definition 15.9 and Proposition 15.10.
The actual macro-first executor is matched position by position to the
recorded original refinements, including the saved fixed inner output of
a greedy triple. Full source wrappers derive the initial port invariant
from actual preprocessing and component selections. No source NoTwo or
physical goodness conclusion is inferred from an output-shape name.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

private theorem core_result_cast {S T : Finset M.Atom}
    (equal : S = T) (result : M.ToyCutMainResult S) :
    (equal ▸ result).outputs = result.outputs ∧ (equal ▸ result).remainder = result.remainder := by
  subst T
  exact ⟨rfl, rfl⟩

/-- Shape equivalences on the exact ordered output list, before taking
any counts. No run is replaced by one having only the same final carrier. -/
theorem Section15MaintrCoreRun.actual_action_shapes
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    {A U S T : Finset M.Atom} {steps : List (Finset M.Atom × ToyMainAction M)}
    (run : M.Section15MaintrCoreRun A U S steps T)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence) :
    List.Forall₂ (fun output entry =>
      (output.incidence.PieceIsElementary Finset.univ Finset.univ ↔ M.PieceIsElementary entry.1.remaining entry.2) ∧
      (output.incidence.PieceIsFour Finset.univ Finset.univ ↔ M.PieceIsFour entry.1.remaining entry.2) ∧
      (output.incidence.PieceIsThirtyThree Finset.univ Finset.univ ↔ M.PieceIsThirtyThree entry.1.remaining entry.2))
      (M.toyCutMainActions allC S data wf stateMap (steps.map Prod.snd)).outputs
      (section15MaintrCoreRefinements steps) := by
  revert data
  induction run with
  | nil =>
      intro data wf stateMap
      simp only [List.map_nil, toyCutMainActions, section15MaintrCoreRefinements, List.flatMap_nil]
      exact List.Forall₂.nil
  | @cons S T V op steps step tail ih =>
      intro data wf stateMap
      have nonempty := step.atoms_nonempty.ne_empty
      have localShapes := M.toyCutMainAction_shapes S stateMap path allC wf ∅ ∅ op
        (step.atoms_subset.trans Finset.inter_subset_left) step.refinement_pairwise
      rw [ite_eq_right nonempty] at localShapes
      rw [step.remaining_eq] at ih
      let selection := M.toyCutStateSelection S stateMap op.atoms
      let inside := op.refinement.dropLast.map (M.toyCutStateSelection S stateMap)
      have later := ih (data.toyCutMacroExecution wf selection inside).2
        (data.toyCutMacroExecution_wellFormed wf selection inside).2
        (M.toyCutStateTransition S stateMap allC wf op.atoms)
      simp only [List.map_cons, section15MaintrCoreRefinements, List.flatMap_cons]
      rw [toyCutMainActions, dite_eq_right nonempty]
      exact List.rel_append localShapes later

/-- The exact selected core replay inherits original NoTwo on every
emitted complete molecule and its final saved fixed remainder. -/
theorem Section15MaintrCoreRun.actual_noTwo
    (allC : M.IsCMolecule) {A U S T : Finset M.Atom}
    {steps : List (Finset M.Atom × ToyMainAction M)}
    (run : M.Section15MaintrCoreRun A U S steps T)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (noTwo : data.incidence.NoTwoOvSegments) :
    (∀ output ∈ (M.section15MaintrCore_actual_replay allC run data wf stateMap).outputs,
      output.incidence.NoTwoOvSegments) ∧
    (M.section15MaintrCore_actual_replay allC run data wf stateMap).remainder.incidence.NoTwoOvSegments := by
  unfold section15MaintrCore_actual_replay
  rw [(core_result_cast run.remaining_fold _).1, (core_result_cast run.remaining_fold _).2]
  exact M.section15CutMainActions_noTwo allC S data wf stateMap _ noTwo

/-- Every original recorded core refinement is a two, three or
thirty-three piece; the upper port invariant is proved at successive states. -/
theorem Section15MaintrCoreRun.refinement_shapes
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed) {A S T : Finset M.Atom}
    (w : M.Section15TransversalWitness A)
    {steps : List (Finset M.Atom × ToyMainAction M)}
    (run : M.Section15MaintrUpCoreRun orientation A S steps T)
    (seedGone : Disjoint S (M.section15XPlusZero orientation A))
    (noTop : M.NoCTopFixedEndIn S (S ∩ M.section15XPlus orientation A)) :
    ∀ entry ∈ section15MaintrCoreRefinements steps,
      M.PieceIsTwo entry.1.remaining entry.2 ∨ M.PieceIsThree entry.1.remaining entry.2 ∨
        M.PieceIsThirtyThree entry.1.remaining entry.2 := by
  induction run with
  | nil => simp [section15MaintrCoreRefinements]
  | cons step tail ih =>
      intro entry member
      rcases List.mem_append.mp member with first | later
      · exact step.refinement_shapes path acyclic allC noTwo top bottom orientation w seedGone noTop entry first
      · apply ih _ (step.noTop path acyclic allC
          (M.section15MaintrCore_noReverse orientation top bottom w) noTop) entry later
        rw [step.remaining_eq]
        exact seedGone.mono_left Finset.sdiff_subset

/-- The core contributes no actual four piece. Elementarity is the
original atom/port shape predicate; it does not classify empty-edge components. -/
theorem Section15MaintrCoreRun.actual_elementary_noFour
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
      output.incidence.PieceIsElementary Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFour Finset.univ Finset.univ := by
  have paired := run.actual_action_shapes path allC data wf stateMap
  have shapes := run.refinement_shapes path acyclic allC noTwo top bottom orientation w seedGone noTop
  unfold section15MaintrCore_actual_replay
  rw [(core_result_cast run.remaining_fold _).1]
  generalize hout : (M.toyCutMainActions allC S data wf stateMap (steps.map Prod.snd)).outputs = outputs at paired ⊢
  generalize hentry : section15MaintrCoreRefinements steps = entries at paired shapes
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
