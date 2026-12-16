module

public import Boltzmann.Molecule.Cutting.Section15OptionOneWeakCounts
public import Boltzmann.Molecule.Cutting.Section15ClosureCutActual
public import Boltzmann.Molecule.Cutting.Section15MaintrOptionOneSweep

/-!
# Option 1: the exact two-plus-A count on actual output molecules

Locked source: arXiv:2408.07818v3, Proposition 15.10(1), pages 184--185.
The selected original UP run is replayed position by position. Its sigma
identity therefore counts the actual complete output molecules, including
the original two-type and A-subtype, without an assumed output count.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

private theorem result_cast_outputs {S T : Finset M.Atom}
    (h : S = T) (ht : M.ToyCutMainResult T = M.ToyCutMainResult S)
    (result : M.ToyCutMainResult S) : (ht.mpr result).outputs = result.outputs := by
  subst T
  rfl

/-- Two-type transport for the same literal actual UP output list used by
the existing four/A/elementary shape correspondence. -/
theorem ToyUpRun.section15_actual_output_twos
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    {st fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    {ops : List (ToyMainAction M)} (run : M.ToyUpRun st steps fin)
    (paired : List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
      op.refinement = (if entry.2 = ∅ then [] else [entry.2])) steps ops)
    (inv : M.UpInvariant st) (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece st.remaining st.remaining).ToyCutIncidenceMap data.incidence) :
    List.Forall₂ (fun output entry =>
      output.incidence.PieceIsTwo Finset.univ Finset.univ ↔ M.PieceIsTwo entry.1.remaining entry.2)
      (M.toyCutMainActions allC st.remaining data wf stateMap ops).outputs
      (steps.filter fun entry => decide (entry.2 ≠ ∅)) := by
  revert data
  revert inv
  revert ops
  induction run with
  | nil st =>
    intro ops paired inv data wf stateMap
    have equal := List.forall₂_nil_left_iff.mp paired
    subst ops
    simp only [toyCutMainActions, List.filter_nil]
    exact List.Forall₂.nil
  | @cons st next fin C steps step tail ih =>
    intro ops paired inv data wf stateMap
    obtain ⟨op, ops, code, pairedTail, rfl⟩ := List.forall₂_cons_left_iff.mp paired
    have atoms : op.atoms = C := code.1
    have ih' := ih pairedTail (step.upInvariant inv)
    by_cases empty : C = ∅
    · have hop := atoms.trans empty
      have remaining : next.remaining = st.remaining := by
        simpa only [empty, Finset.sdiff_empty] using toyUpStep_remaining_eq_sdiff step
      rw [remaining] at ih'
      have fold : ops.foldl (fun S op => S \ op.atoms) st.remaining =
          (op :: ops).foldl (fun S op => S \ op.atoms) st.remaining := by
        simp only [List.foldl_cons, hop, Finset.sdiff_empty]
      rw [toyCutMainActions, dite_eq_left hop]
      rw [result_cast_outputs fold (congrArg M.ToyCutMainResult fold.symm)]
      simpa [empty] using ih' data wf stateMap
    · have hop : op.atoms ≠ ∅ := fun h => empty (atoms.symm.trans h)
      have refinement : op.refinement = [C] := by simpa only [ite_eq_right empty] using code.2
      have localShape := M.section15ClosureCut_actual_free_two st.remaining stateMap path allC wf op.atoms
        (by rw [atoms]; exact toyUpStep_cut_subset step inv)
      rw [toyUpStep_remaining_eq_sdiff step, ← atoms] at ih'
      let actualC := M.toyCutStateSelection st.remaining stateMap op.atoms
      let inner := op.refinement.dropLast.map (M.toyCutStateSelection st.remaining stateMap)
      have localShape' : (data.toyCutOutput wf actualC true).incidence.PieceIsTwo
          Finset.univ Finset.univ ↔ M.PieceIsTwo st.remaining C := by
        exact localShape.trans (by rw [atoms])
      have later := ih' (data.toyCutMacroExecution wf actualC inner).2
        (data.toyCutMacroExecution_wellFormed wf actualC inner).2
        (M.toyCutStateTransition st.remaining stateMap allC wf op.atoms)
      have localOutput : List.Forall₂
          (fun output entry => output.incidence.PieceIsTwo Finset.univ Finset.univ ↔
            M.PieceIsTwo entry.1.remaining entry.2)
          (data.toyCutMacroExecution wf actualC inner).1 [(st, C)] := by
        simp only [inner, refinement, List.dropLast_singleton, List.map_nil,
          MoleculeData.toyCutMacroExecution_nil]
        exact List.Forall₂.cons localShape' List.Forall₂.nil
      rw [toyCutMainActions, dite_eq_right hop]
      simpa [empty, actualC, inner] using List.rel_append localOutput later

theorem section15OptionOneCount_filter_nonempty
    (P : Finset M.Atom → Finset M.Atom → Prop) (nonempty : ∀ S, ¬ P S ∅)
    (steps : List (UpState M × Finset M.Atom)) :
    ((steps.filter fun entry => decide (entry.2 ≠ ∅)).filter
      fun entry => P entry.1.remaining entry.2).length = M.toyUpCount P steps := by
  unfold toyUpCount
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro entry _
  by_cases empty : entry.2 = ∅
  · simp [empty, nonempty]
  · simp [empty]

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

/-- The exact actual Option 1 central-UP output count, before physical
goodness classification or any weak test is introduced. -/
theorem section15OptionOne_actual_two_add_a_count (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (noTwo : data.incidence.NoTwoOvSegments)
    (full : data.incidence.IsFull)
    (connected : (data.incidence.bondSimpleGraph Finset.univ).Preconnected)
    (nonempty : (Finset.univ : Finset data.incidence.Atom).Nonempty) :
    (section15ActualOutputCount (fun R => R.PieceIsTwo Finset.univ Finset.univ)
      (data.section15ActualSweep wf allC .up).outputs : ℤ) +
      section15ActualOutputCount (fun R => R.PieceIsThirtyThreeA Finset.univ Finset.univ)
        (data.section15ActualSweep wf allC .up).outputs =
      data.incidence.recollisionNumber wf.linePathWellFormed.bondOrientation Finset.univ := by
  obtain ⟨steps, fin, run, done, paired⟩ := (data.section15SweepActions_spec wf .up).1
  let M := data.incidence
  have twos := run.section15_actual_output_twos wf.linePathWellFormed allC paired
    M.toyUp_initial_invariant data wf M.toyCutInitialStateMap
  have shapes := run.section15_actual_output_shapes wf.linePathWellFormed allC paired
    M.toyUp_initial_invariant data wf M.toyCutInitialStateMap
  have twoCount := section15ActualOutputCount_eq_of_forall₂
    (fun R => R.PieceIsTwo Finset.univ Finset.univ)
    (fun entry : UpState M × Finset M.Atom => M.PieceIsTwo entry.1.remaining entry.2) twos
  have aCount := section15ActualOutputCount_eq_of_forall₂
    (fun R => R.PieceIsThirtyThreeA Finset.univ Finset.univ)
    (fun entry : UpState M × Finset M.Atom => M.PieceIsThirtyThreeA entry.1.remaining entry.2)
    (shapes.imp (fun _ _ shape => shape.2.2.2.1))
  rw [M.section15OptionOneCount_filter_nonempty _ (by
    intro S h; have := M.card_eq_one_of_pieceIsTwo h; simp at this)] at twoCount
  rw [M.section15OptionOneCount_filter_nonempty _ (by
    intro S h; have := M.card_eq_two_of_pieceIsThirtyThree h.1; simp at this)] at aCount
  have noTop : M.NoCTopFixedEnd := fun p _ _ => M.isFull_iff_no_fixedEnd.mp full _
  have pairCount := run.section15_pair_count_eq_a_count wf.linePathWellFormed wf.parentAcyclic
    allC wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts noTwo
    M.toyUp_initial_invariant (M.monoProperty_initialUpState noTop)
  dsimp only [M, initialUpState] at twoCount aCount
  rw [data.section15ActualSweep_outputs wf allC .up, twoCount, aCount, ← pairCount]
  exact run.section15_two_add_pair_eq_rank wf.linePathWellFormed wf.parentAcyclic allC
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts noTwo full connected nonempty done

end
end Boltzmann.Molecule.MoleculeData
