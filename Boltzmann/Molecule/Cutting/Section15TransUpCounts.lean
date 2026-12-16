module

public import Boltzmann.Molecule.Cutting.Section15TransUpActual
public import Boltzmann.Molecule.Cutting.Section15TransCentralCount
public import Boltzmann.Molecule.Cutting.Section15TransFinalNoTwo
public import Boltzmann.Molecule.Cutting.ToyReverseComponents

/-!
# Actual TRANSUP central correspondence and original count bounds

Locked source: arXiv:2408.07818v3, Definition 15.5 and Proposition 15.6,
printed page 182. Only the central control relation is reversed. Every
actual emitted molecule, free/fixed operation, source atom, and source bond
in this file belongs to the original unreversed execution. An explicit
positionwise correspondence is proved for that actual output list.

The charging set is the fixed original `XMinusZero(A)`, and the original
integer recollision number and factor one half are unchanged. Reversal
of the source rank is proved using the same bond identities and the
atom-preserving component equivalence. Structural no-two remains an
explicit source premise, and A-type shape is not physical goodness.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

private theorem result_cast_outputs {S T : Finset M.Atom}
    (h : S = T) (ht : M.ToyCutMainResult T = M.ToyCutMainResult S)
    (result : M.ToyCutMainResult S) : (ht.mpr result).outputs = result.outputs := by
  subst T
  rfl

private theorem result_transport_outputs {S T : Finset M.Atom}
    (h : S = T) (result : M.ToyCutMainResult S) :
    (h ▸ result).outputs = result.outputs := by
  subst T
  rfl

private theorem result_transport_remainder {S T : Finset M.Atom}
    (h : S = T) (result : M.ToyCutMainResult S) :
    (h ▸ result).remainder = result.remainder := by
  subst T
  rfl

/-- Unreversed unsplit actions preserve the original output shapes along
the reversed selection relation; no reversed output data is constructed. -/
theorem section15TransUpRun_actual_action_output_shapes
    (path : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {A Q : Finset M.Atom} {st fin : M.toyReverse.Section15TransState}
    {steps : List (M.toyReverse.Section15TransState × Finset M.Atom)}
    (run : M.toyReverse.Section15TransDnRun A Q st steps fin)
    (inv : M.toyReverse.Section15TransInvariant A st)
    (ops : List (ToyMainAction M))
    (atoms : ops.map ToyMainAction.atoms = steps.map Prod.snd)
    (unsplit : ∀ op ∈ ops, op = .bookkeeping ∨ op.refinement = [op.atoms])
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece st.remaining st.remaining).ToyCutIncidenceMap data.incidence) :
    List.Forall₂ (fun output entry =>
      M.Section15TransOutputShapes output entry.1.remaining entry.2)
      (M.toyCutMainActions hC st.remaining data wf stateMap ops).outputs
      (steps.filter fun entry => decide (entry.2 ≠ ∅)) := by
  revert data
  revert ops
  revert inv
  induction run with
  | nil st =>
      intro inv ops atoms unsplit data wf stateMap
      have empty : ops = [] := by simpa using atoms
      subst ops
      simp only [toyCutMainActions, List.filter_nil]
      exact List.Forall₂.nil
  | @cons st next fin C steps step tail ih =>
      intro inv ops atoms unsplit data wf stateMap
      have nonempty : ops ≠ [] := by
        intro empty
        simp [empty] at atoms
      obtain ⟨op, ops, rfl⟩ := List.exists_cons_of_ne_nil nonempty
      have paired := List.cons.inj (by simpa only [List.map_cons] using atoms)
      have hatoms : op.atoms = C := paired.1
      have remaining := paired.2
      have laterUnsplit : ∀ action ∈ ops,
          action = .bookkeeping ∨ action.refinement = [action.atoms] :=
        fun action member => unsplit action (List.mem_cons_of_mem op member)
      have ih' := ih (step.invariant inv) ops remaining laterUnsplit
      by_cases empty : C = ∅
      · have hop := hatoms.trans empty
        have hremain : next.remaining = st.remaining := by
          simpa only [empty, Finset.sdiff_empty] using step.remaining_eq
        rw [hremain] at ih'
        have hfold : ops.foldl (fun S op => S \ op.atoms) st.remaining =
            (op :: ops).foldl (fun S op => S \ op.atoms) st.remaining := by
          simp only [List.foldl_cons, hop, Finset.sdiff_empty]
        rw [toyCutMainActions, dite_eq_left hop]
        rw [result_cast_outputs (M := M) hfold (congrArg M.ToyCutMainResult hfold.symm)]
        simpa [empty] using ih' data wf stateMap
      · have hop : op.atoms ≠ ∅ := fun h => empty (hatoms.symm.trans h)
        have href : op.refinement = [C] := by
          rcases unsplit op List.mem_cons_self with equal | refined
          · subst op
            exact False.elim (hop rfl)
          · simpa only [hatoms] using refined
        have localShape := M.section15Trans_actual_free_shapes st.remaining stateMap
          path hC wf C (step.cut_subset inv)
        rw [step.remaining_eq, ← hatoms] at ih'
        let actualC := M.toyCutStateSelection st.remaining stateMap op.atoms
        let inner := op.refinement.dropLast.map (M.toyCutStateSelection st.remaining stateMap)
        have later := ih' (data.toyCutMacroExecution wf actualC inner).2
          (data.toyCutMacroExecution_wellFormed wf actualC inner).2
          (M.toyCutStateTransition st.remaining stateMap hC wf op.atoms)
        have hlocal : List.Forall₂
            (fun output entry => M.Section15TransOutputShapes output entry.1.remaining entry.2)
            (data.toyCutMacroExecution wf actualC inner).1 [(st, C)] := by
          simp only [inner, href, List.dropLast_singleton, List.map_nil,
            MoleculeData.toyCutMacroExecution_nil]
          exact List.Forall₂.cons (by simpa only [actualC, hatoms] using localShape) List.Forall₂.nil
        rw [toyCutMainActions, dite_eq_right hop]
        simpa [empty, actualC, inner] using List.rel_append hlocal later

/-- The precise existing original-data replay has this correspondence,
not merely another replay of a reversed molecule with the same counts. -/
theorem section15TransUpRun_actual_replay_output_shapes
    (path : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {A Q : Finset M.Atom} {st fin : M.toyReverse.Section15TransState}
    {steps : List (M.toyReverse.Section15TransState × Finset M.Atom)}
    (run : M.toyReverse.Section15TransDnRun A Q st steps fin)
    (inv : M.toyReverse.Section15TransInvariant A st)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece st.remaining st.remaining).ToyCutIncidenceMap data.incidence) :
    List.Forall₂ (fun output entry =>
      M.Section15TransOutputShapes output entry.1.remaining entry.2)
      (M.section15TransUp_actual_replay hC run data wf stateMap).outputs
      (steps.filter fun entry => decide (entry.2 ≠ ∅)) := by
  have specs := Classical.choose_spec (section15TransUpRun_exists_original_actions run)
  have paired := M.section15TransUpRun_actual_action_output_shapes path hC run inv
    (Classical.choose (section15TransUpRun_exists_original_actions run)) specs.1 specs.2 data wf stateMap
  unfold section15TransUp_actual_replay
  rw [result_transport_outputs]
  exact paired

/-- Actual original replay count transport retains multiplicities and
removes only empty control transitions. -/
theorem section15TransUpRun_actual_replay_shape_count
    (path : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {A Q : Finset M.Atom} {st fin : M.toyReverse.Section15TransState}
    {steps : List (M.toyReverse.Section15TransState × Finset M.Atom)}
    (run : M.toyReverse.Section15TransDnRun A Q st steps fin)
    (inv : M.toyReverse.Section15TransInvariant A st)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece st.remaining st.remaining).ToyCutIncidenceMap data.incidence)
    (P : RawIncidence → Prop) (piece : Finset M.Atom → Finset M.Atom → Prop)
    (transport : ∀ output S C, M.Section15TransOutputShapes output S C →
      (P output.incidence ↔ piece S C))
    (nonempty : ∀ S, ¬ piece S ∅) :
    section15ActualOutputCount P
      (M.section15TransUp_actual_replay hC run data wf stateMap).outputs =
        M.toyReverse.section15TransCount piece steps := by
  have paired := M.section15TransUpRun_actual_replay_output_shapes path hC run inv data wf stateMap
  have eq := section15ActualOutputCount_eq_of_forall₂ P
    (fun entry : M.toyReverse.Section15TransState × Finset M.Atom => piece entry.1.remaining entry.2)
    (paired.imp (fun output entry shapes => transport output _ _ shapes))
  exact eq.trans (M.toyReverse.section15TransCount_filter_nonempty piece nonempty steps)

/-- Direction reversal keeps every original induced bond and component;
the exact integer rank is unchanged, without a simple-graph edge count. -/
theorem section15Reverse_recollisionNumber
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom) :
    M.toyReverse.recollisionNumber (M.toyReverse_bondOrientation orientation) A =
      M.recollisionNumber orientation A := by
  have bonds : M.toyReverse.bondsWithin (M.toyReverse_bondOrientation orientation) A =
      M.bondsWithin orientation A := by
    ext e
    simp only [mem_bondsWithin, M.section15Reverse_parentAtom orientation,
      M.section15Reverse_childAtom orientation, and_comm]
  have components := Fintype.card_congr (M.toyReverse_bondComponentEquiv A)
  simp only [recollisionNumber, bondNumberWithin, bondComponentNumber, bonds, components]

/-- Actual original replay retains the no-two input on its saved remainder. -/
theorem section15TransUpRun_actual_replay_remainder_noTwo
    (hC : M.IsCMolecule) {A Q : Finset M.Atom} {st fin : M.toyReverse.Section15TransState}
    {steps : List (M.toyReverse.Section15TransState × Finset M.Atom)}
    (run : M.toyReverse.Section15TransDnRun A Q st steps fin)
    (data : MoleculeData) (wf : data.WellFormed)
    (map : (M.toyRefinementPiece st.remaining st.remaining).ToyCutIncidenceMap data.incidence)
    (noTwo : data.incidence.NoTwoOvSegments) :
    (M.section15TransUp_actual_replay hC run data wf map).remainder.incidence.NoTwoOvSegments := by
  unfold section15TransUp_actual_replay
  rw [result_transport_remainder]
  exact (M.section15CutMainActions_noTwo hC st.remaining data wf map _ noTwo).2

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData

noncomputable section
attribute [local instance] Classical.propDecidable

/-- The original actual TRANSUP central outputs have the exact source
one-four count, original lower-two-connection A-pair bound, and no B/44.
The fixed charging carrier is `XMinusZero(A)` before any cut. -/
theorem section15TransUp_initial_actual_summary (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule)
    (orientation : data.incidence.BondOrientationWellFormed)
    (full : data.incidence.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
    {A : Finset data.incidence.Atom} (w : data.incidence.Section15TransversalWitness A)
    (nonempty : A.Nonempty) (connected : (data.incidence.bondSimpleGraph A).Preconnected)
    {fin : data.incidence.toyReverse.Section15TransState}
    {steps : List (data.incidence.toyReverse.Section15TransState × Finset data.incidence.Atom)}
    (run : data.incidence.Section15TransUpPrefixRun orientation A
      data.incidence.toyReverse.section15InitialTransState steps fin)
    (exhausted : A ∩ fin.remaining = ∅) :
    let outputs := (data.incidence.section15TransUp_actual_replay allC run data wf
      data.incidence.toyCutInitialStateMap).outputs
    (∀ output ∈ outputs,
      output.incidence.PieceIsElementary Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFortyFour Finset.univ Finset.univ) ∧
    RawIncidence.section15ActualOutputCount (fun R => R.PieceIsFour Finset.univ Finset.univ) outputs = 1 ∧
    ((data.incidence.section15XMinusZero orientation A).card : ℚ) / 2 -
      data.incidence.recollisionNumber orientation A - 1 ≤
      (RawIncidence.section15ActualOutputCount
        (fun R => R.PieceIsThirtyThreeA Finset.univ Finset.univ) outputs : ℚ) := by
  let M := data.incidence
  have fixed := RawIncidence.section15Trans_initial_fixedInvariant w.toyReverse full
  have shapes := M.section15TransUpRun_actual_replay_output_shapes wf.linePathWellFormed allC
    run fixed.carrier data wf M.toyCutInitialStateMap
  have four := M.section15TransUpRun_actual_replay_shape_count wf.linePathWellFormed allC
    run fixed.carrier data wf M.toyCutInitialStateMap
    (fun R => R.PieceIsFour Finset.univ Finset.univ) M.PieceIsFour
    (fun _ _ _ shape => shape.2.1)
    (fun S shape => by have card := M.card_eq_one_of_pieceIsFour shape; simp at card)
  have pairs := M.section15TransUpRun_actual_replay_shape_count wf.linePathWellFormed allC
    run fixed.carrier data wf M.toyCutInitialStateMap
    (fun R => R.PieceIsThirtyThreeA Finset.univ Finset.univ) M.PieceIsThirtyThreeA
    (fun _ _ _ shape => shape.2.2.2.1)
    (fun S shape => by have card := M.card_eq_two_of_pieceIsThirtyThree shape.1; simp at card)
  have reverseRun : M.toyReverse.Section15TransDnPrefixRun (M.toyReverse_bondOrientation orientation)
      A M.toyReverse.section15InitialTransState steps fin := by
    simpa only [RawIncidence.Section15TransDnPrefixRun, M.section15Reverse_XPlusZero orientation A] using run
  have reverseConnected : (M.toyReverse.bondSimpleGraph A).Preconnected := by
    rwa [M.toyReverse_bondSimpleGraph]
  have sourceFour := reverseRun.four_count_eq_one (M.toyReverse_linePath wf.linePathWellFormed)
    (M.toyReverse_parentAcyclic wf.parentAcyclic) allC (M.toyReverse_twoTopPorts wf.atomsHaveTwoBottomPorts)
    (M.toyReverse_twoBottomPorts wf.atomsHaveTwoTopPorts) (M.toyReverse_bondOrientation orientation)
    full w.toyReverse nonempty reverseConnected exhausted
  have sourcePairs := reverseRun.central_thirtyThreeA_lower_bound
    (M.toyReverse_linePath wf.linePathWellFormed) (M.toyReverse_parentAcyclic wf.parentAcyclic)
    allC (M.toyReverse_twoTopPorts wf.atomsHaveTwoBottomPorts)
    (M.toyReverse_twoBottomPorts wf.atomsHaveTwoTopPorts) (M.toyReverse_noTwoOvSegments noTwo)
    (M.toyReverse_bondOrientation orientation) full w.toyReverse nonempty reverseConnected exhausted
  simp only [RawIncidence.section15TransCount, M.toyReverse_pieceIsFour allC] at sourceFour
  simp only [M.section15Reverse_XPlusZero orientation A,
    RawIncidence.section15TransCount, M.toyReverse_pieceIsThirtyThreeA allC] at sourcePairs
  rw [M.section15Reverse_recollisionNumber orientation A] at sourcePairs
  refine ⟨?_, four.trans sourceFour, ?_⟩
  · intro output member
    obtain ⟨entry, belongs, shape⟩ := RawIncidence.section15_list_related shapes output member
    obtain ⟨inSteps, hasAtoms⟩ := List.mem_filter.mp belongs
    have source := M.section15TransUp_prefix_piece_shapes wf.linePathWellFormed wf.parentAcyclic allC
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts noTwo orientation full w run entry inSteps
      (Finset.nonempty_iff_ne_empty.mpr (of_decide_eq_true hasAtoms))
    have excludes := RawIncidence.section15Trans_shapes_exclude_bad_pairs source
    refine ⟨shape.1.mpr ?_, fun h => excludes.1 (shape.thirtyThreeB.mp h),
      fun h => excludes.2 (shape.2.2.2.2.mp h)⟩
    rcases source with two | three | four | pair
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inl four))
    · exact Or.inr (Or.inr (Or.inr (Or.inl pair.1)))
  · rw [pairs]
    exact sourcePairs

end
end Boltzmann.Molecule.MoleculeData
