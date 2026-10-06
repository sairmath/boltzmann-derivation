module

public import Boltzmann.Molecule.Cutting.Section15TransCentralActual

/-!
# Proposition 15.6 central counts on actual complete outputs

Locked source: arXiv:2408.07818v3, printed page 182. The previously proved
central source counts are transported to the very complete output list
returned by the implementation. The source half and integer recollision
number are unchanged. The terminal sweeps are handled separately, and
physical goodness is not inferred from the A-type incidence shape.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

/-- Count transport for the actual replay, after proving the relevant
source shape equivalence and its exclusion on empty bookkeeping cuts. -/
theorem Section15TransDnRun.actual_replay_shape_count
    (path : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {A Q : Finset M.Atom} {st fin : M.Section15TransState}
    {steps : List (M.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransDnRun A Q st steps fin)
    (inv : M.Section15TransInvariant A st)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece st.remaining st.remaining).ToyCutIncidenceMap data.incidence)
    (P : RawIncidence → Prop) (piece : Finset M.Atom → Finset M.Atom → Prop)
    (transport : ∀ output S C, M.Section15TransOutputShapes output S C →
      (P output.incidence ↔ piece S C))
    (nonempty : ∀ S, ¬ piece S ∅) :
    section15ActualOutputCount P
      (M.section15TransDn_actual_replay hC run data wf stateMap).outputs =
        M.section15TransCount piece steps := by
  have paired := run.actual_replay_output_shapes path hC inv data wf stateMap
  have eq := section15ActualOutputCount_eq_of_forall₂ P
    (fun entry : M.Section15TransState × Finset M.Atom => piece entry.1.remaining entry.2)
    (paired.imp (fun output entry shapes => transport output _ _ shapes))
  exact eq.trans (section15TransCount_filter_nonempty piece nonempty steps)

theorem Section15TransDnRun.actual_replay_four_count
    (path : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {A Q : Finset M.Atom} {st fin : M.Section15TransState}
    {steps : List (M.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransDnRun A Q st steps fin)
    (inv : M.Section15TransInvariant A st)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece st.remaining st.remaining).ToyCutIncidenceMap data.incidence) :
    section15ActualOutputCount (fun R => R.PieceIsFour Finset.univ Finset.univ)
      (M.section15TransDn_actual_replay hC run data wf stateMap).outputs =
        M.section15TransCount M.PieceIsFour steps := by
  apply run.actual_replay_shape_count path hC inv data wf stateMap
    (fun R => R.PieceIsFour Finset.univ Finset.univ) M.PieceIsFour
    (fun _ _ _ shapes => shapes.2.1)
  intro S shape
  have card := M.card_eq_one_of_pieceIsFour shape
  simp at card

theorem Section15TransDnRun.actual_replay_thirtyThreeA_count
    (path : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {A Q : Finset M.Atom} {st fin : M.Section15TransState}
    {steps : List (M.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransDnRun A Q st steps fin)
    (inv : M.Section15TransInvariant A st)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece st.remaining st.remaining).ToyCutIncidenceMap data.incidence) :
    section15ActualOutputCount (fun R => R.PieceIsThirtyThreeA Finset.univ Finset.univ)
      (M.section15TransDn_actual_replay hC run data wf stateMap).outputs =
        M.section15TransCount M.PieceIsThirtyThreeA steps := by
  apply run.actual_replay_shape_count path hC inv data wf stateMap
    (fun R => R.PieceIsThirtyThreeA Finset.univ Finset.univ) M.PieceIsThirtyThreeA
    (fun _ _ _ shapes => shapes.2.2.2.1)
  intro S shape
  have card := M.card_eq_two_of_pieceIsThirtyThree shape.1
  simp at card

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData

noncomputable section
attribute [local instance] Classical.propDecidable

/-- The original full molecule's actual central output list has exactly
one four, the printed A-pair lower bound, and no B or forty-four outputs.
All structural prerequisites are displayed; no goodness certificate is used. -/
theorem section15TransDn_initial_actual_summary (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule)
    (orientation : data.incidence.BondOrientationWellFormed)
    (full : data.incidence.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
    {A : Finset data.incidence.Atom} (w : data.incidence.Section15TransversalWitness A)
    (nonempty : A.Nonempty) (connected : (data.incidence.bondSimpleGraph A).Preconnected)
    {fin : data.incidence.Section15TransState}
    {steps : List (data.incidence.Section15TransState × Finset data.incidence.Atom)}
    (run : data.incidence.Section15TransDnPrefixRun orientation A
      data.incidence.section15InitialTransState steps fin)
    (exhausted : A ∩ fin.remaining = ∅) :
    (∀ output ∈ (data.section15TransDn_initial_actual_replay wf allC run).outputs,
      output.incidence.PieceIsElementary Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFortyFour Finset.univ Finset.univ) ∧
    RawIncidence.section15ActualOutputCount (fun R => R.PieceIsFour Finset.univ Finset.univ)
      (data.section15TransDn_initial_actual_replay wf allC run).outputs = 1 ∧
    ((data.incidence.section15XPlusZero orientation A).card : ℚ) / 2 -
      data.incidence.recollisionNumber orientation A - 1 ≤
      (RawIncidence.section15ActualOutputCount
        (fun R => R.PieceIsThirtyThreeA Finset.univ Finset.univ)
        (data.section15TransDn_initial_actual_replay wf allC run).outputs : ℚ) := by
  let M := data.incidence
  have fixed := RawIncidence.section15Trans_initial_fixedInvariant w full
  have shapes := run.actual_replay_output_shapes wf.linePathWellFormed allC fixed.carrier
    data wf M.toyCutInitialStateMap
  have four := run.actual_replay_four_count wf.linePathWellFormed allC fixed.carrier
    data wf M.toyCutInitialStateMap
  have pairs := run.actual_replay_thirtyThreeA_count wf.linePathWellFormed allC fixed.carrier
    data wf M.toyCutInitialStateMap
  refine ⟨?_, ?_, ?_⟩
  · intro output member
    obtain ⟨entry, belongs, shape⟩ := RawIncidence.section15_list_related shapes output member
    obtain ⟨inSteps, hasAtoms⟩ := List.mem_filter.mp belongs
    have source := run.piece_shapes wf.linePathWellFormed wf.parentAcyclic allC
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts noTwo orientation fixed entry inSteps
      (Finset.nonempty_iff_ne_empty.mpr (of_decide_eq_true hasAtoms))
    have excludes := RawIncidence.section15Trans_shapes_exclude_bad_pairs source
    refine ⟨shape.1.mpr ?_, fun h => excludes.1 (shape.thirtyThreeB.mp h),
      fun h => excludes.2 (shape.2.2.2.2.mp h)⟩
    rcases source with two | three | four | pair
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inl four))
    · exact Or.inr (Or.inr (Or.inr (Or.inl pair.1)))
  · exact four.trans (run.four_count_eq_one wf.linePathWellFormed wf.parentAcyclic allC
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts orientation full w nonempty connected exhausted)
  · change _ ≤ (RawIncidence.section15ActualOutputCount _
      (M.section15TransDn_actual_replay allC run data wf M.toyCutInitialStateMap).outputs : ℚ)
    rw [pairs]
    exact run.central_thirtyThreeA_lower_bound wf.linePathWellFormed wf.parentAcyclic allC
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts noTwo orientation full w
      nonempty connected exhausted

end
end Boltzmann.Molecule.MoleculeData
