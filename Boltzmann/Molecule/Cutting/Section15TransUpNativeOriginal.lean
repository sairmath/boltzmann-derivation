module

public import Boltzmann.Molecule.Cutting.Section15TransOriginalTraceShapes
public import Boltzmann.Molecule.Cutting.Section15TransUpCounts

/-!
# Original-incidence records extracted from actual TRANSUP

Source: Definition 15.5 and Proposition 15.6. Only the finite control
states are reversed. Their literal surviving sets and nonempty cuts form
an original-incidence trace and correspond positionwise to the SAME
unreversed actual replay. The elementary and exceptional-shape facts are
derived from the original source invariants, not final count assumptions.
No physical molecule, layer, reader or support is reversed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

theorem section15TransUp_native_originalTrace
    {A Q : Finset M.Atom} {st fin : M.toyReverse.Section15TransState}
    {steps : List (M.toyReverse.Section15TransState × Finset M.Atom)}
    (run : M.toyReverse.Section15TransDnRun A Q st steps fin)
    (inv : M.toyReverse.Section15TransInvariant A st) :
    M.Section15OptionOneOriginalTrace st.remaining
      (M.toyReverse.section15TransOriginalRecords steps) fin.remaining := by
  induction run with
  | nil st => exact Section15OptionOneOriginalTrace.nil (M := M) st.remaining
  | @cons st next fin C steps step tail ih =>
    have later := ih (step.invariant inv)
    rw [step.remaining_eq] at later
    by_cases empty : C = ∅
    · simp only [empty, Finset.sdiff_empty] at later
      simpa [section15TransOriginalRecords, empty] using later
    · have whole := Section15OptionOneOriginalTrace.cons (M := M) (step.cut_subset inv) later
      simpa [section15TransOriginalRecords, empty] using whole

def section15TransUp_native_originalExtraction
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    {A Q : Finset M.Atom} {st fin : M.toyReverse.Section15TransState}
    {steps : List (M.toyReverse.Section15TransState × Finset M.Atom)}
    (run : M.toyReverse.Section15TransDnRun A Q st steps fin)
    (inv : M.toyReverse.Section15TransInvariant A st)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece st.remaining st.remaining).ToyCutIncidenceMap data.incidence) :
    M.Section15GrowthOriginalExtraction st.remaining fin.remaining
      (M.section15TransUp_actual_replay allC run data wf stateMap).outputs where
  records := M.toyReverse.section15TransOriginalRecords steps
  trace := section15TransUp_native_originalTrace run inv
  shapes := List.forall₂_map_right_iff.mpr
    (M.section15TransUpRun_actual_replay_output_shapes path allC run inv data wf stateMap)

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

/-- The original complete source supplies its initial map and invariant. -/
def section15TransUp_native_originalExtraction (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule)
    {A Q : Finset data.incidence.Atom} {fin : data.incidence.toyReverse.Section15TransState}
    {steps : List (data.incidence.toyReverse.Section15TransState × Finset data.incidence.Atom)}
    (run : data.incidence.toyReverse.Section15TransDnRun A Q
      data.incidence.toyReverse.section15InitialTransState steps fin) :
    data.incidence.Section15GrowthOriginalExtraction Finset.univ fin.remaining
      (data.incidence.section15TransUp_actual_replay allC run data wf data.incidence.toyCutInitialStateMap).outputs :=
  RawIncidence.section15TransUp_native_originalExtraction wf.linePathWellFormed allC run
    (data.incidence.toyReverse.section15InitialTransState_invariant A)
    data wf data.incidence.toyCutInitialStateMap

/-- Source-derived elementary records, exceptional exclusions and positive
degrees on the original physical incidence. -/
theorem section15TransUp_native_originalExtraction_spec (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule) (full : data.incidence.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments)
    (orientation : data.incidence.BondOrientationWellFormed)
    {A : Finset data.incidence.Atom} (w : data.incidence.Section15TransversalWitness A)
    {fin : data.incidence.toyReverse.Section15TransState}
    {steps : List (data.incidence.toyReverse.Section15TransState × Finset data.incidence.Atom)}
    (run : data.incidence.Section15TransUpPrefixRun orientation A
      data.incidence.toyReverse.section15InitialTransState steps fin) :
    let extraction := data.section15TransUp_native_originalExtraction wf allC run
    (∀ entry ∈ extraction.records, data.incidence.PieceIsElementary entry.1 entry.2 ∧
      ¬ data.incidence.PieceIsThirtyThreeB entry.1 entry.2 ∧
      ¬ data.incidence.PieceIsFortyFour entry.1 entry.2) ∧
      (∀ entry ∈ extraction.records, ∀ q ∈ entry.2,
        0 < data.incidence.pieceDegree entry.1 entry.2 q) := by
  have shapes : ∀ entry ∈ data.incidence.toyReverse.section15TransOriginalRecords steps,
      data.incidence.PieceIsElementary entry.1 entry.2 ∧
      ¬ data.incidence.PieceIsThirtyThreeB entry.1 entry.2 ∧
      ¬ data.incidence.PieceIsFortyFour entry.1 entry.2 := by
    intro entry member
    change entry ∈ (steps.filter fun item => decide (item.2 ≠ ∅)).map
      (fun item => (item.1.remaining, item.2)) at member
    obtain ⟨actual, inside, rfl⟩ := List.mem_map.mp member
    obtain ⟨inSteps, nonempty⟩ := List.mem_filter.mp inside
    have source := data.incidence.section15TransUp_prefix_piece_shapes wf.linePathWellFormed
      wf.parentAcyclic allC wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts noTwo orientation
      full w run actual inSteps (Finset.nonempty_iff_ne_empty.mpr (of_decide_eq_true nonempty))
    refine ⟨?_, section15Trans_shapes_exclude_bad_pairs source⟩
    rcases source with two | three | four | pair
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inl four))
    · exact Or.inr (Or.inr (Or.inr (Or.inl pair.1)))
  exact ⟨shapes, fun entry member q contains =>
    section15_elementary_degree_positive (shapes entry member).1 contains (q := q)⟩

end
end Boltzmann.Molecule.MoleculeData
