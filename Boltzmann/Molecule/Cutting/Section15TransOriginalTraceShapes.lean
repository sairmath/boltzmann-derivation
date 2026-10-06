module

public import Boltzmann.Molecule.Cutting.Section15TransOriginalTraceCore
public import Boltzmann.Molecule.Cutting.Section15RepairedATraceShapes

/-!
# Original elementary records in the TRANSDN central prefix

Source: Definition 15.5(1)--(3) and Proposition 15.6, page 182.
The previously proved fixed-end invariant supplies Two/Three/Four/33A
shapes for the exact filtered original records. Hence their positive
piece degrees and exclusion of 33B/44 are derived, not supplied as a trace
certificate. The full-input wrapper constructs the initial invariant.
Only the actual central replay is covered; terminal sweeps and physical
Good classification are deliberately separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

theorem Section15TransDnRun.original_records_shapes
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} {w : M.Section15TransversalWitness A}
    {st fin : M.Section15TransState} {anchor : Finset M.Atom}
    {steps : List (M.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransDnPrefixRun orientation A st steps fin)
    (inv : Section15TransFixedInvariant w st anchor) :
    ∀ entry ∈ M.section15TransOriginalRecords steps,
      M.PieceIsElementary entry.1 entry.2 ∧
      ¬ M.PieceIsThirtyThreeB entry.1 entry.2 ∧ ¬ M.PieceIsFortyFour entry.1 entry.2 := by
  intro entry member
  obtain ⟨old, inside, rfl⟩ := List.mem_map.mp member
  have filtered := List.mem_filter.mp inside
  have nonempty : old.2.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (of_decide_eq_true filtered.2)
  have shapes := run.piece_shapes path acyclic allC top bottom noTwo orientation inv
    old filtered.1 nonempty
  refine ⟨?_, section15Trans_shapes_exclude_bad_pairs shapes⟩
  rcases shapes with two | three | four | pair
  · exact M.pieceIsElementary_of_pieceIsTwo two
  · exact M.pieceIsElementary_of_pieceIsThree three
  · exact M.pieceIsElementary_of_pieceIsFour four
  · exact M.pieceIsElementary_of_pieceIsThirtyThree pair.1

theorem Section15TransDnRun.original_records_positive
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} {w : M.Section15TransversalWitness A}
    {st fin : M.Section15TransState} {anchor : Finset M.Atom}
    {steps : List (M.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransDnPrefixRun orientation A st steps fin)
    (inv : Section15TransFixedInvariant w st anchor) :
    ∀ entry ∈ M.section15TransOriginalRecords steps, ∀ q ∈ entry.2,
      0 < M.pieceDegree entry.1 entry.2 q := by
  intro entry member q inside
  exact M.section15_elementary_degree_positive
    (run.original_records_shapes path acyclic allC top bottom noTwo orientation inv entry member).1 inside

/-- Original shapes and positive degrees belong to the extraction from
this very replay, even when it begins in an intermediate current state. -/
theorem Section15TransDnRun.originalExtraction_spec
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} {w : M.Section15TransversalWitness A}
    {st fin : M.Section15TransState} {anchor : Finset M.Atom}
    {steps : List (M.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransDnPrefixRun orientation A st steps fin)
    (inv : Section15TransFixedInvariant w st anchor)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece st.remaining st.remaining).ToyCutIncidenceMap data.incidence) :
    let extraction := run.originalExtraction path allC inv.carrier data wf stateMap
    (∀ entry ∈ extraction.records, M.PieceIsElementary entry.1 entry.2 ∧
      ¬ M.PieceIsThirtyThreeB entry.1 entry.2 ∧ ¬ M.PieceIsFortyFour entry.1 entry.2) ∧
      (∀ entry ∈ extraction.records, ∀ q ∈ entry.2, 0 < M.pieceDegree entry.1 entry.2 q) :=
  ⟨run.original_records_shapes path acyclic allC top bottom noTwo orientation inv,
    run.original_records_positive path acyclic allC top bottom noTwo orientation inv⟩

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open RawIncidence

/-- Fullness establishes the source invariant for the original complete
input. No elementary, exceptional-shape or positive-degree premise is
added to the original central-prefix run. -/
theorem section15TransDn_originalExtraction_spec (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule) (full : data.incidence.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments)
    (orientation : data.incidence.BondOrientationWellFormed)
    {A : Finset data.incidence.Atom} (w : data.incidence.Section15TransversalWitness A)
    {fin : data.incidence.Section15TransState}
    {steps : List (data.incidence.Section15TransState × Finset data.incidence.Atom)}
    (run : data.incidence.Section15TransDnPrefixRun orientation A
      data.incidence.section15InitialTransState steps fin) :
    let extraction := data.section15TransDn_originalExtraction wf allC run
    (∀ entry ∈ extraction.records, data.incidence.PieceIsElementary entry.1 entry.2 ∧
      ¬ data.incidence.PieceIsThirtyThreeB entry.1 entry.2 ∧
      ¬ data.incidence.PieceIsFortyFour entry.1 entry.2) ∧
      (∀ entry ∈ extraction.records, ∀ q ∈ entry.2,
        0 < data.incidence.pieceDegree entry.1 entry.2 q) :=
  run.originalExtraction_spec wf.linePathWellFormed wf.parentAcyclic allC
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts noTwo orientation
    (RawIncidence.section15Trans_initial_fixedInvariant w full)
    data wf data.incidence.toyCutInitialStateMap

end
end Boltzmann.Molecule.MoleculeData
