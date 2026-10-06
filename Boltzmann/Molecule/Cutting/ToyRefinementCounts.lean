module

public import Boltzmann.Molecule.Cutting.ToyRefinementEntries
public import Boltzmann.Molecule.Cutting.ToyRefinementDegree

/-!
# Actual nested output shapes and counters of toy main actions

Each macro is first realized as a free piece of its current state. Its
chronological internal cuts use that piece's actual survivor states. Shape
and count agreement follow from the proved pointwise port transport at
each list position, before any counters are summed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The actual chronological refinement inside the macro cut free from the
displayed current state, on the existing realized free-piece carrier. -/
noncomputable def ToyMainAction.nestedEntries (op : ToyMainAction M) (st : UpState M) :
    List ((M.toyRefinementPiece st.remaining op.atoms).UpState ×
      Finset (M.toyRefinementPiece st.remaining op.atoms).Atom) :=
  toyRefinementEntries (M.toyRefinementState st.remaining op.atoms st)
    (op.refinement.map (M.toyRefinementAtoms op.atoms))

/-- Every original ordered refinement record maps to its actual internal
free-piece record, with the same list position and original atom identities. -/
theorem ToyMainAction.nestedEntries_eq_map (op : ToyMainAction M) (st : UpState M) :
    op.nestedEntries st = (op.entries st).map
      (fun entry => (M.toyRefinementState st.remaining op.atoms entry.1,
        M.toyRefinementAtoms op.atoms entry.2)) :=
  (M.toyRefinementEntries_transport st.remaining op.atoms st op.refinement).symm

/-- Original-identity pullback commutes with the entire ordered sequence of cuts. -/
theorem toyRefinementAtoms_foldl (M : RawIncidence) (A R : Finset M.Atom)
    (pieces : List (Finset M.Atom)) :
    M.toyRefinementAtoms A (pieces.foldl (fun T C => T \ C) R) =
      (pieces.map (M.toyRefinementAtoms A)).foldl (fun T C => T \ C)
        (M.toyRefinementAtoms A R) := by
  induction pieces generalizing R with
  | nil => rfl
  | cons C rest ih =>
      simp only [List.foldl_cons, List.map_cons]
      rw [ih, M.toyRefinementAtoms_sdiff]

/-- Refining a source macro leaves no atom inside that actual freed macro.
This is the internal survivor statement, distinct from the outer S\A state. -/
theorem ToyMainAction.nested_remaining_empty (op : ToyMainAction M)
    {S : Finset M.Atom} (hAS : op.atoms ⊆ S) :
    (op.refinement.map (M.toyRefinementAtoms op.atoms)).foldl
      (fun T C => T \ C) (Finset.univ : Finset (M.toyRefinementPiece S op.atoms).Atom) = ∅ := by
  rw [← M.toyRefinementAtoms_eq_univ hAS, ← M.toyRefinementAtoms_foldl,
    op.refinement_remaining]
  ext n
  simp only [M.mem_toyRefinementAtoms, Finset.mem_sdiff, Finset.notMem_empty,
    iff_false, not_and]
  intro _ hn
  exact hn (M.toyFreeAtomEquiv op.atoms n).2

/-- At every actual legal main-action refinement position, the nested and
ambient descriptions have exactly the same elementary, `{4}` and `{33}`
shape predicates. -/
theorem ToyMainStep.refinement_nested_shapes
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {kind : ToyMainKind} {U D X : Finset M.Atom}
    {st st' : ToyMainState M} {op : ToyMainAction M}
    (h : M.ToyMainStep kind U D X st op st') (hdis : Disjoint U D)
    (hf : st.up.focus ⊆ st.up.remaining ∩ U) :
    ∀ entry ∈ op.entries st.up,
      ((M.toyRefinementPiece st.up.remaining op.atoms).PieceIsElementary
          (M.toyRefinementState st.up.remaining op.atoms entry.1).remaining
          (M.toyRefinementAtoms op.atoms entry.2) ↔
        M.PieceIsElementary entry.1.remaining entry.2) ∧
      ((M.toyRefinementPiece st.up.remaining op.atoms).PieceIsFour
          (M.toyRefinementState st.up.remaining op.atoms entry.1).remaining
          (M.toyRefinementAtoms op.atoms entry.2) ↔
        M.PieceIsFour entry.1.remaining entry.2) ∧
      ((M.toyRefinementPiece st.up.remaining op.atoms).PieceIsThirtyThree
          (M.toyRefinementState st.up.remaining op.atoms entry.1).remaining
          (M.toyRefinementAtoms op.atoms entry.2) ↔
        M.PieceIsThirtyThree entry.1.remaining entry.2) := by
  intro entry he
  obtain ⟨B, hB, hrem, hcut⟩ := M.toyRefinementEntries_position st.up op.refinement
    op.refinement_subset (h.refinement_pairwise hdis hf) entry he
  have hAS := h.atoms_subset hf
  dsimp only [toyRefinementState]
  rw [hrem, M.toyRefinementAtoms_remaining hAS B]
  exact ⟨M.toyRefinementPiece_nested_elementary hpath hC hAS hB hcut,
    M.toyRefinementPiece_nested_four hpath hC hAS hB hcut,
    M.toyRefinementPiece_nested_thirtyThree hpath hC hAS hB hcut⟩

/-- Actual nested free-piece counters equal the existing ambient ordered
counters, by the shape equality of every individual recorded output. -/
theorem ToyMainStep.refinement_nested_counts
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {kind : ToyMainKind} {U D X : Finset M.Atom}
    {st st' : ToyMainState M} {op : ToyMainAction M}
    (h : M.ToyMainStep kind U D X st op st') (hdis : Disjoint U D)
    (hf : st.up.focus ⊆ st.up.remaining ∩ U) :
    (M.toyRefinementPiece st.up.remaining op.atoms).toyUpCount
        (M.toyRefinementPiece st.up.remaining op.atoms).PieceIsFour (op.nestedEntries st.up) =
      M.toyUpCount M.PieceIsFour (op.entries st.up) ∧
    (M.toyRefinementPiece st.up.remaining op.atoms).toyUpCount
        (M.toyRefinementPiece st.up.remaining op.atoms).PieceIsThirtyThree (op.nestedEntries st.up) =
      M.toyUpCount M.PieceIsThirtyThree (op.entries st.up) := by
  have hshape := h.refinement_nested_shapes hpath hC hdis hf
  rw [op.nestedEntries_eq_map]
  constructor
  · unfold toyUpCount
    rw [List.filter_map, List.length_map]
    apply congrArg List.length
    apply List.filter_congr
    intro entry he
    exact decide_eq_decide.mpr (hshape entry he).2.1
  · unfold toyUpCount
    rw [List.filter_map, List.length_map]
    apply congrArg List.length
    apply List.filter_congr
    intro entry he
    exact decide_eq_decide.mpr (hshape entry he).2.2

/-- The exact shape counts already established for a legal source macro
therefore count its actual nested free-piece outputs. -/
theorem ToyMainStep.actual_refinement_counts
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {kind : ToyMainKind} {U D X : Finset M.Atom}
    {st st' : ToyMainState M} {op : ToyMainAction M}
    (h : M.ToyMainStep kind U D X st op st') (hdis : Disjoint U D)
    (hf : st.up.focus ⊆ st.up.remaining ∩ U)
    (hupper3 : ∀ n m, op = .upperPair n m → M.degreeIn st.up.remaining n = 3) :
    (M.toyRefinementPiece st.up.remaining op.atoms).toyUpCount
        (M.toyRefinementPiece st.up.remaining op.atoms).PieceIsThirtyThree (op.nestedEntries st.up) =
        (if op.isPairOrGreedy then 1 else 0) ∧
      (M.toyRefinementPiece st.up.remaining op.atoms).toyUpCount
        (M.toyRefinementPiece st.up.remaining op.atoms).PieceIsFour (op.nestedEntries st.up) =
        (if op.isFourEvent st.up then 1 else 0) := by
  have hcounts := h.refinement_nested_counts hpath hC hdis hf
  rw [hcounts.1, hcounts.2]
  exact h.refinement_counts hpath hacyclic hC h104 hdis hf hupper3

end Boltzmann.Molecule.RawIncidence
