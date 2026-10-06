module

public import Boltzmann.Molecule.Section14RootBoundaryConvention

/-!
# Original geometry under the Section 14 root boundary convention

The existing end operations preserve the actual end identities on each
side and the actual parent relation. Endpoint uniqueness proves both line
readers, hence equality of the original complete-component readers and
the connectedness needed by canonical representative transport. C/O
twisting commutes with this explicitly constructed boundary convention.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

open Classical FixedEndMarkMoleculeData

noncomputable section

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)

include connected hasAtom

private theorem admissible_root_mark :
    ∀ edge ∈ ({(M.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine uniqueRoot)).1} :
      Finset M.data.incidence.Edge),
      M.data.incidence.definition73FreeEndRetag.edgeForm edge = .nonemptyEnd .free := by
  intro edge member
  have same := Finset.mem_singleton.mp member
  have endpoint := ((M.data.incidence.isTopEnd_iff _).mp
    (M.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine uniqueRoot)).2).1
  obtain ⟨port, _, attached⟩ := (M.section14RootAtom_spec uniqueRoot connected hasAtom).1
  have nonempty := M.data.incidence.portEdge_ne_emptyEnd M.wellFormed.linePathWellFormed port
  have original : edge ∈ M.data.incidence.endEdges := same.symm ▸ endpoint
  have notEmpty : M.data.incidence.edgeForm edge ≠ .emptyEnd := by
    rw [same, ← attached]
    exact nonempty
  rcases (M.data.incidence.mem_endEdges edge).mp original with form | form | form
  · simp only [RawIncidence.definition73FreeEndRetag, form]
  · simp only [RawIncidence.definition73FreeEndRetag, form]
  · exact False.elim (notEmpty form)

/-- Every original end identity keeps its original local side. -/
theorem section14RootBoundary_isEndOnSide_iff (side : Side) (edge : M.data.incidence.Edge) :
    (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.IsEndOnSide side edge ↔
      M.data.incidence.IsEndOnSide side edge :=
  (M.data.incidence.definition73FreeEndRetag.withFixedEndMarks_isEndOnSide_iff
    {(M.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine uniqueRoot)).1}
    (admissible_root_mark M uniqueRoot connected hasAtom) side edge).trans
      (M.data.incidence.definition73FreeEndRetag_isEndOnSide_iff side edge)

/-- Both actual endpoint readers retain their original edge identities. -/
theorem section14RootBoundary_end_readers (line : M.data.incidence.Line) :
    ((M.section14RootBoundary uniqueRoot connected hasAtom).wellFormed.lineEndWellFormed.bottomEndOf line).1 =
      (M.wellFormed.lineEndWellFormed.bottomEndOf line).1 ∧
    ((M.section14RootBoundary uniqueRoot connected hasAtom).wellFormed.lineEndWellFormed.topEndOf line).1 =
      (M.wellFormed.lineEndWellFormed.topEndOf line).1 := by
  let target := M.section14RootBoundary uniqueRoot connected hasAtom
  constructor
  · apply (M.wellFormed.lineEndWellFormed.existsUnique_bottomEnd line).unique
    · exact ⟨(M.section14RootBoundary_isEndOnSide_iff uniqueRoot connected hasAtom .bottom _).mp
        (target.wellFormed.lineEndWellFormed.bottomEndOf line).2,
        target.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf line⟩
    · exact ⟨(M.wellFormed.lineEndWellFormed.bottomEndOf line).2,
        M.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf line⟩
  · apply (M.wellFormed.lineEndWellFormed.existsUnique_topEnd line).unique
    · exact ⟨(M.section14RootBoundary_isEndOnSide_iff uniqueRoot connected hasAtom .top _).mp
        (target.wellFormed.lineEndWellFormed.topEndOf line).2,
        target.wellFormed.lineEndWellFormed.lineOfEdge_topEndOf line⟩
    · exact ⟨(M.wellFormed.lineEndWellFormed.topEndOf line).2,
        M.wellFormed.lineEndWellFormed.lineOfEdge_topEndOf line⟩

/-- The original complete-component reader is unchanged, not only its
cardinality or a chosen connectivity certificate. -/
theorem section14RootBoundary_component (line : M.data.incidence.Line) :
    HardSphere.definition57ExactComponentOfLine
      (M.section14RootBoundary uniqueRoot connected hasAtom) line =
      HardSphere.definition57ExactComponentOfLine M line :=
  congrArg M.data.incidence.moleculeComponentOfEdge
    (M.section14RootBoundary_end_readers uniqueRoot connected hasAtom line).1

/-- Actual original connectedness supplies canonical transport on the
newly decorated molecule, with no additional connectivity hypothesis. -/
theorem section14RootBoundary_connected (line : M.data.incidence.Line) :
    HardSphere.definition57ExactComponentOfLine
      (M.section14RootBoundary uniqueRoot connected hasAtom) (M.section14RootLine uniqueRoot) =
    HardSphere.definition57ExactComponentOfLine
      (M.section14RootBoundary uniqueRoot connected hasAtom) line :=
  (M.section14RootBoundary_component uniqueRoot connected hasAtom _).trans
    ((connected line).trans (M.section14RootBoundary_component uniqueRoot connected hasAtom line).symm)

/-- The actual parent steps and their original bond witnesses survive the
root convention. No new directed order is supplied. -/
theorem section14RootBoundary_parent_iff (parent child : M.data.incidence.Atom) :
    (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Parent parent child ↔
      M.data.incidence.Parent parent child := by
  have bonds (edge : M.data.incidence.Edge) :
      (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.edgeForm edge = .bond ↔
        M.data.incidence.edgeForm edge = .bond := by
    change (if edge ∈ ({(M.wellFormed.lineEndWellFormed.topEndOf
      (M.section14RootLine uniqueRoot)).1} : Finset M.data.incidence.Edge)
      then EdgeForm.nonemptyEnd .fixed else
        match M.data.incidence.edgeForm edge with
        | .nonemptyEnd _ => .nonemptyEnd .free
        | form => form) = .bond ↔ _
    split_ifs with marked
    · have same := Finset.mem_singleton.mp marked
      have endpoint := ((M.data.incidence.isTopEnd_iff _).mp
        (M.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine uniqueRoot)).2).1
      have original : edge ∈ M.data.incidence.endEdges := same.symm ▸ endpoint
      rcases (M.data.incidence.mem_endEdges edge).mp original with form | form | form <;>
        simp only [form, reduceCtorEq]
    · cases M.data.incidence.edgeForm edge <;> simp
  change (∃ edge, (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.edgeForm edge = .bond ∧
    M.data.incidence.EdgeAtAtomOnSide parent .bottom edge ∧
    M.data.incidence.EdgeAtAtomOnSide child .top edge) ↔ _
  simp only [bonds]
  rfl

/-- C/O switching and the paper's actual root-end convention commute on
the entire labeled molecule, retaining all original identities. -/
theorem section14RootBoundary_twist (current : M.data.incidence.Atom) :
    (M.section14TwistAt current).section14RootBoundary uniqueRoot connected hasAtom =
      (M.section14RootBoundary uniqueRoot connected hasAtom).section14TwistAt current := rfl

end

end Boltzmann.Molecule.LabeledMolecule
