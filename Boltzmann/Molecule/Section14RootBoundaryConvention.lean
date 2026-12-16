module

public import Boltzmann.Molecule.Section14RootAtom
public import Boltzmann.Molecule.Definition73FreeEndRetagMolecule
public import Boltzmann.Molecule.FixedEndMarkMoleculeData
public import Boltzmann.Molecule.EdgeEquivOfPortKernel

/-!
# The original root-end convention at the start of Section 14

The paper changes the end decorations before applying (14.1)--(14.2):
the root line's top end is fixed and every other end is free. Compose
the existing free-end retag and admissible fixed-end marking operations.
An actual atom on the connected root component proves that the root top
is nonempty, so the singleton marking is admissible. All original finite
identities, atom kinds, incidence, layers and labels are retained.

This constructs the paper's decorated molecule from arbitrary original
end statuses. It does not assert an end-status-preserving isomorphism or
equality of the original and newly decorated associated operators.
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

private theorem rootEnd_free :
    M.data.incidence.definition73FreeEndRetag.edgeForm
      (M.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine uniqueRoot)).1 =
        .nonemptyEnd .free := by
  let edge := M.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine uniqueRoot)
  have member := ((M.data.incidence.isTopEnd_iff edge.1).mp edge.2).1
  obtain ⟨port, _, attached⟩ := (M.section14RootAtom_spec uniqueRoot connected hasAtom).1
  have nonempty : M.data.incidence.edgeForm edge.1 ≠ .emptyEnd := by
    rw [← attached]
    exact M.data.incidence.portEdge_ne_emptyEnd M.wellFormed.linePathWellFormed port
  change M.data.incidence.definition73FreeEndRetag.edgeForm edge.1 = .nonemptyEnd .free
  rcases (M.data.incidence.mem_endEdges edge.1).mp member with form | form | form
  · simp only [RawIncidence.definition73FreeEndRetag, form]
  · simp only [RawIncidence.definition73FreeEndRetag, form]
  · exact False.elim (nonempty form)

private theorem rootMarks_free :
    ∀ edge ∈ ({(M.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine uniqueRoot)).1} :
      Finset M.data.incidence.Edge),
      M.data.incidence.definition73FreeEndRetag.edgeForm edge = .nonemptyEnd .free := by
  intro edge member
  rw [Finset.mem_singleton] at member
  exact member ▸ rootEnd_free M uniqueRoot connected hasAtom

/-- The paper's one-fixed-root molecule, constructed from arbitrary original
end statuses using the existing retagging and marking operations. -/
def section14RootBoundary : LabeledMolecule where
  data := markedData M.data.definition73FreeEndRetag
    {(M.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine uniqueRoot)).1}
    (rootMarks_free M uniqueRoot connected hasAtom)
  wellFormed := markedData_wellFormed M.data.definition73FreeEndRetag
    {(M.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine uniqueRoot)).1}
    (rootMarks_free M uniqueRoot connected hasAtom) M.wellFormed.definition73FreeEndRetag
  labels := ⟨M.labels.toEmbedding⟩

/-- Exactly the original root top edge is fixed; no original fixed
decoration survives at any other end. -/
theorem section14RootBoundary_fixed_iff (edge : M.data.incidence.Edge) :
    (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.edgeForm edge =
      .nonemptyEnd .fixed ↔
    edge = (M.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine uniqueRoot)).1 := by
  change (if edge ∈ ({(M.wellFormed.lineEndWellFormed.topEndOf
    (M.section14RootLine uniqueRoot)).1} : Finset M.data.incidence.Edge)
    then EdgeForm.nonemptyEnd .fixed else
      match M.data.incidence.edgeForm edge with
      | .nonemptyEnd _ => .nonemptyEnd .free
      | form => form) = .nonemptyEnd .fixed ↔ _
  simp only [Finset.mem_singleton]
  split_ifs with same
  · simp only [same]
  · cases M.data.incidence.edgeForm edge <;> simp [same]

/-- Every other original end belongs to the genuine free-end carrier,
including the original empty-end convention. -/
theorem section14RootBoundary_otherEnd_free (edge : M.data.incidence.Edge)
    (isEnd : edge ∈ M.data.incidence.endEdges)
    (different : edge ≠ (M.wellFormed.lineEndWellFormed.topEndOf
      (M.section14RootLine uniqueRoot)).1) :
    edge ∈ (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.freeEndEdges := by
  apply ((M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.mem_freeEndEdges edge).mpr
  let form := if edge ∈ ({(M.wellFormed.lineEndWellFormed.topEndOf
    (M.section14RootLine uniqueRoot)).1} : Finset M.data.incidence.Edge)
    then EdgeForm.nonemptyEnd .fixed else
      match M.data.incidence.edgeForm edge with
      | .nonemptyEnd _ => EdgeForm.nonemptyEnd .free
      | other => other
  change form = .nonemptyEnd .free ∨ form = .emptyEnd
  dsimp only [form]
  simp only [Finset.mem_singleton, ite_eq_right different]
  rcases (M.data.incidence.mem_endEdges edge).mp isEnd with original | original | original <;>
    simp only [original, or_true, true_or]

/-- The original unique root and its original label one remain literal. -/
theorem section14RootBoundary_uniqueRoot :
    MoleculeData.HasUniqueRootLabeledOne (M.section14RootBoundary uniqueRoot connected hasAtom) :=
  uniqueRoot

/-- The new root top is the original root top edge, proved from original
end uniqueness rather than a newly selected edge. -/
theorem section14RootBoundary_root_top :
    ((M.section14RootBoundary uniqueRoot connected hasAtom).wellFormed.lineEndWellFormed.topEndOf
      (M.section14RootLine uniqueRoot)).1 =
    (M.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine uniqueRoot)).1 := by
  let target := M.section14RootBoundary uniqueRoot connected hasAtom
  let endEdge := target.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine uniqueRoot)
  apply (M.wellFormed.lineEndWellFormed.existsUnique_topEnd (M.section14RootLine uniqueRoot)).unique
  · refine ⟨?_, target.wellFormed.lineEndWellFormed.lineOfEdge_topEndOf _⟩
    apply (M.data.incidence.definition73FreeEndRetag_isEndOnSide_iff .top _).mp
    apply (M.data.incidence.definition73FreeEndRetag.withFixedEndMarks_isTopEnd_iff
      {(M.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine uniqueRoot)).1}
      (rootMarks_free M uniqueRoot connected hasAtom) endEdge.1).mp
    exact endEdge.2
  · exact ⟨(M.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine uniqueRoot)).2,
      M.wellFormed.lineEndWellFormed.lineOfEdge_topEndOf _⟩

end

end Boltzmann.Molecule.LabeledMolecule
