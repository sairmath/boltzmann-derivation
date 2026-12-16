module

public import Boltzmann.Molecule.ComponentRestrictionCanonicalRealization
public import Boltzmann.Molecule.LineTraversalBoundaryEnds
public import Boltzmann.Molecule.Definition91ActualEmptyEndSource

/-!
# The actual complete component of an original empty edge


Locked Proposition9.1(4), equations (9.8)--(9.9), printed75--77. An
original empty edge has no atomic incidence. Direct induction on the
existing generated complete-component relation shows that no other edge
belongs to its component. The canonical singleton restriction therefore
has exactly the literal retained image of that original edge, with its
empty form unchanged, and has no atoms. Fullness follows from the existing
single-empty-end theorem, without another fixed-carrier argument.

No unique-edge, zero-atom, fullness, connectedness or source-law premise
is supplied. The decoder equality explicitly retains the original edge
identity; no new abstract empty molecule or quotient is constructed.
Other complete source components remain untouched. This is the missing
actual geometry for the existing empty-source and support estimates,
not a duplicate integral estimate or a physical Delta identification.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualEmptyComponentGeometry

open Classical

noncomputable section

private theorem eq_empty_anchor_iff_of_same_component
    (M : RawIncidence) (arity : M.EmptyEndsHaveNoPorts)
    (edge : M.Edge) (empty : M.edgeForm edge = .emptyEnd)
    {first second : M.Edge} (same : M.SameMoleculeComponent first second) :
    first = edge ↔ second = edge := by
  induction same with
  | rel first second adjacent =>
      obtain ⟨_atom, _firstSide, _secondSide, firstAt, secondAt⟩ := adjacent
      apply iff_of_false
      · intro equal
        exact (M.edgeForm_ne_emptyEnd_of_edgeAtAtomOnSide arity firstAt)
          ((congrArg M.edgeForm equal).trans empty)
      · intro equal
        exact (M.edgeForm_ne_emptyEnd_of_edgeAtAtomOnSide arity secondAt)
          ((congrArg M.edgeForm equal).trans empty)
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ firstIH secondIH => exact firstIH.trans secondIH

/-- The canonical complete component of an original empty edge is exactly
that edge's literal retained image, with zero atoms and derived fullness. -/
theorem exists_original_empty_edge_zero_atoms_and_full
    (source : MoleculeData) (wellFormed : source.WellFormed)
    (edge : source.incidence.Edge) (empty : source.incidence.edgeForm edge = .emptyEnd) :
    let component := source.incidence.moleculeComponentOfEdge edge
    let target := componentRestrictionData source wellFormed {component}
    let realization :=
      ComponentRestrictionConstruction.canonicalComponentRestrictionRealization
        wellFormed {component}
    ∃ targetEdge : target.incidence.Edge,
      (realization.edgeEquiv.symm targetEdge).1 = edge ∧
      (∀ other : target.incidence.Edge, other = targetEdge) ∧
      target.incidence.edgeForm targetEdge = .emptyEnd ∧
      target.incidence.atomCount = 0 ∧ target.incidence.IsFull := by
  let component := source.incidence.moleculeComponentOfEdge edge
  let target := componentRestrictionData source wellFormed {component}
  let realization :=
    ComponentRestrictionConstruction.canonicalComponentRestrictionRealization
      wellFormed {component}
  have sourceOnly (other : source.incidence.Edge)
      (same : source.incidence.moleculeComponentOfEdge other = component) : other = edge :=
    (eq_empty_anchor_iff_of_same_component source.incidence
      wellFormed.linePathWellFormed.emptyEndArity edge empty
      ((source.incidence.moleculeComponentOfEdge_eq_iff other edge).mp same)).mpr rfl
  let retained : ComponentRestrictionEdge source {component} :=
    ⟨edge, (source.mem_edgesInMoleculeComponents_iff {component} edge).mpr
      (by
        change source.incidence.moleculeComponentOfEdge edge ∈ {component}
        exact Finset.mem_singleton.mpr rfl)⟩
  let targetEdge : target.incidence.Edge := realization.edgeEquiv retained
  have only (other : target.incidence.Edge) : other = targetEdge := by
    let original := realization.edgeEquiv.symm other
    have member := (source.mem_edgesInMoleculeComponents_iff {component} original.1).mp
      original.2
    have owner : source.incidence.moleculeComponentOfEdge original.1 = component := by
      change source.incidence.moleculeComponentOfEdge original.1 ∈ {component} at member
      exact Finset.mem_singleton.mp member
    have originalEq : original = retained := Subtype.ext (sourceOnly original.1 owner)
    calc
      other = realization.edgeEquiv original :=
        (realization.edgeEquiv.apply_symm_apply other).symm
      _ = targetEdge := congrArg realization.edgeEquiv originalEq
  have targetEmpty : target.incidence.edgeForm targetEdge = .emptyEnd :=
    (realization.edgeForm_map retained).trans empty
  have atomEmpty : IsEmpty target.incidence.Atom := by
    refine ⟨fun atom => ?_⟩
    let original := realization.atomEquiv.symm atom
    obtain ⟨anchor, _side, selected, incidence⟩ :=
      (source.mem_atomsInMoleculeComponents_iff {component} original.1).mp original.2
    have owner : source.incidence.moleculeComponentOfEdge anchor = component := by
      change source.incidence.moleculeComponentOfEdge anchor ∈ {component} at selected
      exact Finset.mem_singleton.mp selected
    exact (source.incidence.edgeForm_ne_emptyEnd_of_edgeAtAtomOnSide
      wellFormed.linePathWellFormed.emptyEndArity incidence)
      ((congrArg source.incidence.edgeForm (sourceOnly anchor owner)).trans empty)
  have zero : target.incidence.atomCount = 0 := by
    have cardinal : Fintype.card target.incidence.Atom = 0 :=
      Fintype.card_eq_zero_iff.mpr atomEmpty
    simpa only [Identity.card] using cardinal
  refine ⟨targetEdge, ?_, only, targetEmpty, zero,
    ActualEmptyEndSource.isFull targetEdge only targetEmpty⟩
  exact congrArg Subtype.val (realization.edgeEquiv.symm_apply_apply retained)

end

end Boltzmann.Molecule.ActualEmptyComponentGeometry
