module

public import Boltzmann.Molecule.Section14DescendantTreeClass
public import Boltzmann.Molecule.Section14RootBoundaryIso
public import Boltzmann.Molecule.Section14CanonicalRetainedTransport

/-! # Proposition 14.4: original tree representatives have natural actual canonical coordinates -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14DescendantTree
open Classical
noncomputable section

variable {n m : ℕ} {M N : LabeledMolecule}
  (source : Section14DescendantTree n M) (target : Section14DescendantTree m N)

local notation "B" => M.section14RootBoundary source.uniqueRoot source.connected source.hasAtom
local notation "C" => N.section14RootBoundary target.uniqueRoot target.connected target.hasAtom
local notation "R" => M.section14RootAtom source.uniqueRoot source.connected source.hasAtom
local notation "S" => N.section14RootAtom target.uniqueRoot target.connected target.hasAtom

private theorem root_no_parent : ∀ parent : M.data.incidence.Atom, ¬ M.data.incidence.Parent parent (R) := by
  intro parent related
  have inside : parent ∈ M.data.incidence.descendantsOf (R) := by
    rw [source.allDescendants]
    exact Finset.mem_univ _
  rcases (M.data.incidence.isDescendant_iff_eq_or_precedes parent (R)).mp
    ((M.data.incidence.mem_descendantsOf (R) parent).mp inside) with same | before
  · exact M.wellFormed.parentAcyclic.parent_ne related same
  · exact M.wellFormed.parentAcyclic.precedes_asymm (Relation.TransGen.single related) before

private theorem boundary_root_no_parent :
    ∀ parent : (B).data.incidence.Atom, ¬ (B).data.incidence.Parent parent (R) := by
  intro parent related
  exact root_no_parent source parent ((M.section14RootBoundary_parent_iff source.uniqueRoot source.connected source.hasAtom
    parent (R)).mp related)

/-- The existing original canonical schedule, with the actual root last,
is now selected for each member of the paper's original tree family. -/
def canonicalSchedule : (B).data.incidence.Definition73AtomLinearization :=
  (B).section14CanonicalLastSchedule (R) (boundary_root_no_parent source)

/-- Original representative changes preserve every actual canonical rank.
The alignment is produced, not assumed as a source-equality premise. -/
theorem canonicalSchedule_index_map (iso : LabeledMoleculeIso M N) (atom : M.data.incidence.Atom) :
    (target.canonicalSchedule.indexOf (iso.dataIso.incidenceIso.atomEquiv atom)).val =
      (source.canonicalSchedule.indexOf atom).val := by
  let boundaryIso := iso.section14RootBoundary source.noInitialLinks source.uniqueRoot target.uniqueRoot
    source.connected target.connected source.hasAtom target.hasAtom
  have rootMap : boundaryIso.dataIso.incidenceIso.atomEquiv (R) = (S) :=
    iso.section14RootAtom_map source.uniqueRoot target.uniqueRoot source.connected target.connected source.hasAtom target.hasAtom
  have targetNoParent : ∀ parent : (C).data.incidence.Atom,
      ¬ (C).data.incidence.Parent parent (boundaryIso.dataIso.incidenceIso.atomEquiv (R)) := by
    rw [rootMap]
    exact boundary_root_no_parent target
  have mapped := boundaryIso.section14CanonicalLastSchedule_index_map (M.section14RootLine source.uniqueRoot)
    (M.section14RootLine_isRoot source.uniqueRoot)
    (M.section14RootBoundary_connected source.uniqueRoot source.connected source.hasAtom)
    (R) atom (boundary_root_no_parent source) targetNoParent
  simp only [rootMap] at mapped
  change (target.canonicalSchedule.indexOf (iso.dataIso.incidenceIso.atomEquiv atom)).val =
    (source.canonicalSchedule.indexOf atom).val at mapped
  exact mapped

/-- The existing canonical ordered ports also commute with every original
tree isomorphism after the prescribed fixed-root convention. -/
theorem canonicalPresentations_map (iso : LabeledMoleculeIso M N) :
    let boundaryIso := iso.section14RootBoundary source.noInitialLinks source.uniqueRoot target.uniqueRoot
      source.connected target.connected source.hasAtom target.hasAtom
    ∀ atom : (B).data.incidence.Atom,
      (C).section14CanonicalPresentations (boundaryIso.dataIso.incidenceIso.atomEquiv atom) =
        boundaryIso.dataIso.incidenceIso.definition73TransportAtomBranchPresentation ((B).section14CanonicalPresentations atom) := by
  dsimp only
  exact (iso.section14RootBoundary source.noInitialLinks source.uniqueRoot target.uniqueRoot
    source.connected target.connected source.hasAtom target.hasAtom).section14CanonicalPresentations_map
      (M.section14RootLine source.uniqueRoot) (M.section14RootLine_isRoot source.uniqueRoot)
      (M.section14RootBoundary_connected source.uniqueRoot source.connected source.hasAtom)

end
end Boltzmann.Molecule.Section14DescendantTree
