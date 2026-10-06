module

public import Boltzmann.Molecule.Section14CanonicalHighest
public import Boltzmann.Molecule.AtomBearingComponentNoEmpty

/-!
# Definition 14.1: the intrinsic atom at the original root top end

In a connected molecule with an actual atom, every particle line is nonempty.
Its original traversal produces a unique atom incident to its top end, and
every atom on that line is a descendant of this final atom. For the unique
root line, this is precisely the printed n_rt. Its definition and transport
use the original ends and root-label isomorphisms, not a pointed quotient.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical

noncomputable section

namespace LabeledMolecule

private theorem bottom_nonempty_of_connected (M : LabeledMolecule)
    (line : M.data.incidence.Line)
    (connected : ∀ other : M.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine M line =
        HardSphere.definition57ExactComponentOfLine M other)
    (hasAtom : Nonempty M.data.incidence.Atom) :
    M.data.incidence.edgeForm (M.wellFormed.lineEndWellFormed.bottomEndOf line).1 ≠ .emptyEnd := by
  obtain ⟨atom⟩ := hasAtom
  have nonempty : (M.data.incidence.bottomPortsAt atom).Nonempty := by
    apply Finset.card_pos.mp
    rw [M.wellFormed.atomsHaveTwoBottomPorts atom]
    decide
  obtain ⟨port, member⟩ := nonempty
  let component := HardSphere.definition57ExactComponentOfLine M line
  have edgeComponent : M.data.incidence.moleculeComponentOfEdge (M.data.incidence.portEdge port) =
      component :=
    (M.data.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
      M.wellFormed.linePathWellFormed _ _ rfl).trans (connected _).symm
  have atomMember : atom ∈ M.data.incidence.moleculeComponentAtoms component :=
    (M.data.incidence.mem_moleculeComponentAtoms component atom).mpr
      ⟨M.data.incidence.portEdge port, .bottom, edgeComponent, port, member, rfl⟩
  exact AtomBearingComponentNoEmpty.edge_ne_empty_of_atom_mem_component M.data.incidence
    M.wellFormed.linePathWellFormed.emptyEndArity component atom atomMember _ rfl

private theorem exists_top_atom (M : LabeledMolecule) (line : M.data.incidence.Line)
    (connected : ∀ other : M.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine M line =
        HardSphere.definition57ExactComponentOfLine M other)
    (hasAtom : Nonempty M.data.incidence.Atom) :
    ∃ atom : M.data.incidence.Atom,
      M.data.incidence.EdgeAtAtomOnSide atom .top
        (M.wellFormed.lineEndWellFormed.topEndOf line).1 ∧
      ∀ other : M.data.incidence.Atom, M.data.incidence.AtomOnLine other line →
        M.data.incidence.IsDescendant other atom := by
  obtain ⟨_, start, walk, _, _, fiber⟩ :=
    M.wellFormed.linePathWellFormed.exists_traversal_of_bottom_not_emptyEnd line
      (bottom_nonempty_of_connected M line connected hasAtom)
  refine ⟨walk.lastAtom, walk.edgeAtAtomOnSide_top_lastAtom, ?_⟩
  intro other onLine
  have member := M.data.incidence.atomsOnLine_subset_traversal_atoms
    M.wellFormed.linePathWellFormed line walk fiber
    ((M.data.incidence.mem_atomsOnLine line other).mpr onLine)
  exact walk.lastAtom_isAncestor_of_mem_atoms (List.mem_toFinset.mp member)

/-- The original unique root particle line; no new marking is added. -/
def section14RootLine (M : LabeledMolecule)
    (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M) : M.data.incidence.Line :=
  Classical.choose uniqueRoot.1

/-- The chosen line satisfies the actual original root predicate. -/
theorem section14RootLine_isRoot (M : LabeledMolecule)
    (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M) :
    M.data.layers.IsRootLine (M.section14RootLine uniqueRoot) :=
  (Classical.choose_spec uniqueRoot.1).1

/-- The intrinsic atom n_rt is the original atom at the root's top end. -/
def section14RootAtom (M : LabeledMolecule)
    (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line : M.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
        HardSphere.definition57ExactComponentOfLine M line)
    (hasAtom : Nonempty M.data.incidence.Atom) : M.data.incidence.Atom :=
  Classical.choose (exists_top_atom M (M.section14RootLine uniqueRoot) connected hasAtom)

/-- Original top incidence and the descendant property characterize the
root atom produced by the complete original particle-line traversal. -/
theorem section14RootAtom_spec (M : LabeledMolecule)
    (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line : M.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
        HardSphere.definition57ExactComponentOfLine M line)
    (hasAtom : Nonempty M.data.incidence.Atom) :
    M.data.incidence.EdgeAtAtomOnSide (M.section14RootAtom uniqueRoot connected hasAtom) .top
        (M.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine uniqueRoot)).1 ∧
      ∀ other : M.data.incidence.Atom,
        M.data.incidence.AtomOnLine other (M.section14RootLine uniqueRoot) →
        M.data.incidence.IsDescendant other (M.section14RootAtom uniqueRoot connected hasAtom) :=
  Classical.choose_spec (exists_top_atom M (M.section14RootLine uniqueRoot) connected hasAtom)

/-- C/O changes do not change the intrinsic root atom. -/
theorem section14RootAtom_twist_eq (M : LabeledMolecule)
    (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line : M.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
        HardSphere.definition57ExactComponentOfLine M line)
    (hasAtom : Nonempty M.data.incidence.Atom) (current : M.data.incidence.Atom) :
    (M.section14TwistAt current).section14RootAtom uniqueRoot connected hasAtom =
      M.section14RootAtom uniqueRoot connected hasAtom := by
  rfl

end LabeledMolecule

namespace LabeledMoleculeIso

/-- Root-label isomorphisms carry the original unique root line to itself
under the corresponding representative change. -/
theorem section14RootLine_map {source target : LabeledMolecule}
    (iso : LabeledMoleculeIso source target)
    (sourceRoot : MoleculeData.HasUniqueRootLabeledOne source)
    (targetRoot : MoleculeData.HasUniqueRootLabeledOne target) :
    iso.dataIso.incidenceIso.lineEquiv (source.section14RootLine sourceRoot) =
      target.section14RootLine targetRoot := by
  exact (Classical.choose_spec targetRoot.1).2 _
    ((iso.dataIso.isRootLine_iff _).mpr (source.section14RootLine_isRoot sourceRoot))

/-- The intrinsic root atom respects every original root-label isomorphism. -/
theorem section14RootAtom_map {source target : LabeledMolecule}
    (iso : LabeledMoleculeIso source target)
    (sourceRoot : MoleculeData.HasUniqueRootLabeledOne source)
    (targetRoot : MoleculeData.HasUniqueRootLabeledOne target)
    (sourceConnected : ∀ line : source.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine source (source.section14RootLine sourceRoot) =
        HardSphere.definition57ExactComponentOfLine source line)
    (targetConnected : ∀ line : target.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine target (target.section14RootLine targetRoot) =
        HardSphere.definition57ExactComponentOfLine target line)
    (sourceHasAtom : Nonempty source.data.incidence.Atom)
    (targetHasAtom : Nonempty target.data.incidence.Atom) :
    iso.dataIso.incidenceIso.atomEquiv (source.section14RootAtom sourceRoot sourceConnected sourceHasAtom) =
      target.section14RootAtom targetRoot targetConnected targetHasAtom := by
  have topMap := congrArg Subtype.val (iso.dataIso.incidenceIso.topEndOf_map
    source.wellFormed.lineEndWellFormed (source.section14RootLine sourceRoot))
  change (target.wellFormed.lineEndWellFormed.topEndOf
      (iso.dataIso.incidenceIso.lineEquiv (source.section14RootLine sourceRoot))).1 =
    iso.dataIso.incidenceIso.edgeEquiv
      (source.wellFormed.lineEndWellFormed.topEndOf (source.section14RootLine sourceRoot)).1 at topMap
  rw [iso.section14RootLine_map sourceRoot targetRoot] at topMap
  have mapped := iso.dataIso.incidenceIso.edgeAtAtomOnSide
    (source.section14RootAtom_spec sourceRoot sourceConnected sourceHasAtom).1
  rw [← topMap] at mapped
  exact target.wellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide mapped
    (target.section14RootAtom_spec targetRoot targetConnected targetHasAtom).1

end LabeledMoleculeIso

end

end Boltzmann.Molecule
