module

public import Boltzmann.Molecule.Section14TreeRootPresentation
public import Boltzmann.Molecule.Definition73IncidenceIsoRegularState

/-! # Proposition 14.4: intrinsic ordered root ports respect original molecule isomorphisms -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14DescendantTree
open Classical
noncomputable section

private def castPresentation {raw : RawIncidence} {first second : raw.Atom}
    (equal : first = second) (presentation : raw.Definition73AtomBranchPresentation first) :
    raw.Definition73AtomBranchPresentation second := equal ▸ presentation

private theorem castPresentation_readers {raw : RawIncidence} {first second : raw.Atom}
    (equal : first = second) (presentation : raw.Definition73AtomBranchPresentation first) :
    (castPresentation equal presentation).bottomFirst = presentation.bottomFirst ∧
    (castPresentation equal presentation).bottomSecond = presentation.bottomSecond ∧
    (castPresentation equal presentation).topFirst = presentation.topFirst ∧
    (castPresentation equal presentation).topSecond = presentation.topSecond := by
  cases equal
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Every original Definition 3.3 isomorphism preserves the actual ordered
root ports. The first port is intrinsically fixed by the root top end. -/
theorem rootPresentation_map {n m : ℕ} {M N : LabeledMolecule}
    (source : Section14DescendantTree n M) (target : Section14DescendantTree m N)
    (iso : LabeledMoleculeIso M N) :
    iso.dataIso.incidenceIso.portEquiv source.rootPresentation.bottomFirst = target.rootPresentation.bottomFirst ∧
    iso.dataIso.incidenceIso.portEquiv source.rootPresentation.bottomSecond = target.rootPresentation.bottomSecond ∧
    iso.dataIso.incidenceIso.portEquiv source.rootPresentation.topFirst = target.rootPresentation.topFirst ∧
    iso.dataIso.incidenceIso.portEquiv source.rootPresentation.topSecond = target.rootPresentation.topSecond := by
  let p := iso.dataIso.incidenceIso.definition73TransportAtomBranchPresentation source.rootPresentation
  have rootEq := iso.section14RootAtom_map source.uniqueRoot target.uniqueRoot source.connected target.connected
    source.hasAtom target.hasAtom
  let q := castPresentation rootEq p
  have readers := castPresentation_readers rootEq p
  have topMap := congrArg Subtype.val (iso.dataIso.incidenceIso.topEndOf_map
    M.wellFormed.lineEndWellFormed (M.section14RootLine source.uniqueRoot))
  change (N.wellFormed.lineEndWellFormed.topEndOf
    (iso.dataIso.incidenceIso.lineEquiv (M.section14RootLine source.uniqueRoot))).val =
    iso.dataIso.incidenceIso.edgeEquiv
      (M.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine source.uniqueRoot)).val at topMap
  rw [iso.section14RootLine_map source.uniqueRoot target.uniqueRoot] at topMap
  have first : N.data.incidence.portEdge q.topFirst =
      (N.wellFormed.lineEndWellFormed.topEndOf (N.section14RootLine target.uniqueRoot)).val := by
    exact (congrArg N.data.incidence.portEdge readers.2.2.1).trans
      ((iso.dataIso.incidenceIso.portEdge_map source.rootPresentation.topFirst).trans
        ((congrArg iso.dataIso.incidenceIso.edgeEquiv source.rootPresentation_topFirst).trans topMap.symm))
  have equal := target.rootPresentation_unique q first
  exact ⟨readers.1.symm.trans (congrArg (fun p => p.bottomFirst) equal),
    readers.2.1.symm.trans (congrArg (fun p => p.bottomSecond) equal),
    readers.2.2.1.symm.trans (congrArg (fun p => p.topFirst) equal),
    readers.2.2.2.symm.trans (congrArg (fun p => p.topSecond) equal)⟩

end
end Boltzmann.Molecule.Section14DescendantTree
