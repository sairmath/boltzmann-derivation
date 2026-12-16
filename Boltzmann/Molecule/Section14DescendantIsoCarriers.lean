module

public import Boltzmann.Molecule.Section14DescendantIncidenceCoordinates

/-! # Proposition 14.4: original isomorphisms restrict to the exact descendant carriers -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14DescendantIsoCarriers
open Classical
noncomputable section

variable {M N : LabeledMolecule} (iso : RawIncidenceIso M.data.incidence N.data.incidence)
  (child : M.data.incidence.Atom)

private theorem descendant_map {source target : RawIncidence} (e : RawIncidenceIso source target)
    {first last : source.Atom} (path : source.IsDescendant last first) :
    target.IsDescendant (e.atomEquiv last) (e.atomEquiv first) := by
  induction path with
  | refl => exact Relation.ReflTransGen.refl
  | tail path step ih => exact ih.tail (e.parent step)

private theorem descendant_iff (atom : M.data.incidence.Atom) :
    atom ∈ M.data.incidence.descendantsOf child ↔
      iso.atomEquiv atom ∈ N.data.incidence.descendantsOf (iso.atomEquiv child) := by
  rw [RawIncidence.mem_descendantsOf, RawIncidence.mem_descendantsOf]
  constructor
  · exact descendant_map iso
  · intro path
    simpa only [RawIncidenceIso.symm, Equiv.symm_apply_apply] using descendant_map iso.symm path

/-- The exact original descendant atom bijection. -/
def atomEquiv : RetainedSubmoleculeAtom M.data (M.data.incidence.descendantsOf child) ≃
    RetainedSubmoleculeAtom N.data (N.data.incidence.descendantsOf (iso.atomEquiv child)) :=
  iso.atomEquiv.subtypeEquiv (descendant_iff iso child)

private theorem port_iff (port : M.data.incidence.Port) :
    M.data.incidence.portAtom port ∈ M.data.incidence.descendantsOf child ↔
      N.data.incidence.portAtom (iso.portEquiv port) ∈ N.data.incidence.descendantsOf (iso.atomEquiv child) := by
  rw [iso.portAtom_map]
  exact descendant_iff iso child _

/-- All and only the original descendant ports are transported. -/
def portEquiv : RetainedSubmoleculePort M.data (M.data.incidence.descendantsOf child) ≃
    RetainedSubmoleculePort N.data (N.data.incidence.descendantsOf (iso.atomEquiv child)) :=
  iso.portEquiv.subtypeEquiv (port_iff iso child)

private theorem edge_iff (edge : M.data.incidence.Edge) :
    EdgeMeetsAtomSubmolecule M.data (M.data.incidence.descendantsOf child) edge ↔
      EdgeMeetsAtomSubmolecule N.data (N.data.incidence.descendantsOf (iso.atomEquiv child)) (iso.edgeEquiv edge) := by
  constructor
  · rintro ⟨port, attached, inside⟩
    exact ⟨iso.portEquiv port, (iso.portEdge_map port).trans (congrArg iso.edgeEquiv attached),
      (port_iff iso child port).mp inside⟩
  · rintro ⟨port, attached, inside⟩
    obtain ⟨port, rfl⟩ := iso.portEquiv.surjective port
    exact ⟨port, iso.edgeEquiv.injective ((iso.portEdge_map port).symm.trans attached),
      (port_iff iso child port).mpr inside⟩

/-- All and only the original retained edges are transported. -/
def edgeEquiv : RetainedSubmoleculeEdge M.data (M.data.incidence.descendantsOf child) ≃
    RetainedSubmoleculeEdge N.data (N.data.incidence.descendantsOf (iso.atomEquiv child)) :=
  iso.edgeEquiv.subtypeEquiv (edge_iff iso child)

private theorem line_iff (line : M.data.incidence.Line) :
    M.data.incidence.LineIntersectsAtomSet (M.data.incidence.descendantsOf child) line ↔
      N.data.incidence.LineIntersectsAtomSet (N.data.incidence.descendantsOf (iso.atomEquiv child))
        (iso.lineEquiv line) := by
  constructor
  · rintro ⟨atom, inside, onLine⟩
    exact ⟨iso.atomEquiv atom, (descendant_iff iso child atom).mp inside, iso.atomOnLine onLine⟩
  · rintro ⟨atom, inside, onLine⟩
    obtain ⟨atom, rfl⟩ := iso.atomEquiv.surjective atom
    exact ⟨atom, (descendant_iff iso child atom).mpr inside, (iso.atomOnLine_iff atom line).mp onLine⟩

/-- The original particles meeting the descendants are transported exactly. -/
def lineEquiv :
    {line : M.data.incidence.Line // M.data.incidence.LineIntersectsAtomSet (M.data.incidence.descendantsOf child) line} ≃
    {line : N.data.incidence.Line // N.data.incidence.LineIntersectsAtomSet
      (N.data.incidence.descendantsOf (iso.atomEquiv child)) line} :=
  iso.lineEquiv.subtypeEquiv (line_iff iso child)

/-- The original retained atom incidence commutes with restriction. -/
theorem port_atom (port : RetainedSubmoleculePort M.data (M.data.incidence.descendantsOf child)) :
    (portEquiv iso child port).atom = atomEquiv iso child port.atom :=
  Subtype.ext (iso.portAtom_map port.val)

/-- The original retained edge incidence commutes with restriction. -/
theorem port_edge (port : RetainedSubmoleculePort M.data (M.data.incidence.descendantsOf child)) :
    (portEquiv iso child port).edge = edgeEquiv iso child port.edge :=
  Subtype.ext (iso.portEdge_map port.val)

end
end Boltzmann.Molecule.Section14DescendantIsoCarriers
