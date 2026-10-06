module

public import Boltzmann.Molecule.Section14RootChildClassEquality
public import Boltzmann.Molecule.Section14DescendantIncidenceCoordinates

/-! # Proposition 14.4: child isomorphisms on the retained original carriers -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ChildIsoOriginalCarriers
open Classical
noncomputable section

variable {n m : ℕ} {M N : LabeledMolecule}
  (source : Section14DescendantTree n M) (target : Section14DescendantTree m N)
  (slot : Fin 2) (child : M.data.incidence.Atom) (otherChild : N.data.incidence.Atom)
  (occupied : M.section14OriginalChildAtSlot
    (M.section14RootAtom source.uniqueRoot source.connected source.hasAtom) source.rootPresentation slot = some child)
  (otherOccupied : N.section14OriginalChildAtSlot
    (N.section14RootAtom target.uniqueRoot target.connected target.hasAtom) target.rootPresentation slot = some otherChild)
  (iso : LabeledMoleculeIso (source.rootChildMolecule slot child occupied)
    (target.rootChildMolecule slot otherChild otherOccupied))

local notation "SA" => Section14DescendantSubmolecule.atomEquiv M.data M.wellFormed child
local notation "TA" => Section14DescendantSubmolecule.atomEquiv N.data N.wellFormed otherChild
local notation "SE" => Section14DescendantSubmolecule.edgeEquiv M.data M.wellFormed child
local notation "TE" => Section14DescendantSubmolecule.edgeEquiv N.data N.wellFormed otherChild
local notation "SP" => Section14DescendantSubmolecule.portEquiv M.data M.wellFormed child
local notation "TP" => Section14DescendantSubmolecule.portEquiv N.data N.wellFormed otherChild
local notation "SL" => Section14DescendantSubmolecule.lineEquiv M.data M.wellFormed child
local notation "TL" => Section14DescendantSubmolecule.lineEquiv N.data N.wellFormed otherChild

/-- The child isomorphism on the original retained atom identities. -/
def atomEquiv : RetainedSubmoleculeAtom M.data (M.data.incidence.descendantsOf child) ≃
    RetainedSubmoleculeAtom N.data (N.data.incidence.descendantsOf otherChild) :=
  (SA).trans (iso.dataIso.incidenceIso.atomEquiv.trans (TA).symm)

/-- The child isomorphism on every original retained edge identity. -/
def edgeEquiv : RetainedSubmoleculeEdge M.data (M.data.incidence.descendantsOf child) ≃
    RetainedSubmoleculeEdge N.data (N.data.incidence.descendantsOf otherChild) :=
  (SE).trans (iso.dataIso.incidenceIso.edgeEquiv.trans (TE).symm)

/-- The child isomorphism on the original retained port identities. -/
def portEquiv : RetainedSubmoleculePort M.data (M.data.incidence.descendantsOf child) ≃
    RetainedSubmoleculePort N.data (N.data.incidence.descendantsOf otherChild) :=
  (SP).trans (iso.dataIso.incidenceIso.portEquiv.trans (TP).symm)

/-- The child isomorphism on the original retained particle identities. -/
def lineEquiv :
    {line : M.data.incidence.Line // M.data.incidence.LineIntersectsAtomSet (M.data.incidence.descendantsOf child) line} ≃
    {line : N.data.incidence.Line // N.data.incidence.LineIntersectsAtomSet (N.data.incidence.descendantsOf otherChild) line} :=
  (SL).trans (iso.dataIso.incidenceIso.lineEquiv.trans (TL).symm)

local notation "aMap" => atomEquiv source target slot child otherChild occupied otherOccupied iso
local notation "eMap" => edgeEquiv source target slot child otherChild occupied otherOccupied iso
local notation "pMap" => portEquiv source target slot child otherChild occupied otherOccupied iso
local notation "lMap" => lineEquiv source target slot child otherChild occupied otherOccupied iso

/-- Transporting a retained port preserves its original retained atom. -/
theorem port_atom (port : RetainedSubmoleculePort M.data (M.data.incidence.descendantsOf child)) :
    ((pMap) port).atom = (aMap) port.atom := by
  apply (TA).injective
  have original := Section14DescendantSubmolecule.port_readers M.data M.wellFormed child port
  have mapped := Section14DescendantSubmolecule.port_readers N.data N.wellFormed otherChild ((pMap) port)
  have equality := iso.dataIso.incidenceIso.portAtom_map ((SP) port)
  change (Section14DescendantSubmolecule.molecule N.data N.wellFormed otherChild).incidence.portAtom
      (iso.dataIso.incidenceIso.portEquiv ((SP) port)) =
    iso.dataIso.incidenceIso.atomEquiv
      ((Section14DescendantSubmolecule.molecule M.data M.wellFormed child).incidence.portAtom ((SP) port)) at equality
  rw [original.1] at equality
  have portRead : (TP) ((pMap) port) = iso.dataIso.incidenceIso.portEquiv ((SP) port) :=
    (TP).apply_symm_apply _
  rw [portRead] at mapped
  exact mapped.1.symm.trans (equality.trans ((TA).apply_symm_apply _).symm)

/-- Transporting a retained port preserves its original retained edge. -/
theorem port_edge (port : RetainedSubmoleculePort M.data (M.data.incidence.descendantsOf child)) :
    ((pMap) port).edge = (eMap) port.edge := by
  apply (TE).injective
  have original := Section14DescendantSubmolecule.port_readers M.data M.wellFormed child port
  have mapped := Section14DescendantSubmolecule.port_readers N.data N.wellFormed otherChild ((pMap) port)
  have equality := iso.dataIso.incidenceIso.portEdge_map ((SP) port)
  change (Section14DescendantSubmolecule.molecule N.data N.wellFormed otherChild).incidence.portEdge
      (iso.dataIso.incidenceIso.portEquiv ((SP) port)) =
    iso.dataIso.incidenceIso.edgeEquiv
      ((Section14DescendantSubmolecule.molecule M.data M.wellFormed child).incidence.portEdge ((SP) port)) at equality
  rw [original.2.1] at equality
  have portRead : (TP) ((pMap) port) = iso.dataIso.incidenceIso.portEquiv ((SP) port) :=
    (TP).apply_symm_apply _
  rw [portRead] at mapped
  exact mapped.2.1.symm.trans (equality.trans ((TE).apply_symm_apply _).symm)

/-- The actual child isomorphism preserves original port sides. -/
theorem port_side (port : RetainedSubmoleculePort M.data (M.data.incidence.descendantsOf child)) :
    N.data.incidence.portSide ((pMap) port).val = M.data.incidence.portSide port.val := by
  have original := Section14DescendantSubmolecule.port_readers M.data M.wellFormed child port
  have mapped := Section14DescendantSubmolecule.port_readers N.data N.wellFormed otherChild ((pMap) port)
  have equality := iso.dataIso.incidenceIso.portSide_map ((SP) port)
  have portRead : (TP) ((pMap) port) = iso.dataIso.incidenceIso.portEquiv ((SP) port) :=
    (TP).apply_symm_apply _
  rw [portRead] at mapped
  exact mapped.2.2.symm.trans (equality.trans original.2.2)

/-- The literal C/O kind of each original retained atom is preserved. -/
theorem atom_kind (atom : RetainedSubmoleculeAtom M.data (M.data.incidence.descendantsOf child)) :
    N.data.incidence.atomKind ((aMap) atom).val = M.data.incidence.atomKind atom.val := by
  have original := Section14DescendantSubmolecule.atomKind M.data M.wellFormed child atom
  have mapped := Section14DescendantSubmolecule.atomKind N.data N.wellFormed otherChild ((aMap) atom)
  have atomRead : (TA) ((aMap) atom) = iso.dataIso.incidenceIso.atomEquiv ((SA) atom) :=
    (TA).apply_symm_apply _
  rw [atomRead] at mapped
  exact mapped.symm.trans ((iso.dataIso.incidenceIso.atomKind_map ((SA) atom)).trans original)

private def retainedLine {P : LabeledMolecule} {root : P.data.incidence.Atom}
    (edge : RetainedSubmoleculeEdge P.data (P.data.incidence.descendantsOf root)) :
    {line : P.data.incidence.Line // P.data.incidence.LineIntersectsAtomSet (P.data.incidence.descendantsOf root) line} :=
  ⟨P.data.incidence.lineOfEdge edge.1, by
    obtain ⟨port, attached, inside⟩ := edge.2
    exact ⟨P.data.incidence.portAtom port, inside,
      ⟨port, rfl, congrArg P.data.incidence.lineOfEdge attached⟩⟩⟩

/-- Transporting an original retained edge preserves its precise original
particle-line owner. -/
theorem edge_line (edge : RetainedSubmoleculeEdge M.data (M.data.incidence.descendantsOf child)) :
    retainedLine ((eMap) edge) = (lMap) (retainedLine edge) := by
  apply (TL).injective
  have original := Section14DescendantSubmolecule.edge_line M.data M.wellFormed child edge
  have mapped := Section14DescendantSubmolecule.edge_line N.data N.wellFormed otherChild ((eMap) edge)
  have equality := iso.dataIso.incidenceIso.lineOfEdge_map ((SE) edge)
  change (Section14DescendantSubmolecule.molecule N.data N.wellFormed otherChild).incidence.lineOfEdge
      (iso.dataIso.incidenceIso.edgeEquiv ((SE) edge)) =
    iso.dataIso.incidenceIso.lineEquiv
      ((Section14DescendantSubmolecule.molecule M.data M.wellFormed child).incidence.lineOfEdge ((SE) edge)) at equality
  rw [original] at equality
  have edgeRead : (TE) ((eMap) edge) = iso.dataIso.incidenceIso.edgeEquiv ((SE) edge) :=
    (TE).apply_symm_apply _
  rw [edgeRead] at mapped
  exact mapped.symm.trans (equality.trans ((TL).apply_symm_apply _).symm)

end
end Boltzmann.Molecule.Section14ChildIsoOriginalCarriers
