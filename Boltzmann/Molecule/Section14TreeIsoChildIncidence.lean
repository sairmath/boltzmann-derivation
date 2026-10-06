module

public import Boltzmann.Molecule.Section14TreeIsoChildSlots
public import Boltzmann.Molecule.Section14DescendantIsoCarriers
public import Boltzmann.Molecule.Section14TreeRawIsoExtension

/-! # Proposition 14.4: a whole-tree isomorphism induces the original child isomorphism -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14TreeIsoChildIncidence
open Classical
noncomputable section

variable {n m : ℕ} {M N : LabeledMolecule}
  (source : Section14DescendantTree n M) (target : Section14DescendantTree m N)
  (iso : LabeledMoleculeIso M N) (slot : Fin 2) (child : M.data.incidence.Atom)
  (occupied : M.section14OriginalChildAtSlot
    (M.section14RootAtom source.uniqueRoot source.connected source.hasAtom) source.rootPresentation slot = some child)

local notation "I" => iso.dataIso.incidenceIso
local notation "otherChild" => iso.dataIso.incidenceIso.atomEquiv child

include source occupied in
private theorem otherOccupied : N.section14OriginalChildAtSlot
    (N.section14RootAtom target.uniqueRoot target.connected target.hasAtom) target.rootPresentation slot = some (otherChild) :=
  source.root_child_occupied_map target iso slot child occupied

local notation "SA" => Section14DescendantSubmolecule.atomEquiv M.data M.wellFormed child
local notation "TA" => Section14DescendantSubmolecule.atomEquiv N.data N.wellFormed (otherChild)
local notation "SP" => Section14DescendantSubmolecule.portEquiv M.data M.wellFormed child
local notation "TP" => Section14DescendantSubmolecule.portEquiv N.data N.wellFormed (otherChild)
local notation "SE" => Section14DescendantSubmolecule.edgeEquiv M.data M.wellFormed child
local notation "TE" => Section14DescendantSubmolecule.edgeEquiv N.data N.wellFormed (otherChild)
local notation "SL" => Section14DescendantSubmolecule.lineEquiv M.data M.wellFormed child
local notation "TL" => Section14DescendantSubmolecule.lineEquiv N.data N.wellFormed (otherChild)
local notation "aRet" => Section14DescendantIsoCarriers.atomEquiv iso.dataIso.incidenceIso child
local notation "pRet" => Section14DescendantIsoCarriers.portEquiv iso.dataIso.incidenceIso child
local notation "eRet" => Section14DescendantIsoCarriers.edgeEquiv iso.dataIso.incidenceIso child
local notation "lRet" => Section14DescendantIsoCarriers.lineEquiv iso.dataIso.incidenceIso child

private abbrev first := source.rootChildMolecule slot child occupied
private abbrev second := target.rootChildMolecule slot (otherChild) (otherOccupied source target iso slot child occupied)

private def atoms : (first source slot child occupied).data.incidence.Atom ≃
    (second source target iso slot child occupied).data.incidence.Atom :=
  (SA).symm.trans ((aRet).trans (TA))
private def ports : (first source slot child occupied).data.incidence.Port ≃
    (second source target iso slot child occupied).data.incidence.Port :=
  (SP).symm.trans ((pRet).trans (TP))
private def edges : (first source slot child occupied).data.incidence.Edge ≃
    (second source target iso slot child occupied).data.incidence.Edge :=
  (SE).symm.trans ((eRet).trans (TE))
private def lines : (first source slot child occupied).data.incidence.Line ≃
    (second source target iso slot child occupied).data.incidence.Line :=
  (SL).symm.trans ((lRet).trans (TL))

local notation "aMap" => atoms source target iso slot child occupied
local notation "pMap" => ports source target iso slot child occupied
local notation "eMap" => edges source target iso slot child occupied
local notation "lMap" => lines source target iso slot child occupied

private theorem atom_read (atom : RetainedSubmoleculeAtom M.data (M.data.incidence.descendantsOf child)) :
    (aMap) ((SA) atom) = (TA) ((aRet) atom) := by
  exact congrArg (fun original => (TA) ((aRet) original)) ((SA).symm_apply_apply atom)
private theorem port_read (port : RetainedSubmoleculePort M.data (M.data.incidence.descendantsOf child)) :
    (pMap) ((SP) port) = (TP) ((pRet) port) := by
  exact congrArg (fun original => (TP) ((pRet) original)) ((SP).symm_apply_apply port)
private theorem edge_read (edge : RetainedSubmoleculeEdge M.data (M.data.incidence.descendantsOf child)) :
    (eMap) ((SE) edge) = (TE) ((eRet) edge) := by
  exact congrArg (fun original => (TE) ((eRet) original)) ((SE).symm_apply_apply edge)
private theorem line_read (line : {line : M.data.incidence.Line //
    M.data.incidence.LineIntersectsAtomSet (M.data.incidence.descendantsOf child) line}) :
    (lMap) ((SL) line) = (TL) ((lRet) line) := by
  exact congrArg (fun original => (TL) ((lRet) original)) ((SL).symm_apply_apply line)

private theorem atom_kind (atom : (first source slot child occupied).data.incidence.Atom) :
    (second source target iso slot child occupied).data.incidence.atomKind ((aMap) atom) =
      (first source slot child occupied).data.incidence.atomKind atom := by
  obtain ⟨atom, rfl⟩ := (SA).surjective atom
  exact (congrArg (second source target iso slot child occupied).data.incidence.atomKind
    (atom_read source target iso slot child occupied atom)).trans
    ((Section14DescendantSubmolecule.atomKind N.data N.wellFormed (otherChild) ((aRet) atom)).trans
      (((I).atomKind_map atom.val).trans (Section14DescendantSubmolecule.atomKind M.data M.wellFormed child atom).symm))

private theorem port_atom (port : (first source slot child occupied).data.incidence.Port) :
    (second source target iso slot child occupied).data.incidence.portAtom ((pMap) port) =
      (aMap) ((first source slot child occupied).data.incidence.portAtom port) := by
  obtain ⟨port, rfl⟩ := (SP).surjective port
  have original := (Section14DescendantSubmolecule.port_readers M.data M.wellFormed child port).1
  have mapped := (Section14DescendantSubmolecule.port_readers N.data N.wellFormed (otherChild) ((pRet) port)).1
  exact (congrArg (second source target iso slot child occupied).data.incidence.portAtom
    (port_read source target iso slot child occupied port)).trans
      (mapped.trans ((congrArg (TA) (Section14DescendantIsoCarriers.port_atom (I) child port)).trans
        ((atom_read source target iso slot child occupied port.atom).symm.trans (congrArg (aMap) original.symm))))

private theorem port_edge (port : (first source slot child occupied).data.incidence.Port) :
    (second source target iso slot child occupied).data.incidence.portEdge ((pMap) port) =
      (eMap) ((first source slot child occupied).data.incidence.portEdge port) := by
  obtain ⟨port, rfl⟩ := (SP).surjective port
  have original := (Section14DescendantSubmolecule.port_readers M.data M.wellFormed child port).2.1
  have mapped := (Section14DescendantSubmolecule.port_readers N.data N.wellFormed (otherChild) ((pRet) port)).2.1
  exact (congrArg (second source target iso slot child occupied).data.incidence.portEdge
    (port_read source target iso slot child occupied port)).trans
      (mapped.trans ((congrArg (TE) (Section14DescendantIsoCarriers.port_edge (I) child port)).trans
        ((edge_read source target iso slot child occupied port.edge).symm.trans (congrArg (eMap) original.symm))))

private theorem port_side (port : (first source slot child occupied).data.incidence.Port) :
    (second source target iso slot child occupied).data.incidence.portSide ((pMap) port) =
      (first source slot child occupied).data.incidence.portSide port := by
  obtain ⟨port, rfl⟩ := (SP).surjective port
  exact (congrArg (second source target iso slot child occupied).data.incidence.portSide
    (port_read source target iso slot child occupied port)).trans
    ((Section14DescendantSubmolecule.port_readers N.data N.wellFormed (otherChild) ((pRet) port)).2.2.trans
      (((I).portSide_map port.val).trans (Section14DescendantSubmolecule.port_readers M.data M.wellFormed child port).2.2.symm))

private def retainedLine {P : LabeledMolecule} {root : P.data.incidence.Atom}
    (edge : RetainedSubmoleculeEdge P.data (P.data.incidence.descendantsOf root)) :
    {line : P.data.incidence.Line // P.data.incidence.LineIntersectsAtomSet (P.data.incidence.descendantsOf root) line} :=
  ⟨P.data.incidence.lineOfEdge edge.val, by
    obtain ⟨port, attached, inside⟩ := edge.2
    exact ⟨P.data.incidence.portAtom port, inside, port, rfl, congrArg P.data.incidence.lineOfEdge attached⟩⟩

private theorem edge_line (edge : (first source slot child occupied).data.incidence.Edge) :
    (second source target iso slot child occupied).data.incidence.lineOfEdge ((eMap) edge) =
      (lMap) ((first source slot child occupied).data.incidence.lineOfEdge edge) := by
  obtain ⟨edge, rfl⟩ := (SE).surjective edge
  have original := Section14DescendantSubmolecule.edge_line M.data M.wellFormed child edge
  have mapped := Section14DescendantSubmolecule.edge_line N.data N.wellFormed (otherChild) ((eRet) edge)
  have natural : retainedLine ((eRet) edge) = (lRet) (retainedLine edge) := Subtype.ext ((I).lineOfEdge_map edge.val)
  exact (congrArg (second source target iso slot child occupied).data.incidence.lineOfEdge
    (edge_read source target iso slot child occupied edge)).trans
      (mapped.trans ((congrArg (TL) natural).trans
        ((line_read source target iso slot child occupied (retainedLine edge)).symm.trans (congrArg (lMap) original.symm))))

private theorem edge_form (edge : (first source slot child occupied).data.incidence.Edge) :
    (second source target iso slot child occupied).data.incidence.edgeForm ((eMap) edge) =
      (first source slot child occupied).data.incidence.edgeForm edge := by
  obtain ⟨edge, rfl⟩ := (SE).surjective edge
  have original := source.rootChildMolecule_edgeForm slot child occupied edge
  have mapped := target.rootChildMolecule_edgeForm slot (otherChild)
    (otherOccupied source target iso slot child occupied) ((eRet) edge)
  have test : ((eRet) edge).val = N.data.incidence.portEdge
      (if slot = 0 then target.rootPresentation.bottomFirst else target.rootPresentation.bottomSecond) ↔
    edge.val = M.data.incidence.portEdge
      (if slot = 0 then source.rootPresentation.bottomFirst else source.rootPresentation.bottomSecond) := by
    change (I).edgeEquiv edge.val = _ ↔ _
    rw [← source.root_bottomEdge_map target iso slot]
    exact (I).edgeEquiv.injective.eq_iff
  have actual := (congrArg (second source target iso slot child occupied).data.incidence.edgeForm
    (edge_read source target iso slot child occupied edge)).trans mapped
  by_cases entering : edge.val = M.data.incidence.portEdge
      (if slot = 0 then source.rootPresentation.bottomFirst else source.rootPresentation.bottomSecond)
  · exact (actual.trans (ite_eq_left (test.mpr entering))).trans (original.trans (ite_eq_left entering)).symm
  · exact (actual.trans (ite_eq_right (fun equal => entering (test.mp equal)))).trans
      (((I).edgeForm_map edge.val).trans (original.trans (ite_eq_right entering)).symm)

/-- Restricting the original whole-tree isomorphism gives complete raw
incidence preservation on the actual original child molecules. -/
def rawIso : RawIncidenceIso (first source slot child occupied).data.incidence
    (second source target iso slot child occupied).data.incidence := by
  letI : IsEmpty (first source slot child occupied).data.incidence.Link :=
    ⟨fun link => Fin.elim0 (Fin.cast (source.rootChildMolecule_member slot child occupied).noInitialLinks link.val)⟩
  letI : IsEmpty (second source target iso slot child occupied).data.incidence.Link :=
    ⟨fun link => Fin.elim0 (Fin.cast (target.rootChildMolecule_member slot (otherChild)
      (otherOccupied source target iso slot child occupied)).noInitialLinks link.val)⟩
  exact
    { atomEquiv := aMap
      edgeEquiv := eMap
      portEquiv := pMap
      lineEquiv := lMap
      linkEquiv := Equiv.equivOfIsEmpty _ _
      atomKind_map := atom_kind source target iso slot child occupied
      edgeForm_map := edge_form source target iso slot child occupied
      portEdge_map := port_edge source target iso slot child occupied
      portAtom_map := port_atom source target iso slot child occupied
      portSide_map := port_side source target iso slot child occupied
      lineOfEdge_map := edge_line source target iso slot child occupied }

/-- The induced child equivalence preserves every original Definition 3.3
field, including layers, initial links and the root label. -/
def labeledIso : LabeledMoleculeIso (first source slot child occupied) (second source target iso slot child occupied) :=
  (source.rootChildMolecule_member slot child occupied).extendRawIso
    (target.rootChildMolecule_member slot (otherChild) (otherOccupied source target iso slot child occupied))
      (rawIso source target iso slot child occupied)

end
end Boltzmann.Molecule.Section14TreeIsoChildIncidence
