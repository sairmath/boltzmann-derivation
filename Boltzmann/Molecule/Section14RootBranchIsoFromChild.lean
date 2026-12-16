module

public import Boltzmann.Molecule.Section14OriginalRootBranchIso

/-! # Proposition 14.4: the actual child produces its original branch isomorphism -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14OriginalRootBranchIso
open Classical
noncomputable section

section Coordinates

variable {n : ℕ} {M : LabeledMolecule} (tree : Section14DescendantTree n M)
  (slot : Fin 2) (child : M.data.incidence.Atom)
  (occupied : M.section14OriginalChildAtSlot
    (M.section14RootAtom tree.uniqueRoot tree.connected tree.hasAtom) tree.rootPresentation slot = some child)

local notation "R" => M.section14RootAtom tree.uniqueRoot tree.connected tree.hasAtom

private def branchAtoms : M.section14OriginalChildDescendants (R) tree.rootPresentation slot ≃
    RetainedSubmoleculeAtom M.data (M.data.incidence.descendantsOf child) :=
  Equiv.subtypeEquivRight (fun _ => by simp only [LabeledMolecule.section14OriginalChildDescendants, occupied])

private def branchPorts : tree.rootBranchPorts slot ≃
    RetainedSubmoleculePort M.data (M.data.incidence.descendantsOf child) :=
  Equiv.subtypeEquivRight (fun _ => by
    simp only [Section14DescendantTree.rootBranchPorts, Finset.mem_filter, Finset.mem_univ, true_and,
      LabeledMolecule.section14OriginalChildDescendants, occupied])

private def branchEdges : tree.rootBranchEdges slot ≃
    RetainedSubmoleculeEdge M.data (M.data.incidence.descendantsOf child) :=
  Equiv.subtypeEquivRight (fun _ => by
    simp only [Section14DescendantTree.rootBranchEdges, occupied, Finset.mem_filter, Finset.mem_univ, true_and])

private def branchLines : M.section14OriginalBranchLines (R) tree.rootPresentation slot ≃
    {line : M.data.incidence.Line // M.data.incidence.LineIntersectsAtomSet (M.data.incidence.descendantsOf child) line} :=
  Equiv.subtypeEquivRight (fun _ => by
    simp only [LabeledMolecule.section14OriginalBranchLines, occupied, Finset.mem_filter, Finset.mem_univ, true_and])

end Coordinates

variable {n m : ℕ} {M N : LabeledMolecule}
  (source : Section14DescendantTree n M) (target : Section14DescendantTree m N)
  (slot : Fin 2) (child : M.data.incidence.Atom) (otherChild : N.data.incidence.Atom)
  (occupied : M.section14OriginalChildAtSlot
    (M.section14RootAtom source.uniqueRoot source.connected source.hasAtom) source.rootPresentation slot = some child)
  (otherOccupied : N.section14OriginalChildAtSlot
    (N.section14RootAtom target.uniqueRoot target.connected target.hasAtom) target.rootPresentation slot = some otherChild)
  (iso : LabeledMoleculeIso (source.rootChildMolecule slot child occupied)
    (target.rootChildMolecule slot otherChild otherOccupied))

local notation "SA" => branchAtoms source slot child occupied
local notation "TA" => branchAtoms target slot otherChild otherOccupied
local notation "SP" => branchPorts source slot child occupied
local notation "TP" => branchPorts target slot otherChild otherOccupied
local notation "SE" => branchEdges source slot child occupied
local notation "TE" => branchEdges target slot otherChild otherOccupied
local notation "SL" => branchLines source slot child occupied
local notation "TL" => branchLines target slot otherChild otherOccupied
local notation "aMap" => Section14ChildIsoOriginalCarriers.atomEquiv source target slot child otherChild occupied otherOccupied iso
local notation "pMap" => Section14ChildIsoOriginalCarriers.portEquiv source target slot child otherChild occupied otherOccupied iso
local notation "eMap" => Section14ChildIsoOriginalCarriers.edgeEquiv source target slot child otherChild occupied otherOccupied iso
local notation "lMap" => Section14ChildIsoOriginalCarriers.lineEquiv source target slot child otherChild occupied otherOccupied iso

/-- Every complete actual child isomorphism supplies all original branch
incidence fields, including the restored entering bond, from proved readers. -/
def ofChildIso : Section14OriginalRootBranchIso source target slot where
  atomEquiv := (SA).trans ((aMap).trans (TA).symm)
  portEquiv := (SP).trans ((pMap).trans (TP).symm)
  edgeEquiv := (SE).trans ((eMap).trans (TE).symm)
  lineEquiv := (SL).trans ((lMap).trans (TL).symm)
  atomKind_map := fun atom => Section14ChildIsoOriginalCarriers.atom_kind
    source target slot child otherChild occupied otherOccupied iso ((SA) atom)
  edgeForm_map := fun edge => Section14ChildIsoOriginalCarriers.original_edge_form
    source target slot child otherChild occupied otherOccupied iso ((SE) edge)
  portAtom_map := fun port => by
    apply Subtype.ext
    have reader := Section14ChildIsoOriginalCarriers.port_atom
      source target slot child otherChild occupied otherOccupied iso ((SP) port)
    have value := congrArg Subtype.val reader
    exact value
  portEdge_map := fun port => by
    apply Subtype.ext
    have reader := Section14ChildIsoOriginalCarriers.port_edge
      source target slot child otherChild occupied otherOccupied iso ((SP) port)
    have value := congrArg Subtype.val reader
    exact value
  portSide_map := fun port => Section14ChildIsoOriginalCarriers.port_side
    source target slot child otherChild occupied otherOccupied iso ((SP) port)
  lineOfEdge_map := fun edge => by
    apply Subtype.ext
    have reader := Section14ChildIsoOriginalCarriers.edge_line
      source target slot child otherChild occupied otherOccupied iso ((SE) edge)
    have value := congrArg Subtype.val reader
    exact value
  bottomEdge_map := by
    apply Subtype.ext
    have reader := Section14ChildIsoOriginalCarriers.entering_edge
      source target slot child otherChild occupied otherOccupied iso
    have value := congrArg Subtype.val reader
    exact value

end
end Boltzmann.Molecule.Section14OriginalRootBranchIso
