module

public import Boltzmann.Molecule.Section14TreeReconstructionCarriers

/-! # Proposition 14.4: the glued carrier maps preserve complete original incidence -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14TreeReconstruction
open Classical
noncomputable section

variable {n m : ℕ} {M N : LabeledMolecule}
  (source : Section14DescendantTree n M) (target : Section14DescendantTree m N)
  (first : Section14OriginalRootBranchIso source target 0)
  (second : Section14OriginalRootBranchIso source target 1)

local notation "SR" => M.section14RootAtom source.uniqueRoot source.connected source.hasAtom
local notation "TR" => N.section14RootAtom target.uniqueRoot target.connected target.hasAtom
local notation "atoms" => atomEquiv source target first second
local notation "ports" => portEquiv source target first second
local notation "edges" => edgeEquiv source target first second
local notation "lines" => lineEquiv source target first second

/-- The glued original atom bijection preserves C/O kinds, using only
equality of the original root kind and the produced branch isomorphisms. -/
theorem atom_kind (rootKind : N.data.incidence.atomKind (TR) = M.data.incidence.atomKind (SR))
    (atom : M.data.incidence.Atom) : N.data.incidence.atomKind ((atoms) atom) = M.data.incidence.atomKind atom := by
  obtain ⟨index, rfl⟩ := source.rootAtomEquiv.surjective atom
  rcases index with root | (atom | atom)
  · change N.data.incidence.atomKind ((atoms) root.val) = M.data.incidence.atomKind root.val
    rw [Finset.mem_singleton.mp root.property, atom_root source target first second]
    exact rootKind
  · change N.data.incidence.atomKind ((atoms) atom.val) = M.data.incidence.atomKind atom.val
    rw [atom_first source target first second]
    exact first.atomKind_map atom
  · change N.data.incidence.atomKind ((atoms) atom.val) = M.data.incidence.atomKind atom.val
    rw [atom_second source target first second]
    exact second.atomKind_map atom

/-- The glued edge bijection preserves every original bond and end status. -/
theorem edge_form (edge : M.data.incidence.Edge) :
    N.data.incidence.edgeForm ((edges) edge) = M.data.incidence.edgeForm edge := by
  obtain ⟨index, rfl⟩ := source.rootEdgeEquiv.surjective edge
  rcases index with root | (edge | edge)
  · obtain ⟨slot, rfl⟩ := source.rootTopEdgeCoordinates.surjective root
    change N.data.incidence.edgeForm ((edges) (source.rootTopEdgeCoordinates slot).val) =
      M.data.incidence.edgeForm (source.rootTopEdgeCoordinates slot).val
    rw [edge_top source target first second]
    fin_cases slot
    · exact target.root_topFirst_fixed.trans source.root_topFirst_fixed.symm
    · exact target.root_topSecond_free.trans source.root_topSecond_free.symm
  · change N.data.incidence.edgeForm ((edges) edge.val) = M.data.incidence.edgeForm edge.val
    rw [edge_first source target first second]
    exact first.edgeForm_map edge
  · change N.data.incidence.edgeForm ((edges) edge.val) = M.data.incidence.edgeForm edge.val
    rw [edge_second source target first second]
    exact second.edgeForm_map edge

/-- The glued port and atom bijections preserve the actual port-to-atom map. -/
theorem port_atom (port : M.data.incidence.Port) :
    N.data.incidence.portAtom ((ports) port) = (atoms) (M.data.incidence.portAtom port) := by
  obtain ⟨index, rfl⟩ := source.rootPortEquiv.surjective port
  rcases index with root | (port | port)
  · obtain ⟨index, rfl⟩ := source.rootPortCoordinates.surjective root
    change N.data.incidence.portAtom ((ports) (source.rootPortCoordinates index).val) =
      (atoms) (M.data.incidence.portAtom (source.rootPortCoordinates index).val)
    rw [port_root source target first second]
    have sourceRoot := (M.data.incidence.mem_portsAtAtom (SR) _).mp (source.rootPortCoordinates index).property
    have targetRoot := (N.data.incidence.mem_portsAtAtom (TR) _).mp (target.rootPortCoordinates index).property
    rw [sourceRoot, targetRoot, atom_root source target first second]
  · change N.data.incidence.portAtom ((ports) port.val) = (atoms) (source.rootBranchPortAtom 0 port).val
    rw [port_first source target first second, atom_first source target first second]
    have reader := first.portAtom_map port
    have value := congrArg Subtype.val reader
    exact value
  · change N.data.incidence.portAtom ((ports) port.val) = (atoms) (source.rootBranchPortAtom 1 port).val
    rw [port_second source target first second, atom_second source target first second]
    have reader := second.portAtom_map port
    have value := congrArg Subtype.val reader
    exact value

/-- The glued port and edge bijections preserve every original incidence,
including the two incoming bonds at the root. -/
theorem port_edge (port : M.data.incidence.Port) :
    N.data.incidence.portEdge ((ports) port) = (edges) (M.data.incidence.portEdge port) := by
  obtain ⟨index, rfl⟩ := source.rootPortEquiv.surjective port
  rcases index with root | (port | port)
  · obtain ⟨⟨side, slot⟩, rfl⟩ := source.rootPortCoordinates.surjective root
    change N.data.incidence.portEdge ((ports) (source.rootPortCoordinates (side, slot)).val) =
      (edges) (M.data.incidence.portEdge (source.rootPortCoordinates (side, slot)).val)
    rw [port_root source target first second]
    cases side with
    | bottom => exact (edge_bottom source target first second slot).symm
    | top => exact (edge_top source target first second slot).symm
  · change N.data.incidence.portEdge ((ports) port.val) = (edges) (source.rootBranchPortEdge 0 port).val
    rw [port_first source target first second, edge_first source target first second]
    have reader := first.portEdge_map port
    have value := congrArg Subtype.val reader
    exact value
  · change N.data.incidence.portEdge ((ports) port.val) = (edges) (source.rootBranchPortEdge 1 port).val
    rw [port_second source target first second, edge_second source target first second]
    have reader := second.portEdge_map port
    have value := congrArg Subtype.val reader
    exact value

/-- The glued port bijection preserves every original local side. -/
theorem port_side (port : M.data.incidence.Port) :
    N.data.incidence.portSide ((ports) port) = M.data.incidence.portSide port := by
  obtain ⟨index, rfl⟩ := source.rootPortEquiv.surjective port
  rcases index with root | (port | port)
  · obtain ⟨index, rfl⟩ := source.rootPortCoordinates.surjective root
    change N.data.incidence.portSide ((ports) (source.rootPortCoordinates index).val) =
      M.data.incidence.portSide (source.rootPortCoordinates index).val
    rw [port_root source target first second]
    exact (target.rootPortCoordinates_read index).2.trans (source.rootPortCoordinates_read index).2.symm
  · change N.data.incidence.portSide ((ports) port.val) = M.data.incidence.portSide port.val
    rw [port_first source target first second]
    exact first.portSide_map port
  · change N.data.incidence.portSide ((ports) port.val) = M.data.incidence.portSide port.val
    rw [port_second source target first second]
    exact second.portSide_map port

private theorem top_owner {k : ℕ} {P : LabeledMolecule} (tree : Section14DescendantTree k P) (slot : Fin 2) :
    P.data.incidence.lineOfEdge (tree.rootTopEdgeCoordinates slot).val = (tree.rootBranchBottomLine slot).val := by
  fin_cases slot
  · exact tree.rootPresentation.first_serial.2.2.symm
  · exact tree.rootPresentation.second_serial.2.2.symm

/-- The glued original edge and particle bijections preserve each exact
edge owner, including both root top ends and the entering branch particles. -/
theorem edge_line (edge : M.data.incidence.Edge) :
    N.data.incidence.lineOfEdge ((edges) edge) = (lines) (M.data.incidence.lineOfEdge edge) := by
  obtain ⟨index, rfl⟩ := source.rootEdgeEquiv.surjective edge
  rcases index with root | (edge | edge)
  · obtain ⟨slot, rfl⟩ := source.rootTopEdgeCoordinates.surjective root
    change N.data.incidence.lineOfEdge ((edges) (source.rootTopEdgeCoordinates slot).val) =
      (lines) (M.data.incidence.lineOfEdge (source.rootTopEdgeCoordinates slot).val)
    rw [edge_top source target first second, top_owner target slot, top_owner source slot,
      line_bottom source target first second]
  · change N.data.incidence.lineOfEdge ((edges) edge.val) = (lines) (source.rootBranchEdgeLine 0 edge).val
    rw [edge_first source target first second, line_first source target first second]
    have reader := first.lineOfEdge_map edge
    have value := congrArg Subtype.val reader
    exact value
  · change N.data.incidence.lineOfEdge ((edges) edge.val) = (lines) (source.rootBranchEdgeLine 1 edge).val
    rw [edge_second source target first second, line_second source target first second]
    have reader := second.lineOfEdge_map edge
    have value := congrArg Subtype.val reader
    exact value

end
end Boltzmann.Molecule.Section14TreeReconstruction
