module

public import Boltzmann.Molecule.Section14TreeRootEdgePartition
public import Boltzmann.Molecule.Definition73SharedBondReadAfterWrite

/-! # Proposition 14.4: the root's intrinsic finite incidence coordinates -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14DescendantTree
open Classical
noncomputable section

variable {n : ℕ} {M : LabeledMolecule} (tree : Section14DescendantTree n M)

local notation "R" => M.section14RootAtom tree.uniqueRoot tree.connected tree.hasAtom

private def rootPortAt (index : Side × Fin 2) : M.data.incidence.Port :=
  match index.1 with
  | .bottom => tree.rootPresentation.bottomPortAtSlot index.2
  | .top => tree.rootPresentation.topPortAtSlot index.2

private theorem rootPortAt_read (index : Side × Fin 2) :
    M.data.incidence.portAtom (rootPortAt tree index) = (R) ∧
      M.data.incidence.portSide (rootPortAt tree index) = index.1 := by
  rcases index with ⟨side, slot⟩
  cases side with
  | bottom => exact (M.data.incidence.mem_bottomPortsAt (R) _).mp (tree.rootPresentation.bottomPortAtSlot_mem slot)
  | top => exact (M.data.incidence.mem_topPortsAt (R) _).mp (tree.rootPresentation.topPortAtSlot_mem slot)

private def rootPortIn (index : Side × Fin 2) : M.data.incidence.portsAtAtom (R) :=
  ⟨rootPortAt tree index, (M.data.incidence.mem_portsAtAtom (R) _).mpr (rootPortAt_read tree index).1⟩

/-- The four original root ports have exact side/serial-slot coordinates,
using the intrinsic order determined by the fixed root top end. -/
def rootPortCoordinates : Side × Fin 2 ≃ M.data.incidence.portsAtAtom (R) := by
  apply Equiv.ofBijective (rootPortIn tree)
  constructor
  · rintro ⟨firstSide, firstSlot⟩ ⟨secondSide, secondSlot⟩ same
    have ports := congrArg Subtype.val same
    have sides : firstSide = secondSide :=
      (rootPortAt_read tree (firstSide, firstSlot)).2.symm.trans
        ((congrArg M.data.incidence.portSide ports).trans (rootPortAt_read tree (secondSide, secondSlot)).2)
    cases sides
    apply congrArg (fun slot : Fin 2 => (firstSide, slot))
    cases firstSide with
    | bottom => exact tree.rootPresentation.bottomPortAtSlot_injective ports
    | top => exact tree.rootPresentation.topPortAtSlot_injective ports
  · intro port
    have atRoot := (M.data.incidence.mem_portsAtAtom (R) port.1).mp port.2
    cases side : M.data.incidence.portSide port.1 with
    | bottom =>
        rcases tree.rootPresentation.bottom_exhaustive port.1
            ((M.data.incidence.mem_bottomPortsAt (R) port.1).mpr ⟨atRoot, side⟩) with first | second
        · exact ⟨(.bottom, 0), Subtype.ext first.symm⟩
        · exact ⟨(.bottom, 1), Subtype.ext second.symm⟩
    | top =>
        rcases tree.rootPresentation.top_exhaustive port.1
            ((M.data.incidence.mem_topPortsAt (R) port.1).mpr ⟨atRoot, side⟩) with first | second
        · exact ⟨(.top, 0), Subtype.ext first.symm⟩
        · exact ⟨(.top, 1), Subtype.ext second.symm⟩

/-- The port coordinates read the literal existing branch-presentation
port and its original local side. -/
theorem rootPortCoordinates_read (index : Side × Fin 2) :
    (tree.rootPortCoordinates index).val =
        (match index.1 with
        | .bottom => tree.rootPresentation.bottomPortAtSlot index.2
        | .top => tree.rootPresentation.topPortAtSlot index.2) ∧
      M.data.incidence.portSide (tree.rootPortCoordinates index).val = index.1 :=
  ⟨rfl, (rootPortAt_read tree index).2⟩

local notation "TopEdges" => ({M.data.incidence.portEdge tree.rootPresentation.topFirst,
  M.data.incidence.portEdge tree.rootPresentation.topSecond} : Finset M.data.incidence.Edge)

private def rootTopEdgeIn (slot : Fin 2) : TopEdges :=
  ⟨tree.rootPresentation.topEdgeAtSlot slot, by
    fin_cases slot
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

/-- The two original root top ends are exactly the fixed and free top
slots; this chart retains each original edge identity. -/
def rootTopEdgeCoordinates : Fin 2 ≃ TopEdges := by
  apply Equiv.ofBijective (rootTopEdgeIn tree)
  constructor
  · intro first second same
    have edges := congrArg Subtype.val same
    fin_cases first <;> fin_cases second
    · rfl
    · exact False.elim (tree.root_top_edges_ne edges)
    · exact False.elim (tree.root_top_edges_ne edges.symm)
    · rfl
  · intro edge
    rcases Finset.mem_insert.mp edge.2 with first | second
    · exact ⟨0, Subtype.ext first.symm⟩
    · exact ⟨1, Subtype.ext (Finset.mem_singleton.mp second).symm⟩

/-- The top-edge chart reads the original edge in the chosen top slot. -/
theorem rootTopEdgeCoordinates_read (slot : Fin 2) :
    (tree.rootTopEdgeCoordinates slot).val = tree.rootPresentation.topEdgeAtSlot slot := rfl

end
end Boltzmann.Molecule.Section14DescendantTree
