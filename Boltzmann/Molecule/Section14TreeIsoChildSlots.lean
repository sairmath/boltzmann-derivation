module

public import Boltzmann.Molecule.Section14TreeIsoRootPresentation
public import Boltzmann.Molecule.Section14RootChildMolecule

/-! # Proposition 14.4: original isomorphisms preserve the intrinsic child slots -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14DescendantTree
open Classical
noncomputable section

variable {n m : ℕ} {M N : LabeledMolecule}
  (source : Section14DescendantTree n M) (target : Section14DescendantTree m N)
  (iso : LabeledMoleculeIso M N)

local notation "R" => M.section14RootAtom source.uniqueRoot source.connected source.hasAtom
local notation "Q" => N.section14RootAtom target.uniqueRoot target.connected target.hasAtom

/-- The actual entering edge in each intrinsic ordered slot is preserved. -/
theorem root_bottomEdge_map (slot : Fin 2) :
    iso.dataIso.incidenceIso.edgeEquiv (M.data.incidence.portEdge
      (if slot = 0 then source.rootPresentation.bottomFirst else source.rootPresentation.bottomSecond)) =
    N.data.incidence.portEdge
      (if slot = 0 then target.rootPresentation.bottomFirst else target.rootPresentation.bottomSecond) := by
  rw [← iso.dataIso.incidenceIso.portEdge_map]
  have ports := source.rootPresentation_map target iso
  fin_cases slot
  · exact congrArg N.data.incidence.portEdge ports.1
  · exact congrArg N.data.incidence.portEdge ports.2.1

/-- An occupied slot maps to the same slot and corresponding original child atom. -/
theorem root_child_occupied_map (slot : Fin 2) (child : M.data.incidence.Atom)
    (occupied : M.section14OriginalChildAtSlot (R) source.rootPresentation slot = some child) :
    N.section14OriginalChildAtSlot (Q) target.rootPresentation slot =
      some (iso.dataIso.incidenceIso.atomEquiv child) := by
  apply (N.section14OriginalChildAtSlot_some_iff _ _ _ _).mpr
  have via := iso.dataIso.incidenceIso.parentVia
    ((M.section14OriginalChildAtSlot_some_iff _ _ _ _).mp occupied)
  have roots := iso.section14RootAtom_map source.uniqueRoot target.uniqueRoot source.connected target.connected
    source.hasAtom target.hasAtom
  exact (congrArg₂ (fun edge root => N.data.incidence.ParentVia edge root
    (iso.dataIso.incidenceIso.atomEquiv child)) (source.root_bottomEdge_map target iso slot) roots).mp via

/-- The complete optional child in each original slot is preserved,
including absent branches. -/
theorem root_child_map (slot : Fin 2) :
    Option.map iso.dataIso.incidenceIso.atomEquiv
      (M.section14OriginalChildAtSlot (R) source.rootPresentation slot) =
        N.section14OriginalChildAtSlot (Q) target.rootPresentation slot := by
  cases occupied : M.section14OriginalChildAtSlot (R) source.rootPresentation slot with
  | some child => exact (source.root_child_occupied_map target iso slot child occupied).symm
  | none =>
      cases other : N.section14OriginalChildAtSlot (Q) target.rootPresentation slot with
      | none => rfl
      | some child =>
          have original := target.root_child_occupied_map source iso.symm slot child other
          rw [occupied] at original
          cases original

end
end Boltzmann.Molecule.Section14DescendantTree
