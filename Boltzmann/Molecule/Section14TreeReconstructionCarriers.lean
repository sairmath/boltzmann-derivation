module

public import Boltzmann.Molecule.Section14RootBranchIsoFromClass

/-! # Proposition 14.4: glue the original root and two branch carrier maps -/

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
local notation "SD" => M.section14OriginalChildDescendants (SR) source.rootPresentation
local notation "TD" => N.section14OriginalChildDescendants (TR) target.rootPresentation
local notation "SL" => M.section14OriginalBranchLines (SR) source.rootPresentation
local notation "TL" => N.section14OriginalBranchLines (TR) target.rootPresentation

private def rootAtomMap : ({(SR)} : Finset M.data.incidence.Atom) ≃ ({(TR)} : Finset N.data.incidence.Atom) where
  toFun := fun _ => ⟨(TR), Finset.mem_singleton_self _⟩
  invFun := fun _ => ⟨(SR), Finset.mem_singleton_self _⟩
  left_inv := fun atom => Subtype.ext (Finset.mem_singleton.mp atom.property).symm
  right_inv := fun atom => Subtype.ext (Finset.mem_singleton.mp atom.property).symm

/-- Glue the original root atom and the two actual child atom bijections. -/
def atomEquiv : M.data.incidence.Atom ≃ N.data.incidence.Atom :=
  source.rootAtomEquiv.symm.trans
    ((Equiv.sumCongr (rootAtomMap source target) (Equiv.sumCongr first.atomEquiv second.atomEquiv)).trans target.rootAtomEquiv)

/-- Glue the four intrinsic root ports and both original child port bijections. -/
def portEquiv : M.data.incidence.Port ≃ N.data.incidence.Port :=
  source.rootPortEquiv.symm.trans
    ((Equiv.sumCongr (source.rootPortCoordinates.symm.trans target.rootPortCoordinates)
      (Equiv.sumCongr first.portEquiv second.portEquiv)).trans target.rootPortEquiv)

/-- Glue the two intrinsic top ends and both original branch edge bijections. -/
def edgeEquiv : M.data.incidence.Edge ≃ N.data.incidence.Edge :=
  source.rootEdgeEquiv.symm.trans
    ((Equiv.sumCongr (source.rootTopEdgeCoordinates.symm.trans target.rootTopEdgeCoordinates)
      (Equiv.sumCongr first.edgeEquiv second.edgeEquiv)).trans target.rootEdgeEquiv)

/-- Glue exactly the two original branch particle bijections. -/
def lineEquiv : M.data.incidence.Line ≃ N.data.incidence.Line :=
  source.rootLineEquiv.symm.trans ((Equiv.sumCongr first.lineEquiv second.lineEquiv).trans target.rootLineEquiv)

local notation "atoms" => atomEquiv source target first second
local notation "ports" => portEquiv source target first second
local notation "edges" => edgeEquiv source target first second
local notation "lines" => lineEquiv source target first second

/-- The glued atom map sends the actual original root to the actual root. -/
theorem atom_root : (atoms) (SR) = (TR) := by
  change (atoms) (source.rootAtomEquiv (.inl ⟨(SR), Finset.mem_singleton_self _⟩)) = _
  simp only [atomEquiv, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl]
  rfl

/-- The glued atom map reads the actual first branch map. -/
theorem atom_first (value : SD 0) :
    (atoms) value.val = (first.atomEquiv value).val := by
  change (atoms) (source.rootAtomEquiv (.inr (.inl value))) =
    target.rootAtomEquiv (.inr (.inl (first.atomEquiv value)))
  simp only [atomEquiv, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr]

/-- The glued atom map reads the actual second branch map. -/
theorem atom_second (value : SD 1) :
    (atoms) value.val = (second.atomEquiv value).val := by
  change (atoms) (source.rootAtomEquiv (.inr (.inr value))) =
    target.rootAtomEquiv (.inr (.inr (second.atomEquiv value)))
  simp only [atomEquiv, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr]

/-- The glued port map reads the actual first branch map. -/
theorem port_first (value : source.rootBranchPorts 0) :
    (ports) value.val = (first.portEquiv value).val := by
  change (ports) (source.rootPortEquiv (.inr (.inl value))) =
    target.rootPortEquiv (.inr (.inl (first.portEquiv value)))
  simp only [portEquiv, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr]

/-- The glued port map reads the actual second branch map. -/
theorem port_second (value : source.rootBranchPorts 1) :
    (ports) value.val = (second.portEquiv value).val := by
  change (ports) (source.rootPortEquiv (.inr (.inr value))) =
    target.rootPortEquiv (.inr (.inr (second.portEquiv value)))
  simp only [portEquiv, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr]

/-- The glued edge map reads the actual first branch map. -/
theorem edge_first (value : source.rootBranchEdges 0) :
    (edges) value.val = (first.edgeEquiv value).val := by
  change (edges) (source.rootEdgeEquiv (.inr (.inl value))) =
    target.rootEdgeEquiv (.inr (.inl (first.edgeEquiv value)))
  simp only [edgeEquiv, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr]

/-- The glued edge map reads the actual second branch map. -/
theorem edge_second (value : source.rootBranchEdges 1) :
    (edges) value.val = (second.edgeEquiv value).val := by
  change (edges) (source.rootEdgeEquiv (.inr (.inr value))) =
    target.rootEdgeEquiv (.inr (.inr (second.edgeEquiv value)))
  simp only [edgeEquiv, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr]

/-- The glued port map preserves the root's exact side/serial-slot coordinates. -/
theorem port_root (index : Side × Fin 2) :
    (ports) (source.rootPortCoordinates index).val = (target.rootPortCoordinates index).val := by
  change (ports) (source.rootPortEquiv (.inl (source.rootPortCoordinates index))) =
    target.rootPortEquiv (.inl (target.rootPortCoordinates index))
  simp only [portEquiv, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl]

/-- The glued edge map preserves the original two top-end coordinates. -/
theorem edge_top (slot : Fin 2) :
    (edges) (source.rootTopEdgeCoordinates slot).val = (target.rootTopEdgeCoordinates slot).val := by
  change (edges) (source.rootEdgeEquiv (.inl (source.rootTopEdgeCoordinates slot))) =
    target.rootEdgeEquiv (.inl (target.rootTopEdgeCoordinates slot))
  simp only [edgeEquiv, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl]

/-- The glued particle map reads the actual first branch particle map. -/
theorem line_first (value : SL 0) :
    (lines) value.val = (first.lineEquiv value).val := by
  change (lines) (source.rootLineEquiv (.inl value)) =
    target.rootLineEquiv (.inl (first.lineEquiv value))
  simp only [lineEquiv, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl]

/-- The glued particle map reads the actual second branch particle map. -/
theorem line_second (value : SL 1) :
    (lines) value.val = (second.lineEquiv value).val := by
  change (lines) (source.rootLineEquiv (.inr value)) =
    target.rootLineEquiv (.inr (second.lineEquiv value))
  simp only [lineEquiv, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr]

/-- Both actual entering bottom edges are aligned by the glued edge map. -/
theorem edge_bottom (slot : Fin 2) :
    (edges) (source.rootBranchBottomEdge slot).val = (target.rootBranchBottomEdge slot).val := by
  fin_cases slot
  · exact (edge_first source target first second (source.rootBranchBottomEdge 0)).trans
      (congrArg Subtype.val first.bottomEdge_map)
  · exact (edge_second source target first second (source.rootBranchBottomEdge 1)).trans
      (congrArg Subtype.val second.bottomEdge_map)

/-- Both actual entering particles are aligned by the glued particle map. -/
theorem line_bottom (slot : Fin 2) :
    (lines) (source.rootBranchBottomLine slot).val = (target.rootBranchBottomLine slot).val := by
  fin_cases slot
  · exact (line_first source target first second (source.rootBranchBottomLine 0)).trans
      (congrArg Subtype.val first.bottomLine_map)
  · exact (line_second source target first second (source.rootBranchBottomLine 1)).trans
      (congrArg Subtype.val second.bottomLine_map)

end
end Boltzmann.Molecule.Section14TreeReconstruction
