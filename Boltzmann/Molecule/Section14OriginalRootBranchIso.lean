module

public import Boltzmann.Molecule.Section14TreeBranchIncidence
public import Boltzmann.Molecule.Section14ChildIsoOriginalEdgeForms

/-! # Proposition 14.4: the original branch incidence isomorphism data -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical
noncomputable section

/-- Exact original branch incidence, with its original entering edge and
particle retained. Both actual-child and empty-branch producers supply this
structure before it is used in the whole-tree reconstruction. -/
structure Section14OriginalRootBranchIso {n m : ℕ} {M N : LabeledMolecule}
    (source : Section14DescendantTree n M) (target : Section14DescendantTree m N) (slot : Fin 2) where
  atomEquiv : M.section14OriginalChildDescendants
      (M.section14RootAtom source.uniqueRoot source.connected source.hasAtom) source.rootPresentation slot ≃
    N.section14OriginalChildDescendants
      (N.section14RootAtom target.uniqueRoot target.connected target.hasAtom) target.rootPresentation slot
  portEquiv : source.rootBranchPorts slot ≃ target.rootBranchPorts slot
  edgeEquiv : source.rootBranchEdges slot ≃ target.rootBranchEdges slot
  lineEquiv : M.section14OriginalBranchLines
      (M.section14RootAtom source.uniqueRoot source.connected source.hasAtom) source.rootPresentation slot ≃
    N.section14OriginalBranchLines
      (N.section14RootAtom target.uniqueRoot target.connected target.hasAtom) target.rootPresentation slot
  atomKind_map : ∀ atom, N.data.incidence.atomKind (atomEquiv atom).val = M.data.incidence.atomKind atom.val
  edgeForm_map : ∀ edge, N.data.incidence.edgeForm (edgeEquiv edge).val = M.data.incidence.edgeForm edge.val
  portAtom_map : ∀ port, target.rootBranchPortAtom slot (portEquiv port) = atomEquiv (source.rootBranchPortAtom slot port)
  portEdge_map : ∀ port, target.rootBranchPortEdge slot (portEquiv port) = edgeEquiv (source.rootBranchPortEdge slot port)
  portSide_map : ∀ port, N.data.incidence.portSide (portEquiv port).val = M.data.incidence.portSide port.val
  lineOfEdge_map : ∀ edge, target.rootBranchEdgeLine slot (edgeEquiv edge) = lineEquiv (source.rootBranchEdgeLine slot edge)
  bottomEdge_map : edgeEquiv (source.rootBranchBottomEdge slot) = target.rootBranchBottomEdge slot

namespace Section14OriginalRootBranchIso

/-- The original entering particle correspondence follows from the exact
edge owner and entering-edge correspondence. -/
theorem bottomLine_map {n m : ℕ} {M N : LabeledMolecule}
    {source : Section14DescendantTree n M} {target : Section14DescendantTree m N} {slot : Fin 2}
    (iso : Section14OriginalRootBranchIso source target slot) :
    iso.lineEquiv (source.rootBranchBottomLine slot) = target.rootBranchBottomLine slot := by
  change iso.lineEquiv (source.rootBranchEdgeLine slot (source.rootBranchBottomEdge slot)) =
    target.rootBranchEdgeLine slot (target.rootBranchBottomEdge slot)
  rw [← iso.lineOfEdge_map, iso.bottomEdge_map]

end Section14OriginalRootBranchIso
end
end Boltzmann.Molecule
