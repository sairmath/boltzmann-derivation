module

public import Boltzmann.Molecule.Section14OriginalRootBranchIso

/-! # Proposition 14.4: the actual zero-atom input branch isomorphism -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14OriginalRootBranchIso
open Classical
noncomputable section

section EmptyBranch

variable {n : ℕ} {M : LabeledMolecule} (tree : Section14DescendantTree n M) (slot : Fin 2)
  (absent : M.section14OriginalChildAtSlot
    (M.section14RootAtom tree.uniqueRoot tree.connected tree.hasAtom) tree.rootPresentation slot = none)

local notation "R" => M.section14RootAtom tree.uniqueRoot tree.connected tree.hasAtom

include absent

private theorem emptyAtom (atom : M.section14OriginalChildDescendants (R) tree.rootPresentation slot) : False := by
  have member := atom.property
  simp only [LabeledMolecule.section14OriginalChildDescendants, absent, Finset.notMem_empty] at member

private theorem emptyPort (port : tree.rootBranchPorts slot) : False := by
  have member := (Finset.mem_filter.mp port.property).2
  simp only [LabeledMolecule.section14OriginalChildDescendants, absent, Finset.notMem_empty] at member

private theorem emptyEdge (edge : tree.rootBranchEdges slot) : edge = tree.rootBranchBottomEdge slot := by
  apply Subtype.ext
  change edge.val = M.data.incidence.portEdge
    (if slot = 0 then tree.rootPresentation.bottomFirst else tree.rootPresentation.bottomSecond)
  simpa only [Section14DescendantTree.rootBranchEdges, absent, Finset.mem_singleton] using edge.property

private theorem emptyLine (line : M.section14OriginalBranchLines (R) tree.rootPresentation slot) :
    line = tree.rootBranchBottomLine slot := by
  apply Subtype.ext
  change line.val = M.data.incidence.lineOfEdge (M.data.incidence.portEdge
    (if slot = 0 then tree.rootPresentation.bottomFirst else tree.rootPresentation.bottomSecond))
  simpa only [LabeledMolecule.section14OriginalBranchLines, absent, Finset.mem_singleton] using line.property

end EmptyBranch

/-- Two absent actual branches are isomorphic with their original free
bottom end and original single particle retained. -/
def ofEmpty {n m : ℕ} {M N : LabeledMolecule}
    (source : Section14DescendantTree n M) (target : Section14DescendantTree m N) (slot : Fin 2)
    (sourceAbsent : M.section14OriginalChildAtSlot
      (M.section14RootAtom source.uniqueRoot source.connected source.hasAtom) source.rootPresentation slot = none)
    (targetAbsent : N.section14OriginalChildAtSlot
      (N.section14RootAtom target.uniqueRoot target.connected target.hasAtom) target.rootPresentation slot = none) :
    Section14OriginalRootBranchIso source target slot := by
  letI : IsEmpty (M.section14OriginalChildDescendants
      (M.section14RootAtom source.uniqueRoot source.connected source.hasAtom) source.rootPresentation slot) :=
    ⟨emptyAtom source slot sourceAbsent⟩
  letI : IsEmpty (N.section14OriginalChildDescendants
      (N.section14RootAtom target.uniqueRoot target.connected target.hasAtom) target.rootPresentation slot) :=
    ⟨emptyAtom target slot targetAbsent⟩
  letI : IsEmpty (source.rootBranchPorts slot) := ⟨emptyPort source slot sourceAbsent⟩
  letI : IsEmpty (target.rootBranchPorts slot) := ⟨emptyPort target slot targetAbsent⟩
  refine
    { atomEquiv := Equiv.equivOfIsEmpty _ _
      portEquiv := Equiv.equivOfIsEmpty _ _
      edgeEquiv :=
        { toFun := fun _ => target.rootBranchBottomEdge slot
          invFun := fun _ => source.rootBranchBottomEdge slot
          left_inv := fun edge => (emptyEdge source slot sourceAbsent edge).symm
          right_inv := fun edge => (emptyEdge target slot targetAbsent edge).symm }
      lineEquiv :=
        { toFun := fun _ => target.rootBranchBottomLine slot
          invFun := fun _ => source.rootBranchBottomLine slot
          left_inv := fun line => (emptyLine source slot sourceAbsent line).symm
          right_inv := fun line => (emptyLine target slot targetAbsent line).symm }
      atomKind_map := fun atom => isEmptyElim atom
      edgeForm_map := ?_
      portAtom_map := fun port => isEmptyElim port
      portEdge_map := fun port => isEmptyElim port
      portSide_map := fun port => isEmptyElim port
      lineOfEdge_map := fun _ => rfl
      bottomEdge_map := rfl }
  intro edge
  rw [emptyEdge source slot sourceAbsent edge]
  exact (target.root_bottom_free_of_absent slot targetAbsent).trans
    (source.root_bottom_free_of_absent slot sourceAbsent).symm

end
end Boltzmann.Molecule.Section14OriginalRootBranchIso
