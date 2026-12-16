module

public import Boltzmann.Molecule.Section14DescendantTreeClass
public import Boltzmann.Molecule.Section14DescendantTreeGeometry

/-! # Definition 14.1: the actual paper root convention produces the tree family -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical
noncomputable section

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)

local notation "B" => M.section14RootBoundary uniqueRoot connected hasAtom
local notation "R" => M.section14RootAtom uniqueRoot connected hasAtom
local notation "bu" => M.section14RootBoundary_uniqueRoot uniqueRoot connected hasAtom
local notation "bc" => M.section14RootBoundary_connected uniqueRoot connected hasAtom

/-- The actual one-fixed-root boundary construction belongs to the paper's
original descendant-tree family. Its intrinsic root, zero recollision
count and fixed-end condition are proved from the source geometry. -/
theorem section14RootBoundary_descendantTree {n : ℕ}
    (lower : M.data.layers.bounds.ellLo = 1) (upper : M.data.layers.bounds.ellHi = 1)
    (noLinks : M.data.incidence.linkCount = 0)
    (allDescendants : M.data.incidence.descendantsOf (R) = Finset.univ)
    (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
    (atomCount : M.data.incidence.atomCount = n) : Section14DescendantTree n (B) := by
  have originalTop := ((B).section14RootAtom_spec (bu) (bc) hasAtom).1
  change (B).data.incidence.EdgeAtAtomOnSide ((B).section14RootAtom (bu) (bc) hasAtom) .top
    ((B).wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine uniqueRoot)).val at originalTop
  rw [M.section14RootBoundary_root_top uniqueRoot connected hasAtom] at originalTop
  have originalIncidence : M.data.incidence.EdgeAtAtomOnSide ((B).section14RootAtom (bu) (bc) hasAtom) .top
      (M.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine uniqueRoot)).val := originalTop
  have rootEqual : (B).section14RootAtom (bu) (bc) hasAtom = (R) :=
    M.wellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide originalIncidence
      (M.section14RootAtom_spec uniqueRoot connected hasAtom).1
  have descendants := M.section14RootBoundary_allDescendants uniqueRoot connected hasAtom (R) allDescendants
  have forest := M.section14RootBoundary_forest uniqueRoot connected hasAtom
    (M.data.incidence.section14_descendantTree_forest M.wellFormed.linePathWellFormed (R) allDescendants rhoZero)
  have rootedConnected (atom : (B).data.incidence.Atom) : (B).data.incidence.OvConnected (R) atom := by
    have member : atom ∈ (B).data.incidence.descendantsOf (R) := by rw [descendants]; exact Finset.mem_univ _
    have path := ((B).data.incidence.mem_descendantsOf (R) atom).mp member
    exact Relation.ReflTransGen.mono (fun parent child step =>
      (B).data.incidence.ovAdjacent_of_ovParent ((B).data.incidence.ovParent_of_parent step)) (R) atom path
  have atomConnected : (B).data.incidence.IsOvConnected Finset.univ := by
    intro first _ second _
    exact (B).data.incidence.ovConnected_trans ((B).data.incidence.ovConnected_symm (rootedConnected first)) (rootedConnected second)
  have notCyclic := ((B).data.incidence.mgcNoBondCycle_iff_not_isCyclic (B).wellFormed.linePathWellFormed
    (B).wellFormed.bondOrientation hasAtom atomConnected).mp forest
  refine
    { lowerLayer := lower
      upperLayer := upper
      noInitialLinks := noLinks
      uniqueRoot := (bu)
      connected := (bc)
      hasAtom := hasAtom
      rhoZero := le_antisymm (le_of_not_gt notCyclic) ((B).data.incidence.recollisionNumber_nonneg (B).wellFormed.bondOrientation Finset.univ)
      atomCount := atomCount
      allDescendants := ?_
      fixedRootEnd := ?_ }
  · rw [rootEqual]
    exact descendants
  · intro edge
    change (B).data.incidence.edgeForm edge = .nonemptyEnd .fixed ↔
      edge = ((B).wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine uniqueRoot)).val
    rw [M.section14RootBoundary_root_top uniqueRoot connected hasAtom]
    exact M.section14RootBoundary_fixed_iff uniqueRoot connected hasAtom edge

end
end Boltzmann.Molecule.LabeledMolecule
