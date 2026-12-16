module

public import Boltzmann.Molecule.Section14GraftConnectivity
public import Boltzmann.Molecule.Section14GraftRecollision

/-! # Proposition 14.4: an actual original tree for every ordered child-class pair -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14Graft
open Classical
noncomputable section

variable (branches : Fin 2 → Section14TreeBranchClass) (kind : AtomKind)

/-- The constructed graft belongs to the actual original Definition 14.1
family at one plus the two original child orders. Every required certificate
is produced; no realization or family-membership premise is supplied. -/
theorem member : Section14DescendantTree
    (1 + section14TreeBranchOrder (branches 0) + section14TreeBranchOrder (branches 1)) (molecule branches kind) where
  lowerLayer := rfl
  upperLayer := rfl
  noInitialLinks := rfl
  uniqueRoot := uniqueRoot branches kind
  connected := connectedRoot branches kind
  hasAtom := ⟨newRootAtom branches kind⟩
  rhoZero := recollisionZero branches kind
  atomCount := atomCount branches kind
  allDescendants := by rw [intrinsicRootAtom]; exact allDescendants branches kind
  fixedRootEnd edge := by rw [intrinsicRootLine]; exact fixedRootEnd branches kind edge

/-- An actual original Definition 3.3 quotient class produced by the graft.
Recovery of its prescribed root/child descriptor is a separate next step. -/
def treeClass : Section14DescendantTreeClass
    (1 + section14TreeBranchOrder (branches 0) + section14TreeBranchOrder (branches 1)) :=
  Quotient.mk _ ⟨molecule branches kind, member branches kind⟩

/-- The constructed representative's intrinsic root keeps the requested
original C/O kind. -/
theorem root_kind : (molecule branches kind).data.incidence.atomKind
    ((molecule branches kind).section14RootAtom (uniqueRoot branches kind)
      (connectedRoot branches kind) ⟨newRootAtom branches kind⟩) = kind := by
  rw [intrinsicRootAtom]
  exact atomKind_read branches kind (.inl ())

end
end Boltzmann.Molecule.Section14Graft
