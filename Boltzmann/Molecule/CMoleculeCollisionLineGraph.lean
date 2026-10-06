module

public import Boltzmann.Molecule.CollisionEventClusterRank
public import Boltzmann.Combinatorics.FiniteMultigraphIso
public import Boltzmann.Molecule.AllODeletionNormalForm

/-!
# The collision-only and all-atom line graphs of a C-molecule

Definition 3.12 requires every atom of a C-molecule to be a collision
atom. The subtype of C-atoms is therefore equivalent to the ORIGINAL
atom carrier by its literal value projection. With physical lines fixed,
this gives an actual graph isomorphism, not merely equal atom counts.

The derived global rank comparison uses the proved component equivalence
including atomless lines. It is not an aggregate-to-component inference;
a componentwise recollision formula still needs the actual restriction
bridges. No dynamics, event history, BFK or oracle premise is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Boltzmann.Combinatorics

noncomputable section

variable {M : RawIncidence}

/-- The equivalence forgets only the already proved C-tag, not atom identity. -/
theorem IsCMolecule.cAtomEquivAtom_apply
    (onlyCollision : M.IsCMolecule) (atom : M.CAtom) :
    onlyCollision.cAtomEquivAtom atom = atom.1 := rfl

/-- The collision-only graph is the SAME all-atom graph of a C-molecule,
with every particle line fixed and the original atom-value edge reader. -/
def IsCMolecule.cCollisionLineGraphIsoLineCollisionGraph
    (onlyCollision : M.IsCMolecule) (bottom : M.AtomsHaveTwoBottomPorts) :
    FiniteUndirectedMultigraphIso
      (M.cCollisionLineGraph bottom) (M.lineCollisionGraph bottom) where
  vertexEquiv := Equiv.refl M.Line
  edgeEquiv := onlyCollision.cAtomEquivAtom
  endpoints_map atom := by
    change M.lineEndpoints bottom atom.1 =
      Sym2.map (Equiv.refl M.Line) (M.lineEndpoints bottom atom.1)
    exact (congrFun Sym2.map_id (M.lineEndpoints bottom atom.1)).symm

/-- The graph equivalence fixes each original line literally. -/
theorem IsCMolecule.cCollisionLineGraphIsoLineCollisionGraph_vertex
    (onlyCollision : M.IsCMolecule) (bottom : M.AtomsHaveTwoBottomPorts)
    (line : M.Line) :
    (onlyCollision.cCollisionLineGraphIsoLineCollisionGraph bottom).vertexEquiv line =
      line := rfl

/-- The graph equivalence keeps each original collision atom literally. -/
theorem IsCMolecule.cCollisionLineGraphIsoLineCollisionGraph_edge
    (onlyCollision : M.IsCMolecule) (bottom : M.AtomsHaveTwoBottomPorts)
    (atom : M.CAtom) :
    (onlyCollision.cCollisionLineGraphIsoLineCollisionGraph bottom).edgeEquiv atom =
      atom.1 := rfl

/-- The global collision-only graph rank of a genuine C-molecule equals
its global bond rank via actual graph/component equivalences. This does
not identify individual component recollision numbers by itself. -/
theorem IsCMolecule.circuitRank_atomBond_eq_cCollisionLine
    (onlyCollision : M.IsCMolecule) (path : M.LinePathWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts) :
    (M.atomBondMultigraph path.bondOrientation).circuitRank =
      (M.cCollisionLineGraph bottom).circuitRank :=
  (M.circuitRank_atomBond_eq_lineCollision_of_linePath path top bottom).trans
    (onlyCollision.cCollisionLineGraphIsoLineCollisionGraph bottom).circuitRank_eq.symm

end

end Boltzmann.Molecule.RawIncidence
