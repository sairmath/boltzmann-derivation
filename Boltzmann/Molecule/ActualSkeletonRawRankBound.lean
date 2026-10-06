module

public import Boltzmann.Molecule.CollisionEventClusterRank
public import Boltzmann.Molecule.ActualLayerClusterRankBudget
public import Boltzmann.Molecule.ActualLineSkeletonBondCount
public import Boltzmann.Molecule.ActualCollisionRankMonotonicity

/-!
# Actual skeleton rank bounded by the original whole bond rank

Locked source: arXiv:2408.07818v3, printed page 93, Proposition 9.8 Part 3.
The exact component count and exact per-line bond count cancel the
collision-free-line correction, identifying the actual C-skeleton rank
with the C-only collision-line rank. Inclusion of literal C-atoms among
all original atoms then bounds it by the all-atom collision-line rank.
The existing whole line/bond rank identity gives the original bond rank.


All graphs retain their original vertex and edge identities, including
parallel bonds and collision-free or empty lines. No forest, O-deletion,
supplied rank budget, or component-count hypothesis is used. This is the
WHOLE-incidence comparison; identification with the sum of exact layer
cluster ranks and with a raw induced-layer rank remains separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSkeletonRawRankBound

/-- The actual skeleton and C-only collision-line graphs have equal
integral circuit rank, including every collision-free-line correction. -/
theorem circuitRank_skeleton_eq_cCollision
    (M : RawIncidence) (path : M.LinePathWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts) :
    (M.cSkeletonBondMultigraph path).circuitRank =
      (M.cCollisionLineGraph bottom).circuitRank := by
  have difference :=
    ActualLayerClusterRankBudget.circuitRank_difference_eq_bond_line_excess
      M path top bottom
  have count : (Fintype.card (M.CSkeletonBond path) : ℤ) + Fintype.card M.Line =
      2 * Fintype.card M.CAtom + M.collisionFreeLines.card := by
    exact_mod_cast
      ActualLineSkeletonBondCount.card_skeletonBond_add_lines_eq_twice_collisions_add_free
        M path top bottom
  omega

/-- The C-skeleton rank is bounded by the raw WHOLE atom/bond rank.
O-atoms remain in the target graph; they are not silently deleted. -/
theorem circuitRank_skeleton_le_atomBond
    (M : RawIncidence) (path : M.LinePathWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts) :
    (M.cSkeletonBondMultigraph path).circuitRank ≤
      (M.atomBondMultigraph path.bondOrientation).circuitRank := by
  calc
    (M.cSkeletonBondMultigraph path).circuitRank =
        (M.cCollisionLineGraph bottom).circuitRank :=
      circuitRank_skeleton_eq_cCollision M path top bottom
    _ ≤ (M.lineCollisionGraph bottom).circuitRank :=
      ActualCollisionRankMonotonicity.circuitRank_cCollision_le_lineCollision M bottom
    _ = (M.atomBondMultigraph path.bondOrientation).circuitRank :=
      (M.circuitRank_atomBond_eq_lineCollision_of_linePath path top bottom).symm

end Boltzmann.Molecule.ActualSkeletonRawRankBound
