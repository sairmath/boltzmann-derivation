module

public import Boltzmann.Molecule.Cutting.ToySortedGhost
public import Boltzmann.Molecule.Cutting.ToySortedContinuity
public import Boltzmann.Molecule.Cutting.ToyRodNonoverlap
public import Boltzmann.HardSphere.Trajectory

/-!
# The sorted affine path in the original trajectory type

The physical particle label is its fixed rank. The ghost label read at that
rank is the explicit sorting permutation, including its incoming convention
at equal positions. The rank offset is the original diameter times that
same physical rank. Position continuity and original non-overlap are proved
for this concrete raw trajectory. Admissibility and a molecule reduction
are not part of these results.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- A concrete path on the original physical ranks, with incoming ghost
velocities and the original rank-dependent hard-rod offsets. -/
def toySortedRodTrajectory {d N : ℕ} (direction : Velocity d)
    (epsilon : ℝ) (X V : Fin N → ℝ) : RawTrajectory d N :=
  fun t rank =>
    let label := toyGhostLabelPermutation X V (t : ℝ) rank
    (((X label + (t : ℝ) * V label) + (rank.val : ℝ) * epsilon) • direction,
      V label • direction)

/-- The constructed original configuration is non-overlapping at every
time, including simultaneous scalar crossings. -/
theorem toySortedRodTrajectory_nonoverlap {d N : ℕ} (direction : Velocity d)
    (hunit : ‖direction‖ = 1) (epsilon : ℝ) (hepsilon : 0 ≤ epsilon)
    (X V : Fin N → ℝ) (t : ℝ≥0) :
    Nonoverlap epsilon (toySortedRodTrajectory direction epsilon X V t) :=
  toy_rank_offset_nonoverlap direction hunit epsilon hepsilon _
    (toyGhostLabelPermutation_positions_monotone X V (t : ℝ)) _

/-- Every physical rank has a continuous position through all changes of
its actual ghost label. This conclusion does not require simple crossings. -/
theorem toySortedRodTrajectory_position_continuous {d N : ℕ}
    (direction : Velocity d) (epsilon : ℝ) (X V : Fin N → ℝ) (rank : Fin N) :
    Continuous (trajectoryPosition (toySortedRodTrajectory direction epsilon X V) rank) := by
  have hc := toy_sorted_coordinates_continuous
    (fun (t : ℝ≥0) i => X i + (t : ℝ) * V i)
    (fun t => toyGhostLabelPermutation X V (t : ℝ))
    (fun _ => by fun_prop)
    (fun t => toyGhostLabelPermutation_positions_monotone X V (t : ℝ)) rank
  exact (hc.add continuous_const).smul continuous_const

/-- Contact in the constructed path is exactly adjacency of the original
physical ranks and equality of the two actual scalar ghost coordinates. -/
theorem toySortedRodTrajectory_contact_iff {d N : ℕ}
    (direction : Velocity d) (hunit : ‖direction‖ = 1)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (X V : Fin N → ℝ) (t : ℝ≥0)
    (first second : Fin N) (horder : first < second) :
    dist (trajectoryPosition (toySortedRodTrajectory direction epsilon X V) first t)
      (trajectoryPosition (toySortedRodTrajectory direction epsilon X V) second t) = epsilon ↔
      second.val = first.val + 1 ∧
        X (toyGhostLabelPermutation X V (t : ℝ) first) +
            (t : ℝ) * V (toyGhostLabelPermutation X V (t : ℝ) first) =
          X (toyGhostLabelPermutation X V (t : ℝ) second) +
            (t : ℝ) * V (toyGhostLabelPermutation X V (t : ℝ) second) :=
  toy_rank_offset_contact_iff direction hunit epsilon hepsilon _
    (toyGhostLabelPermutation_positions_monotone X V (t : ℝ)) first second horder

end
end Boltzmann.Molecule
