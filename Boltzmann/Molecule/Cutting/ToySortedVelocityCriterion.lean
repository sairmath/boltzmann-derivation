module

public import Boltzmann.Molecule.Cutting.ToySortedRightLimit

/-!
# Exact velocity discontinuities from the two actual sorting permutations

The event value uses incoming ordering, while the right limit uses the
reverse-time ordering. Since each original velocity is distinct and the
spatial direction is nonzero, continuity is equivalent to retaining the
same original ghost label. This is a pointwise criterion on every actual
physical rank and is valid at time zero as well as positive times.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Filter Topology Boltzmann.HardSphere
open scoped NNReal

/-- An original physical rank has continuous velocity exactly when its
incoming and outgoing permutations select the same original ghost label. -/
theorem toySortedRodTrajectory_velocity_continuous_iff {d N : ℕ}
    (direction : Velocity d) (hdirection : direction ≠ 0)
    (epsilon : ℝ) (X V : Fin N → ℝ) (hV : Function.Injective V)
    (rank : Fin N) (time : ℝ≥0) :
    VelocityContinuousAt (toySortedRodTrajectory direction epsilon X V) rank time ↔
      toyGhostLabelPermutation X (fun label => -V label) (-(time : ℝ)) rank =
        toyGhostLabelPermutation X V (time : ℝ) rank := by
  have hout := toySortedRodTrajectory_hasOutgoingVelocityAt direction epsilon X V hV rank time
  constructor
  · intro hcontinuous
    have heq := tendsto_nhds_unique
      (hcontinuous.tendsto.mono_left nhdsWithin_le_nhds) hout
    apply hV
    apply smul_left_injective ℝ hdirection
    exact heq.symm
  · intro hsame
    apply continuousAt_iff_continuous_left'_right'.mpr
    refine ⟨(toySortedRodTrajectory_velocity_leftContinuous direction epsilon X V hV rank time).mono
      Set.Iio_subset_Iic_self, ?_⟩
    change Tendsto _ _ (𝓝 (V (toyGhostLabelPermutation X V (time : ℝ) rank) • direction))
    simpa only [HasOutgoingVelocityAt, hsame] using hout

/-- The original velocity-discontinuity predicate is exactly a change of
original ghost label at that same fixed physical rank. -/
theorem toySortedRodTrajectory_velocity_discontinuous_iff {d N : ℕ}
    (direction : Velocity d) (hdirection : direction ≠ 0)
    (epsilon : ℝ) (X V : Fin N → ℝ) (hV : Function.Injective V)
    (rank : Fin N) (time : ℝ≥0) :
    VelocityDiscontinuousAt (toySortedRodTrajectory direction epsilon X V) rank time ↔
      toyGhostLabelPermutation X (fun label => -V label) (-(time : ℝ)) rank ≠
        toyGhostLabelPermutation X V (time : ℝ) rank :=
  not_congr (toySortedRodTrajectory_velocity_continuous_iff direction hdirection epsilon X V hV
    rank time)

end Boltzmann.Molecule
