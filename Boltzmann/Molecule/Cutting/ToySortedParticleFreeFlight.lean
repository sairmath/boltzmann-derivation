module

public import Boltzmann.Molecule.Cutting.ToySortedFreeFlight
public import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Free flight of one physical rank across unrelated events

One particle's original velocity has a finite range of original ghost
velocities. On a preconnected set where that particle's velocity is
continuous, it is constant. Injectivity then fixes that particle's original
ghost label, so its actual position has the same velocity as its affine
slope. Other physical ranks may collide anywhere in the set.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

/-- Continuity of one physical rank's original velocity on a preconnected
set fixes its original ghost label, even across other particles' events. -/
theorem toyGhostLabelPermutation_rank_eq_of_particle_continuous
    {d N : ℕ} (direction : Velocity d) (hdirection : direction ≠ 0)
    (epsilon : ℝ) (X V : Fin N → ℝ) (hV : Function.Injective V)
    (rank : Fin N) {S : Set ℝ≥0} (hS : IsPreconnected S)
    (hcontinuous : ∀ time ∈ S,
      VelocityContinuousAt (toySortedRodTrajectory direction epsilon X V) rank time)
    {anchor time : ℝ≥0} (hanchor : anchor ∈ S) (htime : time ∈ S) :
    toyGhostLabelPermutation X V (time : ℝ) rank =
      toyGhostLabelPermutation X V (anchor : ℝ) rank := by
  let velocities := Set.range (fun label : Fin N => V label • direction)
  have hfinite : velocities.Finite := Set.finite_range _
  have hcont : ContinuousOn
      (trajectoryVelocity (toySortedRodTrajectory direction epsilon X V) rank) S :=
    fun time ht => (hcontinuous time ht).continuousWithinAt
  have hmaps : Set.MapsTo
      (trajectoryVelocity (toySortedRodTrajectory direction epsilon X V) rank) S velocities := by
    intro time _
    exact ⟨toyGhostLabelPermutation X V (time : ℝ) rank, rfl⟩
  have heq := hS.constant_of_mapsTo hfinite.isDiscrete hcont hmaps htime hanchor
  apply hV
  apply smul_left_injective ℝ hdirection
  exact heq

/-- This physical particle has the exact original free-flight law on any
preconnected set where its own velocity is continuous. No absence of other
particles' collisions is required. -/
theorem toySortedRodTrajectory_freeFlightOn_of_particle_continuous
    {d N : ℕ} (direction : Velocity d) (hdirection : direction ≠ 0)
    (epsilon : ℝ) (X V : Fin N → ℝ) (hV : Function.Injective V)
    (rank : Fin N) {S : Set ℝ≥0} (hS : IsPreconnected S)
    (hcontinuous : ∀ time ∈ S,
      VelocityContinuousAt (toySortedRodTrajectory direction epsilon X V) rank time) :
    ParticleFreeFlightOn (toySortedRodTrajectory direction epsilon X V) rank S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨anchor, hanchor⟩
  · exact ⟨0, 0, Set.eqOn_empty _ _, Set.eqOn_empty _ _⟩
  let label := toyGhostLabelPermutation X V (anchor : ℝ) rank
  have hlabel (time : ℝ≥0) (htime : time ∈ S) :
      toyGhostLabelPermutation X V (time : ℝ) rank = label :=
    toyGhostLabelPermutation_rank_eq_of_particle_continuous direction hdirection epsilon X V hV
      rank hS hcontinuous hanchor htime
  refine ⟨(X label + (rank.val : ℝ) * epsilon) • direction, V label • direction, ?_, ?_⟩
  · intro time htime
    change ((X (toyGhostLabelPermutation X V (time : ℝ) rank) +
      (time : ℝ) * V (toyGhostLabelPermutation X V (time : ℝ) rank)) +
      (rank.val : ℝ) * epsilon) • direction = _
    rw [hlabel time htime]
    simp only [smul_smul, ← add_smul]
    congr 1
    ring
  · intro time htime
    change V (toyGhostLabelPermutation X V (time : ℝ) rank) • direction = _
    rw [hlabel time htime]

end Boltzmann.Molecule
