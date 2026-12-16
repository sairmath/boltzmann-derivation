module

public import Boltzmann.Molecule.Cutting.ToySortedLeftContinuity
public import Boltzmann.Molecule.Cutting.ToyAffineCrossing

/-!
# Actual outgoing limits of the sorted raw trajectory

Reversing time and the original velocities changes the event-time secondary
key from negative velocity to positive velocity, without changing positions.
Away from the complete finite crossing set both keys give the same actual
label permutation. Its punctured right limit follows from the proved left
stability under that reversal and the finiteness of the crossing set.

The resulting velocity and joint phase limits use the original trajectory
predicates. Event-time values remain incoming; only the right limits use the
outgoing order. Simultaneous crossings are allowed, and neither a binary
collision law nor trajectory admissibility is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Filter Topology Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- At a time with no original pair crossing, reversing time and velocities
leaves the actual sorted label permutation unchanged. -/
theorem toyGhostLabelPermutation_reverse_eq_of_not_mem {N : ℕ}
    (X V : Fin N → ℝ) (hV : Function.Injective V) (time : ℝ)
    (ht : time ∉ toyAffineCrossingTimes X V) :
    toyGhostLabelPermutation X (fun label => -V label) (-time) =
      toyGhostLabelPermutation X V time := by
  have hcoords := toyAffine_coordinates_injective_of_not_mem X V hV time ht
  have hposition : StrictMono (fun rank =>
      X (toyGhostLabelPermutation X V time rank) +
        time * V (toyGhostLabelPermutation X V time rank)) :=
    (toyGhostLabelPermutation_positions_monotone X V time).strictMono_of_injective
      (hcoords.comp (toyGhostLabelPermutation X V time).injective)
  have hkey : StrictMono
      (toyGhostKey X (fun label => -V label) (-time) ∘ toyGhostLabelPermutation X V time) := by
    intro first second horder
    apply Prod.Lex.toLex_lt_toLex.mpr
    left
    simpa only [neg_mul_neg] using hposition horder
  symm
  apply Tuple.eq_sort_iff.mpr
  exact ⟨hkey.monotone, fun _ _ horder heq => ((hkey horder).ne heq).elim⟩

/-- In a punctured right neighborhood, the actual sorting permutation is
its reverse-time incoming permutation at the event. -/
theorem toyGhostLabelPermutation_eventually_eq_right {N : ℕ}
    (X V : Fin N → ℝ) (hV : Function.Injective V) (time : ℝ) :
    ∀ᶠ t in 𝓝[Set.Ioi time] time,
      toyGhostLabelPermutation X V t =
        toyGhostLabelPermutation X (fun label => -V label) (-time) := by
  classical
  have hnegV : Function.Injective (fun label => -V label) := neg_injective.comp hV
  have hcont : ContinuousWithinAt (fun t : ℝ => -t) (Set.Ioi time) time :=
    continuous_neg.continuousWithinAt
  have hneg : Tendsto (fun t : ℝ => -t)
      (𝓝[Set.Ioi time] time) (𝓝[Set.Iic (-time)] (-time)) :=
    hcont.tendsto_nhdsWithin fun t ht =>
      (show -t ≤ -time from neg_le_neg (le_of_lt ht))
  have hreverse := hneg.eventually
    (toyGhostLabelPermutation_eventually_eq_left X (fun label => -V label) hnegV (-time))
  have hdeleted : ∀ᶠ t in 𝓝 time, t ∉ (toyAffineCrossingTimes X V).erase time :=
    ((toyAffineCrossingTimes X V).erase time).finite_toSet.isClosed.isOpen_compl.mem_nhds
      (by simp)
  filter_upwards [hreverse, hdeleted.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t hstable houtside hright
  have ht : t ∉ toyAffineCrossingTimes X V := by
    intro hcross
    exact houtside (Finset.mem_erase.mpr ⟨ne_of_gt hright, hcross⟩)
  exact (toyGhostLabelPermutation_reverse_eq_of_not_mem X V hV t ht).symm.trans hstable

/-- The original outgoing-velocity predicate holds at every nonnegative
time, including zero, with the actual reverse-time sorted original label. -/
theorem toySortedRodTrajectory_hasOutgoingVelocityAt {d N : ℕ}
    (direction : Velocity d) (epsilon : ℝ) (X V : Fin N → ℝ)
    (hV : Function.Injective V) (rank : Fin N) (time : ℝ≥0) :
    HasOutgoingVelocityAt (toySortedRodTrajectory direction epsilon X V) rank time
      (V (toyGhostLabelPermutation X (fun label => -V label) (-(time : ℝ)) rank) • direction) := by
  have hcoe : Tendsto (fun t : ℝ≥0 => (t : ℝ))
      (𝓝[Set.Ioi time] time) (𝓝[Set.Ioi (time : ℝ)] (time : ℝ)) :=
    NNReal.continuous_coe.continuousWithinAt.tendsto_nhdsWithin fun _ ht => ht
  have hperm := hcoe.eventually (toyGhostLabelPermutation_eventually_eq_right X V hV (time : ℝ))
  have hvelocity : trajectoryVelocity (toySortedRodTrajectory direction epsilon X V) rank
      =ᶠ[𝓝[Set.Ioi time] time]
      fun _ => V (toyGhostLabelPermutation X (fun label => -V label) (-(time : ℝ)) rank) •
        direction := by
    filter_upwards [hperm] with t ht
    change V (toyGhostLabelPermutation X V (t : ℝ) rank) • direction = _
    rw [ht]
  exact (tendsto_congr' hvelocity).mpr tendsto_const_nhds

/-- Any two original physical ranks have a joint outgoing phase limit.
Their positions are the unchanged actual event positions and their velocity
limits use the same outgoing permutation. Distinct ranks or simple events
are not needed for this limit statement. -/
theorem toySortedRodTrajectory_hasOutgoingPhasePairAt {d N : ℕ}
    (direction : Velocity d) (epsilon : ℝ) (X V : Fin N → ℝ)
    (hV : Function.Injective V) (first second : Fin N) (time : ℝ≥0) :
    let trajectory := toySortedRodTrajectory direction epsilon X V
    let outgoing := toyGhostLabelPermutation X (fun label => -V label) (-(time : ℝ))
    HasOutgoingPhasePairAt trajectory first second time
      ((trajectoryPosition trajectory first time, V (outgoing first) • direction),
        (trajectoryPosition trajectory second time, V (outgoing second) • direction)) := by
  dsimp only
  have hposition (rank : Fin N) :
      Tendsto (trajectoryPosition (toySortedRodTrajectory direction epsilon X V) rank)
        (𝓝[Set.Ioi time] time)
        (𝓝 (trajectoryPosition (toySortedRodTrajectory direction epsilon X V) rank time)) :=
    (toySortedRodTrajectory_position_continuous direction epsilon X V rank).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hphase (rank : Fin N) :
      Tendsto (fun t => toySortedRodTrajectory direction epsilon X V t rank)
        (𝓝[Set.Ioi time] time)
        (𝓝 (trajectoryPosition (toySortedRodTrajectory direction epsilon X V) rank time,
          V (toyGhostLabelPermutation X (fun label => -V label) (-(time : ℝ)) rank) • direction)) :=
    (hposition rank).prodMk_nhds
      (toySortedRodTrajectory_hasOutgoingVelocityAt direction epsilon X V hV rank time)
  exact (hphase first).prodMk_nhds (hphase second)

end
end Boltzmann.Molecule
