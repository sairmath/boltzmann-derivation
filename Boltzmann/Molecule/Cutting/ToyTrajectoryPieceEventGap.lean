module

public import Boltzmann.Molecule.Cutting.ToyTrajectoryMaximalPieces
public import Boltzmann.Molecule.Cutting.ToySortedDiscontinuities
public import Mathlib.Topology.Order.T5
public import Mathlib.Topology.Order.DenselyOrdered

/-!
# Original maximal pieces at a time with a free-flight neighborhood

A maximal piece absorbs every order-connected free-flight set of the same
particle that shares an actual time. A free-flight neighborhood therefore
puts a neighborhood inside the original global maximal carrier and gives
both original side approaches. The bottom approach at zero uses exactly
the source's special membership clause; no negative-time approach is used.

For the concrete sorted trajectory, absence from the complete original
affine crossing set supplies this local free-flight neighborhood. No
expected maximal piece or interior point of every piece is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere Filter Topology
open scoped NNReal

/-- An original globally maximal piece absorbs an actual order-connected
free-flight set of the same particle whenever they share a time. The new
set need not be truncated at, or separately meet, the reduction horizon. -/
theorem toy_maximalTrajectoryLinearPiece_absorbs_freeFlight
    {d N : ℕ} {gamma : RawTrajectory d N} {horizon : ℝ≥0}
    (piece : MaximalTrajectoryLinearPiece gamma horizon)
    {times : Set ℝ≥0} (hconnected : times.OrdConnected)
    (hflight : ParticleFreeFlightOn gamma piece.1.particle times)
    {time : ℝ≥0} (hpiece : time ∈ piece.1.times) (htimes : time ∈ times) :
    times ⊆ piece.1.times := by
  let extended : TrajectoryLinearPiece gamma horizon :=
    { particle := piece.1.particle
      times := piece.1.times ∪ times
      nonempty := piece.1.nonempty.mono Set.subset_union_left
      ordConnected := ordConnected_union_of_mem piece.1.ordConnected hconnected hpiece htimes
      closureMeetsHorizon := piece.1.closureMeetsHorizon.mono
        (Set.inter_subset_inter_left _ (closure_mono Set.subset_union_left))
      freeFlight := particleFreeFlightOn_union piece.1.freeFlight hflight hpiece htimes }
  exact Set.subset_union_right.trans
    ((piece.1.isMaximal_iff.mp piece.2) extended ⟨rfl, Set.subset_union_left⟩)

/-- A neighborhood contained in an original piece gives both native side
approaches. At zero the bottom conclusion uses membership, while the top
conclusion still accumulates through strictly positive future times. -/
theorem TrajectoryLinearPiece.toy_approaches_of_times_mem_nhds
    {d N : ℕ} {gamma : RawTrajectory d N} {horizon : ℝ≥0}
    (piece : TrajectoryLinearPiece gamma horizon) (time : ℝ≥0)
    (hnhds : piece.times ∈ 𝓝 time) :
    piece.ApproachesTimeFromSide .bottom time ∧ piece.ApproachesTimeFromSide .top time := by
  have hclosure (sideTimes : Set ℝ≥0) (hside : time ∈ closure sideTimes) :
      time ∈ closure (piece.times ∩ sideTimes) := by
    rw [mem_closure_iff_nhdsWithin_neBot,
      nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds hnhds)]
    exact mem_closure_iff_nhdsWithin_neBot.mp hside
  constructor
  · by_cases hzero : time = 0
    · exact Or.inr ⟨hzero, mem_of_mem_nhds hnhds⟩
    · apply Or.inl
      apply hclosure
      rw [closure_Iio' (show (Set.Iio time).Nonempty from
        ⟨0, show (0 : ℝ≥0) < time from pos_iff_ne_zero.mpr hzero⟩)]
      exact Set.mem_Iic.mpr le_rfl
  · apply hclosure
    rw [closure_Ioi]
    exact Set.mem_Ici.mpr le_rfl

/-- A supplied actual free-flight neighborhood of a specified particle and
time gives its unique original maximal piece, with a neighborhood in its
global carrier and both original approaches. This includes time zero and
the horizon itself. It makes no assertion about other pieces' interiors. -/
theorem toy_exists_unique_maximalPiece_approaches_of_freeFlight_nhds
    {d N : ℕ} (gamma : RawTrajectory d N) (horizon : ℝ≥0)
    (particle : Fin N) (time : ℝ≥0) (htime : time ≤ horizon)
    (times : Set ℝ≥0) (hnhds : times ∈ 𝓝 time) (hconnected : times.OrdConnected)
    (hflight : ParticleFreeFlightOn gamma particle times) :
    ∃! piece : MaximalTrajectoryLinearPiece gamma horizon,
      piece.1.particle = particle ∧ time ∈ piece.1.times ∧ piece.1.times ∈ 𝓝 time ∧
        piece.1.ApproachesTimeFromSide .bottom time ∧
        piece.1.ApproachesTimeFromSide .top time := by
  obtain ⟨piece, hpiece, hunique⟩ :=
    toy_exists_unique_maximalTrajectoryLinearPiece_at gamma horizon particle time htime
  have hflightPiece : ParticleFreeFlightOn gamma piece.1.particle times := by
    rw [hpiece.1]
    exact hflight
  have hsubset := toy_maximalTrajectoryLinearPiece_absorbs_freeFlight piece hconnected
    hflightPiece hpiece.2 (mem_of_mem_nhds hnhds)
  have hpieceNhds : piece.1.times ∈ 𝓝 time := Filter.mem_of_superset hnhds hsubset
  obtain ⟨hbottom, htop⟩ := piece.1.toy_approaches_of_times_mem_nhds time hpieceNhds
  refine ⟨piece, ⟨hpiece.1, hpiece.2, hpieceNhds, hbottom, htop⟩, ?_⟩
  intro other hother
  exact hunique other ⟨hother.1, hother.2.1⟩

/-- Outside the complete original affine-pair crossing set, every original
sorted physical rank has one unique maximal piece containing that time,
with both native approaches and a neighborhood in its full global carrier.
The no-crossing premise supplies the actual free-flight neighborhood; none
of these piece properties is an input. -/
theorem toySortedRodTrajectory_maximalPiece_approaches_of_not_crossing
    {d N : ℕ} (direction : Velocity d) (epsilon : ℝ) (X V : Fin N → ℝ)
    (hV : Function.Injective V) (horizon : ℝ≥0) (rank : Fin N) (time : ℝ≥0)
    (htime : time ≤ horizon) (hnoCrossing : (time : ℝ) ∉ toyAffineCrossingTimes X V) :
    ∃! piece : MaximalTrajectoryLinearPiece
        (toySortedRodTrajectory direction epsilon X V) horizon,
      piece.1.particle = rank ∧ time ∈ piece.1.times ∧ piece.1.times ∈ 𝓝 time ∧
        piece.1.ApproachesTimeFromSide .bottom time ∧
        piece.1.ApproachesTimeFromSide .top time := by
  let agreement : Set ℝ≥0 := {t |
    toyGhostLabelPermutation X V (t : ℝ) = toyGhostLabelPermutation X V (time : ℝ)}
  have hagreement : agreement ∈ 𝓝 time :=
    NNReal.continuous_coe.continuousAt.eventually
      (toyGhostLabelPermutation_eventually_eq_of_not_crossing X V hV (time : ℝ) hnoCrossing)
  let times := Set.ordConnectedComponent agreement time
  have hnhds : times ∈ 𝓝 time := Set.ordConnectedComponent_mem_nhds.mpr hagreement
  have hsame (t : ℝ≥0) (ht : t ∈ times) :
      toyGhostLabelPermutation X V (t : ℝ) = toyGhostLabelPermutation X V (time : ℝ) := by
    change t ∈ agreement
    exact Set.ordConnectedComponent_subset ht
  let label := toyGhostLabelPermutation X V (time : ℝ) rank
  have hflight : ParticleFreeFlightOn (toySortedRodTrajectory direction epsilon X V) rank times := by
    refine ⟨(X label + (rank.val : ℝ) * epsilon) • direction, V label • direction, ?_, ?_⟩
    · intro t ht
      change ((X (toyGhostLabelPermutation X V (t : ℝ) rank) +
        (t : ℝ) * V (toyGhostLabelPermutation X V (t : ℝ) rank)) +
        (rank.val : ℝ) * epsilon) • direction = _
      rw [hsame t ht]
      change (X label + (t : ℝ) * V label + (rank.val : ℝ) * epsilon) • direction = _
      simp only [smul_smul, ← add_smul]
      congr 1
      ring
    · intro t ht
      change V (toyGhostLabelPermutation X V (t : ℝ) rank) • direction = _
      rw [hsame t ht]
  exact toy_exists_unique_maximalPiece_approaches_of_freeFlight_nhds
    (toySortedRodTrajectory direction epsilon X V) horizon rank time htime times hnhds
    inferInstance hflight

end Boltzmann.Molecule
