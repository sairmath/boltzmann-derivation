module

public import Boltzmann.Molecule.Cutting.ToyTrajectoryPieceEventGap
public import Boltzmann.Molecule.Cutting.ToyPolygonPerturbationWindow

/-!
# Actual window points in original global maximal pieces

The original carrier is never truncated at the horizon. A neighborhood
piece at the horizon rules out a maximal piece that merely accumulates at
that endpoint from outside the window. Closure points strictly before the
horizon already give an actual carrier point in the window. The argument
also includes a zero horizon and makes no general interior assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere Filter Topology
open scoped NNReal

/-- A genuine maximal-piece neighborhood at the horizon for each particle
makes every original global maximal carrier meet the actual closed window.
The endpoint assumption is a local free-flight fact, not a prescribed
classification of all pieces; the horizon may equal zero. -/
theorem toy_maximalTrajectoryLinearPiece_meets_window_of_endpoint_nhds
    {d N : ℕ} {gamma : RawTrajectory d N} {horizon : ℝ≥0}
    (hendpoint : ∀ particle : Fin N,
      ∃ endpoint : MaximalTrajectoryLinearPiece gamma horizon,
        endpoint.1.particle = particle ∧ horizon ∈ endpoint.1.times ∧
          endpoint.1.times ∈ 𝓝 horizon)
    (piece : MaximalTrajectoryLinearPiece gamma horizon) :
    (piece.1.times ∩ Set.Icc 0 horizon).Nonempty := by
  obtain ⟨time, hclosure, htime⟩ := piece.1.closureMeetsHorizon
  rcases lt_or_eq_of_le htime.2 with hlt | heqTime
  · obtain ⟨actual, hactualLt, hactual⟩ :=
      mem_closure_iff_nhds.mp hclosure (Set.Iio horizon) (Iio_mem_nhds hlt)
    exact ⟨actual, hactual, by positivity, hactualLt.le⟩
  · have hclosureHorizon : horizon ∈ closure piece.1.times := heqTime ▸ hclosure
    obtain ⟨endpoint, hparticle, hmem, hnhds⟩ := hendpoint piece.1.particle
    obtain ⟨actual, hendpointMem, hpieceMem⟩ :=
      mem_closure_iff_nhds.mp hclosureHorizon endpoint.1.times hnhds
    have heq : endpoint = piece := maximalTrajectoryLinearPiece_eq_of_mem
      endpoint piece hparticle hendpointMem hpieceMem
    exact ⟨horizon, heq ▸ hmem, by positivity, le_rfl⟩

/-- For the actual sorted trajectory, absence of the horizon from the
complete original affine crossing set supplies the endpoint neighborhood.
Every original global maximal piece consequently contains a real window
time, with no certificate about expected pieces and no positivity needed
for the horizon, diameter, or embedding direction. -/
theorem toySortedRodTrajectory_maximalPiece_meets_window
    {d N : ℕ} (direction : Velocity d) (epsilon : ℝ) (X V : Fin N → ℝ)
    (hV : Function.Injective V) (horizon : ℝ≥0)
    (hnoCrossing : (horizon : ℝ) ∉ toyAffineCrossingTimes X V)
    (piece : MaximalTrajectoryLinearPiece
      (toySortedRodTrajectory direction epsilon X V) horizon) :
    (piece.1.times ∩ Set.Icc 0 horizon).Nonempty := by
  apply toy_maximalTrajectoryLinearPiece_meets_window_of_endpoint_nhds _ piece
  intro particle
  obtain ⟨endpoint, hendpoint, -⟩ :=
    toySortedRodTrajectory_maximalPiece_approaches_of_not_crossing
      direction epsilon X V hV horizon particle horizon le_rfl hnoCrossing
  exact ⟨endpoint, hendpoint.1, hendpoint.2.1, hendpoint.2.2.1⟩

/-- For the original perturbed polygon, one positive perturbation bound
chosen before dimension, direction and diameter makes every original
maximal piece meet the two-layer window. The final boundary is proved to
avoid every original affine pair crossing. This proves coverage only,
not a segment classification or an associated topological reduction. -/
theorem toy_polygon_maximalPiece_meets_window (m : ℕ) (hm : 2 ≤ m)
    (tau : ℝ) (htau : 0 < tau) :
    let alpha := Real.pi / (2 * m + 2)
    let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / tau) * Real.sin (angle label)
    let horizon : ℝ≥0 := ⟨2 * tau, by positivity⟩
    ∃ eta : ℝ, 0 < eta ∧ ∀ u ∈ Set.Icc 0 eta,
      ∀ (d : ℕ) (direction : Velocity d) (epsilon : ℝ)
        (piece : MaximalTrajectoryLinearPiece
          (toySortedRodTrajectory direction epsilon (fun label => X label + u * V label ^ 2) V)
          horizon),
        (piece.1.times ∩ Set.Icc 0 horizon).Nonempty := by
  let alpha : ℝ := Real.pi / (2 * m + 2)
  let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
  let c := Real.tan (2 * alpha)
  let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
  let V := fun label => (c / tau) * Real.sin (angle label)
  let horizon : ℝ≥0 := ⟨2 * tau, by positivity⟩
  change ∃ eta : ℝ, 0 < eta ∧ ∀ u ∈ Set.Icc 0 eta,
    ∀ (d : ℕ) (direction : Velocity d) (epsilon : ℝ)
      (piece : MaximalTrajectoryLinearPiece
        (toySortedRodTrajectory direction epsilon (fun label => X label + u * V label ^ 2) V)
        horizon),
      (piece.1.times ∩ Set.Icc 0 horizon).Nonempty
  have hV : Function.Injective V := by
    have h := toy_polygon_velocity_injective (2 * m + 2) ⟨m + 1, by omega⟩
      (by omega) tau htau
    push_cast at h
    exact h
  obtain ⟨eta, heta, horder⟩ :=
    toyAffineCrossingTime_quadratic_order_stability X V (2 * tau) (2 * tau)
  refine ⟨eta, heta, ?_⟩
  intro u hu d direction epsilon piece
  apply toySortedRodTrajectory_maximalPiece_meets_window direction epsilon _ V hV horizon _ piece
  intro hcross
  obtain ⟨first, second, hlt, hposition⟩ :=
    (mem_toyAffineCrossingTimes_iff (fun label => X label + u * V label ^ 2) V hV
      (horizon : ℝ)).mp hcross
  have hne : first ≠ second := ne_of_lt hlt
  have htime : (horizon : ℝ) =
      toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V first second :=
    (toyAffineCrossingTime_eq_iff _ V first second (fun heq => hne (hV heq)) _).mpr hposition
  have hold : toyAffineCrossingTime X V first second ≠ 2 * tau :=
    (toy_polygon_crossingTime_ne_boundaries m hm tau htau first second hne).2.2
  rcases lt_or_gt_of_ne hold with hbefore | hafter
  · have hnew := (horder u hu).2.2.1 first second hbefore
    dsimp only at hnew
    rw [← htime] at hnew
    exact lt_irrefl (2 * tau) hnew
  · have hnew := (horder u hu).2.1 first second hafter
    dsimp only at hnew
    rw [← htime] at hnew
    exact lt_irrefl (2 * tau) hnew

end Boltzmann.Molecule
