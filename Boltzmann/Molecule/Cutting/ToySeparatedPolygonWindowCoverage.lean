module

public import Boltzmann.Molecule.Cutting.ToySeparatedPolygonTrajectory
public import Boltzmann.Molecule.Cutting.ToyTrajectoryPieceWindowCoverage
public import Boltzmann.Molecule.Cutting.ToyTrajectoryAppendPieces
public import Boltzmann.Molecule.Cutting.ToyTrajectoryTranslatePieces

/-!
# Actual endpoint regularity and window coverage of the separated trajectory

The core avoids both original window endpoints on one diameter-independent
perturbation interval. The actual two-label tail crosses only at its fixed
interior time. Native append and translation preserve particle readers and
full global maximal-piece carriers. Consequently every original full-piece
carrier meets the actual closed window, and every original particle has
continuous velocity at both endpoints. No piece classification is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

private theorem two_velocities_injective : Function.Injective (![1, -1] : Fin 2 → ℝ) := by
  intro first second heq
  fin_cases first <;> fin_cases second <;> first | rfl | norm_num at heq

private theorem not_mem_two_crossings (star time : ℝ) (hne : time ≠ star) :
    time ∉ toyAffineCrossingTimes (![-star, star] : Fin 2 → ℝ) ![1, -1] := by
  intro hcross
  obtain ⟨first, second, hlt, hposition⟩ :=
    (mem_toyAffineCrossingTimes_iff _ _ two_velocities_injective time).mp hcross
  fin_cases first <;> fin_cases second <;> norm_num at hlt
  change -star + time * 1 = star + time * (-1) at hposition
  apply hne
  linarith

/-- The actual appended polygon-plus-translated-tail trajectory has
continuous original velocity at zero and the final horizon, and every
original global maximal piece contains a genuine closed-window time.
One common positive perturbation bound is chosen before the diameter;
these two reader/carrier conclusions hold even for zero perturbation and
arbitrary real diameter. No admissibility or physical-support conclusion
is inferred from this stronger domain for these particular properties. -/
theorem toySeparatedPolygonTrajectory_endpoint_continuous_and_piece_coverage
    (m : ℕ) (hm : 2 ≤ m) (tau : ℝ) (htau : 0 < tau) :
    let horizon : ℝ≥0 := ⟨2 * tau, by positivity⟩
    ∃ eta : ℝ, 0 < eta ∧ ∀ u ∈ Set.Icc 0 eta, ∀ epsilon : ℝ,
      (∀ particle : Fin ((2 * m + 2) + 2),
        VelocityContinuousAt (toySeparatedPolygonTrajectory m tau u epsilon) particle 0 ∧
        VelocityContinuousAt (toySeparatedPolygonTrajectory m tau u epsilon) particle horizon) ∧
      ∀ piece : MaximalTrajectoryLinearPiece
          (toySeparatedPolygonTrajectory m tau u epsilon) horizon,
        (piece.1.times ∩ Set.Icc 0 horizon).Nonempty := by
  let alpha : ℝ := Real.pi / (2 * m + 2)
  let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
  let c := Real.tan (2 * alpha)
  let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
  let V := fun label => (c / tau) * Real.sin (angle label)
  let star := (tau * (1 + Real.tan ((0 - 3 / 2) * alpha) / c)) / 2
  let direction : Velocity 3 := EuclideanSpace.single (0 : Fin 3) 1
  let shift : Position 3 := (2 : ℝ) • EuclideanSpace.single (1 : Fin 3) 1
  let core := fun u epsilon =>
    toySortedRodTrajectory direction epsilon (fun label => X label + u * V label ^ 2) V
  let originalTail := fun epsilon =>
    toySortedRodTrajectory direction epsilon (![-star, star] : Fin 2 → ℝ) ![1, -1]
  let tail := fun epsilon => toyTrajectoryTranslate shift (originalTail epsilon)
  let horizon : ℝ≥0 := ⟨2 * tau, by positivity⟩
  change ∃ eta : ℝ, 0 < eta ∧ ∀ u ∈ Set.Icc 0 eta, ∀ epsilon : ℝ,
    (∀ particle : Fin ((2 * m + 2) + 2),
      VelocityContinuousAt (toyAppendTrajectory (core u epsilon) (tail epsilon)) particle 0 ∧
      VelocityContinuousAt (toyAppendTrajectory (core u epsilon) (tail epsilon)) particle horizon) ∧
    ∀ piece : MaximalTrajectoryLinearPiece
        (toyAppendTrajectory (core u epsilon) (tail epsilon)) horizon,
      (piece.1.times ∩ Set.Icc 0 horizon).Nonempty
  have hV : Function.Injective V := by
    have h := toy_polygon_velocity_injective (2 * m + 2) ⟨m + 1, by omega⟩
      (by omega) tau htau
    push_cast at h
    exact h
  obtain ⟨hstarPositive, hstarBefore, _, _, _⟩ := toy_polygon_fixed_early_time m hm tau htau
  change 0 < star at hstarPositive
  change star < tau at hstarBefore
  have htailZero := not_mem_two_crossings star 0 hstarPositive.ne
  have htailHorizon := not_mem_two_crossings star (2 * tau) (by linarith)
  obtain ⟨eta, heta, horder⟩ := toyAffineCrossingTime_quadratic_order_stability X V 0 (2 * tau)
  refine ⟨eta, heta, ?_⟩
  intro u hu epsilon
  have hcoreNo (boundary : ℝ) (hboundary : boundary = 0 ∨ boundary = 2 * tau) :
      boundary ∉ toyAffineCrossingTimes (fun label => X label + u * V label ^ 2) V := by
    intro hcross
    obtain ⟨first, second, hlt, hposition⟩ :=
      (mem_toyAffineCrossingTimes_iff _ V hV boundary).mp hcross
    have hne := hlt.ne
    have htime : boundary =
        toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V first second :=
      (toyAffineCrossingTime_eq_iff _ V first second (fun heq => hne (hV heq)) _).mpr hposition
    have hboundaries := toy_polygon_crossingTime_ne_boundaries m hm tau htau first second hne
    rcases hboundary with rfl | rfl
    · rcases lt_or_gt_of_ne hboundaries.1 with hbefore | hafter
      · have hnew := (horder u hu).2.2.1 first second hbefore
        dsimp only at hnew
        rw [← htime] at hnew
        exact lt_irrefl 0 hnew
      · have hnew := (horder u hu).2.1 first second hafter
        dsimp only at hnew
        rw [← htime] at hnew
        exact lt_irrefl 0 hnew
    · rcases lt_or_gt_of_ne hboundaries.2.2 with hbefore | hafter
      · have hnew := (horder u hu).2.2.2.2 first second hbefore
        dsimp only at hnew
        rw [← htime] at hnew
        exact lt_irrefl (2 * tau) hnew
      · have hnew := (horder u hu).2.2.2.1 first second hafter
        dsimp only at hnew
        rw [← htime] at hnew
        exact lt_irrefl (2 * tau) hnew
  have hcoreZero := hcoreNo 0 (Or.inl rfl)
  have hcoreHorizon := hcoreNo (2 * tau) (Or.inr rfl)
  constructor
  · intro particle
    refine Fin.addCases (fun rank => ?_) (fun rank => ?_) particle
    · constructor
      · exact (toyAppendTrajectory_continuity_castAdd (core u epsilon) (tail epsilon)
          rank 0).2.1.mpr
          (toySortedRodTrajectory_velocity_continuous_of_not_crossing direction epsilon _ V hV
            rank 0 hcoreZero)
      · exact (toyAppendTrajectory_continuity_castAdd (core u epsilon) (tail epsilon)
          rank horizon).2.1.mpr
          (toySortedRodTrajectory_velocity_continuous_of_not_crossing direction epsilon _ V hV
            rank horizon hcoreHorizon)
    · constructor
      · apply (toyAppendTrajectory_continuity_natAdd (core u epsilon) (tail epsilon) rank 0).2.1.mpr
        change VelocityContinuousAt (originalTail epsilon) rank 0
        exact toySortedRodTrajectory_velocity_continuous_of_not_crossing direction epsilon _ _
          two_velocities_injective rank 0 htailZero
      · apply (toyAppendTrajectory_continuity_natAdd (core u epsilon) (tail epsilon)
          rank horizon).2.1.mpr
        change VelocityContinuousAt (originalTail epsilon) rank horizon
        exact toySortedRodTrajectory_velocity_continuous_of_not_crossing direction epsilon _ _
          two_velocities_injective rank horizon htailHorizon
  · intro piece
    obtain ⟨source, rfl⟩ :=
      (toyAppendTrajectory_maximalPieceEquiv (core u epsilon) (tail epsilon) horizon).surjective piece
    cases source with
    | inl original =>
        exact toySortedRodTrajectory_maximalPiece_meets_window direction epsilon _ V hV horizon
          hcoreHorizon original
    | inr translated =>
        obtain ⟨original, rfl⟩ :=
          (toyTrajectoryTranslate_maximalPieceEquiv shift (originalTail epsilon) horizon).surjective
            translated
        exact toySortedRodTrajectory_maximalPiece_meets_window direction epsilon _ _
          two_velocities_injective horizon htailHorizon original

end Boltzmann.Molecule
