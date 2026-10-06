module

public import Boltzmann.Molecule.Cutting.ToyPolygonAdmissible
public import Boltzmann.Molecule.Cutting.ToyPolygonEarlyTime
public import Boltzmann.Molecule.Cutting.ToyTwoParticleTrajectory
public import Boltzmann.Molecule.Cutting.ToyTrajectoryTranslate
public import Boltzmann.Molecule.Cutting.ToyTrajectoryAppendAdmissible
public import Boltzmann.Molecule.Cutting.ToyConfigurationSeparation

/-!
# An actual polygon trajectory with a separated two-particle component

The original sorted polygon occupies the first coordinate axis in dimension
three. The original symmetric two-particle sorted trajectory is translated
by two units in the second coordinate and appended with the native particle
embeddings. Its specified collision precedes every polygon collision in the
closed two-layer window. The common perturbation bound is independent of
the sphere diameter.

The conclusions are the original local admissibility and global-in-time
configuration non-overlap predicates. This file does not construct an
associated topological reduction or assert any density or kernel support.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- The original polygon sorted path followed by the original translated
two-particle block, using the existing fixed-order trajectory append. -/
def toySeparatedPolygonTrajectory (m : ℕ) (tau u epsilon : ℝ) :
    RawTrajectory 3 ((2 * m + 2) + 2) :=
  let alpha := Real.pi / (2 * m + 2)
  let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
  let c := Real.tan (2 * alpha)
  let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
  let V := fun label => (c / tau) * Real.sin (angle label)
  let tStar := (tau * (1 + Real.tan ((0 - 3 / 2) * alpha) / c)) / 2
  let direction : Velocity 3 := EuclideanSpace.single (0 : Fin 3) 1
  let shift : Position 3 := (2 : ℝ) • EuclideanSpace.single (1 : Fin 3) 1
  toyAppendTrajectory
    (toySortedRodTrajectory direction epsilon (fun label => X label + u * V label ^ 2) V)
    (toyTrajectoryTranslate shift
      (toySortedRodTrajectory direction epsilon ![-tStar, tStar] ![1, -1]))

private theorem admissibleOn_mono {d N : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {times larger : Set ℝ≥0}
    (h : AdmissibleTrajectoryOn epsilon gamma larger) (hsub : times ⊆ larger) :
    AdmissibleTrajectoryOn epsilon gamma times where
  piecewiseAffine particle := by
    obtain ⟨breaks, hdiscrete, hflight⟩ := h.piecewiseAffine particle
    refine ⟨breaks, hdiscrete.mono (Set.inter_subset_inter_right _ hsub), ?_⟩
    intro a b ha hb hab hbreaks
    exact hflight a b (hsub ha) (hsub hb) hab hbreaks
  positionContinuous particle := (h.positionContinuous particle).mono hsub
  velocityLeftContinuous particle time htime :=
    (h.velocityLeftContinuous particle time (hsub htime)).mono
      (Set.inter_subset_inter_left _ hsub)
  discontinuityTimesDiscrete :=
    h.discontinuityTimesDiscrete.mono (Set.inter_subset_inter_right _ hsub)
  collisionLaw htime hdiscontinuous := h.collisionLaw (hsub htime) hdiscontinuous

/-- One diameter-independent perturbation interval makes the actual appended
trajectory admissible on the entire original two-layer window. For every
original nonnegative time, all particles are non-overlapping; cross-block
separation follows from their literal second coordinates zero and two. -/
theorem toySeparatedPolygonTrajectory_admissible_nonoverlap
    (m : ℕ) (hm : 2 ≤ m) (tau : ℝ) (htau : 0 < tau) :
    ∃ eta : ℝ, 0 < eta ∧ ∀ u ∈ Set.Ioc 0 eta,
      ∀ epsilon ∈ Set.Ioo (0 : ℝ) 1,
        AdmissibleTrajectoryOn epsilon (toySeparatedPolygonTrajectory m tau u epsilon)
          {time : ℝ≥0 | (time : ℝ) ∈ Set.Icc 0 (2 * tau)} ∧
        ∀ time : ℝ≥0, Nonoverlap epsilon (toySeparatedPolygonTrajectory m tau u epsilon time) := by
  let alpha : ℝ := Real.pi / (2 * m + 2)
  let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
  let c := Real.tan (2 * alpha)
  let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
  let V := fun label => (c / tau) * Real.sin (angle label)
  let tStar := (tau * (1 + Real.tan ((0 - 3 / 2) * alpha) / c)) / 2
  let direction : Velocity 3 := EuclideanSpace.single (0 : Fin 3) 1
  let shift : Position 3 := (2 : ℝ) • EuclideanSpace.single (1 : Fin 3) 1
  let core := fun u epsilon =>
    toySortedRodTrajectory direction epsilon (fun label => X label + u * V label ^ 2) V
  let tail := fun epsilon => toyTrajectoryTranslate shift
    (toySortedRodTrajectory direction epsilon ![-tStar, tStar] ![1, -1])
  let times : Set ℝ≥0 := {time | (time : ℝ) ∈ Set.Icc 0 (2 * tau)}
  change ∃ eta : ℝ, 0 < eta ∧ ∀ u ∈ Set.Ioc 0 eta,
    ∀ epsilon ∈ Set.Ioo (0 : ℝ) 1,
      AdmissibleTrajectoryOn epsilon (toyAppendTrajectory (core u epsilon) (tail epsilon)) times ∧
      ∀ time : ℝ≥0, Nonoverlap epsilon (toyAppendTrajectory (core u epsilon) (tail epsilon) time)
  obtain ⟨etaCore, hetaCore, hcoreAdmissible⟩ := toy_polygon_sorted_admissible_on m hm tau htau
  obtain ⟨htStar, htStarLayer, etaEarly, hetaEarly, hearly⟩ :=
    toy_polygon_fixed_early_time m hm tau htau
  change 0 < tStar at htStar
  change tStar < tau at htStarLayer
  let timeStar : ℝ≥0 := ⟨tStar, htStar.le⟩
  have hunit : ‖direction‖ = 1 := by simp [direction]
  have hV : Function.Injective V := by
    have h := toy_polygon_velocity_injective (2 * m + 2) ⟨m + 1, by omega⟩
      (by omega) tau htau
    push_cast at h
    exact h
  have htwoV : Function.Injective (![1, -1] : Fin 2 → ℝ) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | norm_num at hab
  refine ⟨min etaCore etaEarly, lt_min hetaCore hetaEarly, ?_⟩
  intro u hu epsilon hepsilon
  have huCore : u ∈ Set.Ioc 0 etaCore := ⟨hu.1, hu.2.trans (min_le_left _ _)⟩
  have huEarly : u ∈ Set.Icc 0 etaEarly := ⟨hu.1.le, hu.2.trans (min_le_right _ _)⟩
  have hleft : AdmissibleTrajectoryOn epsilon (core u epsilon) times :=
    hcoreAdmissible u huCore 3 direction epsilon hunit hepsilon.1
  have htailAll : AdmissibleTrajectoryOn epsilon (tail epsilon) Set.univ :=
    (toyTrajectoryTranslate_admissibleOn_iff shift _ epsilon Set.univ).mpr
      (toy_sorted_two_particle_admissible direction hunit epsilon hepsilon.1 _ _ htwoV)
  have hright : AdmissibleTrajectoryOn epsilon (tail epsilon) times :=
    admissibleOn_mono htailAll (Set.subset_univ _)
  have hrightEvents : velocityDiscontinuityTimes (tail epsilon) = {timeStar} := by
    change velocityDiscontinuityTimes
      (toySortedRodTrajectory direction epsilon ![-tStar, tStar] ![1, -1]) = {timeStar}
    exact toy_sorted_two_particle_discontinuityTimes direction hunit epsilon hepsilon.1 timeStar
  have hfiniteLeft : (velocityDiscontinuityTimes (core u epsilon) ∩ times).Finite :=
    (toySortedRodTrajectory_discontinuityTimes_finite direction epsilon
      (fun label => X label + u * V label ^ 2) V hV).subset Set.inter_subset_left
  have hfiniteRight : (velocityDiscontinuityTimes (tail epsilon) ∩ times).Finite := by
    rw [hrightEvents]
    exact (Set.finite_singleton timeStar).subset Set.inter_subset_left
  have hdisjoint : Disjoint (velocityDiscontinuityTimes (core u epsilon) ∩ times)
      (velocityDiscontinuityTimes (tail epsilon) ∩ times) := by
    apply Set.disjoint_left.mpr
    intro time hleftEvent hrightEvent
    have htime : time = timeStar := Set.mem_singleton_iff.mp (hrightEvents ▸ hrightEvent.1)
    have hcross := toySortedRodTrajectory_discontinuityTimes_subset direction epsilon
      (fun label => X label + u * V label ^ 2) V hV hleftEvent.1
    obtain ⟨first, second, horder, hposition⟩ :=
      (mem_toyAffineCrossingTimes_iff (fun label => X label + u * V label ^ 2) V hV
        (time : ℝ)).mp hcross
    have htimeEq : toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V first second =
        (time : ℝ) :=
      ((toyAffineCrossingTime_eq_iff _ V first second
        (fun heq => horder.ne (hV heq)) (time : ℝ)).mpr hposition).symm
    have hbefore := hearly u huEarly first second horder.ne (by
      change toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V first second ∈
        Set.Icc 0 (2 * tau)
      rw [htimeEq]
      exact hleftEvent.2)
    change tStar < toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V first second
      at hbefore
    rw [htimeEq, htime] at hbefore
    exact (lt_irrefl tStar) hbefore
  refine ⟨toyAppendTrajectory_admissibleOn (core u epsilon) (tail epsilon)
    hleft hright hfiniteLeft hfiniteRight hdisjoint, ?_⟩
  intro time
  apply (toy_appendConfiguration_nonoverlap_iff epsilon (core u epsilon time) (tail epsilon time)).mpr
  refine ⟨toySortedRodTrajectory_nonoverlap direction hunit epsilon hepsilon.1.le _ _ time,
    (toyTrajectoryTranslate_nonoverlap_iff shift _ epsilon time).mpr
      (toySortedRodTrajectory_nonoverlap direction hunit epsilon hepsilon.1.le _ _ time), ?_⟩
  intro first second
  have hcoreCoordinate : (position (core u epsilon time first)) (1 : Fin 3) = 0 := by
    simp [core, toySortedRodTrajectory, position, direction, PiLp.smul_apply]
  have htailCoordinate : (position (tail epsilon time second)) (1 : Fin 3) = 2 := by
    simp [tail, toyTrajectoryTranslate, toySortedRodTrajectory, position, direction, shift,
      PiLp.add_apply, PiLp.smul_apply]
  have hgap := toy_coordinate_gap_le_distance
    (position (core u epsilon time first)) (position (tail epsilon time second)) (1 : Fin 3)
  rw [hcoreCoordinate, htailCoordinate] at hgap
  norm_num at hgap
  exact (show epsilon ≤ 2 by linarith [hepsilon.2]).trans hgap

end

end Boltzmann.Molecule
