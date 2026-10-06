module

public import Boltzmann.Molecule.Cutting.ToySeparatedPolygonTrajectory
public import Boltzmann.Molecule.Cutting.ToyPolygonCollisionRanks
public import Boltzmann.Molecule.Cutting.ToySortedOrderedPieces

/-!
# Actual participating particles of each original separated polygon event

The original parity-correct group/interface or isolated unit specifies its
actual event time and its two native appended particle ranks. At that time
we prove the original ordered collision law on the full trajectory, and
then classify both velocity jumps and collision participation for every
original particle. The other block is continuous by actual event separation.
All perturbation bounds precede the sphere diameter. No associated reduction,
maximal-piece correspondence, density support, or kernel mass is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- Each specified original event occurs at its original two appended
physical ranks, strictly inside the physical window, with normal `-e₁`. -/
theorem toySeparatedPolygonTrajectory_collision_at_event_ranks
    (m : ℕ) (hm : 2 ≤ m) (tau : ℝ) (htau : 0 < tau) :
    let alpha := Real.pi / (2 * m + 2)
    let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / tau) * Real.sin (angle label)
    let tStar := (tau * (1 + Real.tan ((0 - 3 / 2) * alpha) / c)) / 2
    ∃ eta : ℝ, 0 < eta ∧ ∀ u ∈ Set.Ioc 0 eta, ∀ epsilon ∈ Set.Ioo (0 : ℝ) 1,
      ∀ index : {index : Fin 4 × Fin (2 * m + 1) // index.2.val % 2 = index.1.val % 2} ⊕ Unit,
      ∀ time : ℝ≥0,
      (time : ℝ) = (match index with
        | Sum.inl i => toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V
            (toyPolygonPairFirst m i.1.1 i.1.2) (toyPolygonPairSecond m i.1.1 i.1.2)
        | Sum.inr _ => tStar) →
      (time : ℝ) ∈ Set.Ioo 0 (2 * tau) ∧
      CollisionAtPair epsilon (toySeparatedPolygonTrajectory m tau u epsilon) time
        (match index with
          | Sum.inl i => Fin.castAdd 2 (i.1.2).castSucc
          | Sum.inr _ => Fin.natAdd (2 * m + 2) 0)
        (match index with
          | Sum.inl i => Fin.castAdd 2 (i.1.2).succ
          | Sum.inr _ => Fin.natAdd (2 * m + 2) 1)
        (-(EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) := by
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
  obtain ⟨etaRanks, hetaRanks, hranks⟩ :=
    toy_polygon_quadratic_collision_at_native_ranks m hm tau htau
  obtain ⟨etaWindow, hetaWindow, hwindow⟩ :=
    toy_polygon_quadratic_window_stability m hm tau htau
  obtain ⟨htStar, htStarLayer, etaEarly, hetaEarly, hearly⟩ :=
    toy_polygon_fixed_early_time m hm tau htau
  change 0 < tStar at htStar
  change tStar < tau at htStarLayer
  let timeStar : ℝ≥0 := ⟨tStar, htStar.le⟩
  have hunit : ‖direction‖ = 1 := by simp [direction]
  have hV : Function.Injective V := by
    have h := toy_polygon_velocity_injective (2 * m + 2) ⟨m + 1, by omega⟩ (by omega) tau htau
    push_cast at h
    exact h
  refine ⟨min etaRanks (min etaWindow etaEarly),
    lt_min hetaRanks (lt_min hetaWindow hetaEarly), ?_⟩
  intro u hu epsilon hepsilon index time htime
  have huRanks : u ∈ Set.Ioc 0 etaRanks := ⟨hu.1, hu.2.trans (min_le_left _ _)⟩
  have huWindow : u ∈ Set.Icc 0 etaWindow :=
    ⟨hu.1.le, hu.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have huEarly : u ∈ Set.Icc 0 etaEarly :=
    ⟨hu.1.le, hu.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have htailEvents : velocityDiscontinuityTimes (tail epsilon) = {timeStar} := by
    change velocityDiscontinuityTimes
      (toySortedRodTrajectory direction epsilon ![-tStar, tStar] ![1, -1]) = {timeStar}
    exact toy_sorted_two_particle_discontinuityTimes direction hunit epsilon hepsilon.1 timeStar
  cases index with
  | inl index =>
    rcases index with ⟨⟨group, atom⟩, hparity⟩
    let first := toyPolygonPairFirst m group atom
    let second := toyPolygonPairSecond m group atom
    let T := toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V first second
    change (time : ℝ) = T at htime
    have hne : first ≠ second := toyPolygonPair_ne m group atom hparity
    have hTwindow : T ∈ Set.Ioo 0 (2 * tau) := by
      have hold := toy_polygon_group_time_mem_Ioo m hm tau htau group
      have hlayer := toy_polygon_group_time_layer m hm tau htau group
      have heq := toyPolygonPair_crossingTime_eq_group m hm tau htau group atom hparity
      have hstable := hwindow u huWindow first second hne
      change (_ ↔ _) ∧ (T ∈ Set.Ioo 0 tau ↔ _) ∧
        (T ∈ Set.Ioo tau (2 * tau) ↔ _) at hstable
      by_cases hg : group.val < 2
      · have hnew := hstable.2.1.mpr (heq.symm ▸ ⟨hold.1, hlayer.1.mpr hg⟩)
        exact ⟨hnew.1, hnew.2.trans (by linarith)⟩
      · have hnew := hstable.2.2.mpr (heq.symm ▸ ⟨hlayer.2.mpr (by omega), hold.2⟩)
        exact ⟨htau.trans hnew.1, hnew.2⟩
    have hbefore : tStar < T := hearly u huEarly first second hne
      (Set.Ioo_subset_Icc_self hTwindow)
    have hother : ∀ particle : Fin 2, VelocityContinuousAt (tail epsilon) particle time := by
      intro particle
      by_contra hjump
      have hmem : time ∈ velocityDiscontinuityTimes (tail epsilon) := ⟨particle, hjump⟩
      have heq : time = timeStar := Set.mem_singleton_iff.mp (htailEvents ▸ hmem)
      have hreal : (time : ℝ) = tStar := congrArg (fun t : ℝ≥0 => (t : ℝ)) heq
      exact (ne_of_lt hbefore) (hreal.symm.trans htime)
    have hcollision := hranks u huRanks 3 direction hunit epsilon hepsilon.1
      group atom hparity time htime
    exact ⟨htime ▸ hTwindow,
      toyAppendTrajectory_collision_castAdd (core u epsilon) (tail epsilon) hcollision hother⟩
  | inr isolated =>
    change (time : ℝ) = tStar at htime
    have hother : ∀ particle : Fin (2 * m + 2),
        VelocityContinuousAt (core u epsilon) particle time := by
      intro particle
      by_contra hjump
      have hcross := toySortedRodTrajectory_discontinuityTimes_subset direction epsilon
        (fun label => X label + u * V label ^ 2) V hV
        (show time ∈ velocityDiscontinuityTimes (core u epsilon) from ⟨particle, hjump⟩)
      obtain ⟨first, second, horder, hposition⟩ :=
        (mem_toyAffineCrossingTimes_iff (fun label => X label + u * V label ^ 2) V hV
          (time : ℝ)).mp hcross
      have hT : toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V first second =
          (time : ℝ) :=
        ((toyAffineCrossingTime_eq_iff _ V first second
          (fun heq => horder.ne (hV heq)) (time : ℝ)).mpr hposition).symm
      have hbefore := hearly u huEarly first second horder.ne (by
        change toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V first second ∈
          Set.Icc 0 (2 * tau)
        rw [hT, htime]
        exact ⟨htStar.le, by linarith⟩)
      change tStar < toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V first second
        at hbefore
      rw [hT, htime] at hbefore
      exact (lt_irrefl tStar) hbefore
    have hcollision : CollisionAtPair epsilon (tail epsilon) time 0 1 (-direction) := by
      have hbase := toy_sorted_two_particle_collision direction hunit epsilon hepsilon.1 time
      rw [htime] at hbase
      exact (toyTrajectoryTranslate_collisionAtPair_iff shift _ epsilon time 0 1 (-direction)).mpr hbase
    refine ⟨?_, toyAppendTrajectory_collision_natAdd (core u epsilon) (tail epsilon) hcollision hother⟩
    rw [htime]
    exact ⟨htStar, by linarith⟩

/-- At every specified actual event, both the original velocity-jump and
original collision-participation predicates hold exactly at its two native
particle ranks. The common bound is independent of the diameter. -/
theorem toySeparatedPolygonTrajectory_participates_iff_event_ranks
    (m : ℕ) (hm : 2 ≤ m) (tau : ℝ) (htau : 0 < tau) :
    let alpha := Real.pi / (2 * m + 2)
    let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / tau) * Real.sin (angle label)
    let tStar := (tau * (1 + Real.tan ((0 - 3 / 2) * alpha) / c)) / 2
    ∃ eta : ℝ, 0 < eta ∧ ∀ u ∈ Set.Ioc 0 eta, ∀ epsilon ∈ Set.Ioo (0 : ℝ) 1,
      ∀ index : {index : Fin 4 × Fin (2 * m + 1) // index.2.val % 2 = index.1.val % 2} ⊕ Unit,
      ∀ time : ℝ≥0,
      (time : ℝ) = (match index with
        | Sum.inl i => toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V
            (toyPolygonPairFirst m i.1.1 i.1.2) (toyPolygonPairSecond m i.1.1 i.1.2)
        | Sum.inr _ => tStar) →
      ∀ particle : Fin ((2 * m + 2) + 2),
      let first := match index with
        | Sum.inl i => Fin.castAdd 2 (i.1.2).castSucc
        | Sum.inr _ => Fin.natAdd (2 * m + 2) 0
      let second := match index with
        | Sum.inl i => Fin.castAdd 2 (i.1.2).succ
        | Sum.inr _ => Fin.natAdd (2 * m + 2) 1
      (VelocityDiscontinuousAt (toySeparatedPolygonTrajectory m tau u epsilon) particle time ↔
        particle = first ∨ particle = second) ∧
      (ParticleParticipatesInCollisionAt epsilon (toySeparatedPolygonTrajectory m tau u epsilon) time particle ↔
        particle = first ∨ particle = second) := by
  obtain ⟨etaRanks, hetaRanks, hranks⟩ :=
    toySeparatedPolygonTrajectory_collision_at_event_ranks m hm tau htau
  obtain ⟨etaAdmissible, hetaAdmissible, hadmissible⟩ :=
    toySeparatedPolygonTrajectory_admissible_nonoverlap m hm tau htau
  refine ⟨min etaRanks etaAdmissible, lt_min hetaRanks hetaAdmissible, ?_⟩
  intro u hu epsilon hepsilon index time htime particle
  obtain ⟨hwindow, hcollision⟩ := hranks u ⟨hu.1, hu.2.trans (min_le_left _ _)⟩
    epsilon hepsilon index time htime
  have hadm := (hadmissible u ⟨hu.1, hu.2.trans (min_le_right _ _)⟩ epsilon hepsilon).1
  have htimeWindow : time ∈ {t : ℝ≥0 | (t : ℝ) ∈ Set.Icc 0 (2 * tau)} :=
    Set.Ioo_subset_Icc_self hwindow
  exact ⟨hcollision.discontinuities.only particle,
    (hadm.toy_participates_iff_discontinuous htimeWindow particle).trans
      (hcollision.discontinuities.only particle)⟩

end

end Boltzmann.Molecule
