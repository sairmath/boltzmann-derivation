module

public import Boltzmann.Molecule.Cutting.ToySeparatedPolygonTrajectory
public import Boltzmann.Molecule.Cutting.ToyPolygonCollisionOccurrences
public import Boltzmann.Molecule.Cutting.ToyTrajectoryAppendOccurrences
public import Boltzmann.Molecule.Cutting.ToyPathCandidateEventIndices

/-!
# Original candidate collision atoms and actual separated-trajectory events

The original parity-correct polygon indices and the original isolated atom
map to the actual collision occurrences of the existing appended trajectory.
The core map is the proved original pair-time map; the tail map is its
specified genuine collision, with uniqueness from its actual singleton
velocity-event set. Native append preserves both original event times.

The candidate theorem composes the existing tagged-source atom equivalence.
No atom is replaced by a cardinality-selected index. This is an event-carrier
bridge; the maximal-piece and port fields of a full topological reduction
are not asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

private theorem admissibleOn_univ_restrict {d N : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d N} (h : AdmissibleTrajectoryOn epsilon gamma Set.univ)
    (times : Set ℝ≥0) : AdmissibleTrajectoryOn epsilon gamma times where
  piecewiseAffine particle := by
    obtain ⟨breaks, hdiscrete, hflight⟩ := h.piecewiseAffine particle
    refine ⟨breaks, ?_, ?_⟩
    · exact hdiscrete.mono (Set.inter_subset_inter_right _ (Set.subset_univ _))
    · intro a b _ _ hab hbreaks
      exact hflight a b (Set.mem_univ _) (Set.mem_univ _) hab hbreaks
  positionContinuous particle := (h.positionContinuous particle).mono (Set.subset_univ _)
  velocityLeftContinuous particle time _ :=
    (h.velocityLeftContinuous particle time (Set.mem_univ _)).mono
      (Set.inter_subset_inter_left _ (Set.subset_univ _))
  discontinuityTimesDiscrete :=
    h.discontinuityTimesDiscrete.mono (Set.inter_subset_inter_right _ (Set.subset_univ _))
  collisionLaw _ hdiscontinuous := h.collisionLaw (Set.mem_univ _) hdiscontinuous

private def translatedTwoParticleEventEquiv {d : ℕ}
    (direction : Velocity d) (hunit : ‖direction‖ = 1) (shift : Position d)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (timeStar horizon : ℝ≥0)
    (htime : timeStar ≤ horizon) :
    Unit ≃ CollisionOccurrenceOn epsilon
      (toyTrajectoryTranslate shift
        (toySortedRodTrajectory direction epsilon ![-(timeStar : ℝ), (timeStar : ℝ)] ![1, -1]))
      horizon where
  toFun _ := ⟨timeStar, ⟨zero_le, htime⟩, ⟨0, 1, -direction,
    (toyTrajectoryTranslate_collisionAtPair_iff shift _ epsilon timeStar 0 1 (-direction)).mpr
      (toy_sorted_two_particle_collision direction hunit epsilon hepsilon timeStar)⟩⟩
  invFun _ := ()
  left_inv current := by cases current; rfl
  right_inv event := by
    apply Subtype.ext
    have hevent := collisionTimes_subset_velocityDiscontinuityTimes event.2.2
    change event.1 ∈ velocityDiscontinuityTimes
      (toySortedRodTrajectory direction epsilon ![-(timeStar : ℝ), (timeStar : ℝ)] ![1, -1])
      at hevent
    rw [toy_sorted_two_particle_discontinuityTimes direction hunit epsilon hepsilon timeStar]
      at hevent
    exact (Set.mem_singleton_iff.mp hevent).symm

/-- The original polygon index or isolated singleton determines exactly
one actual collision of the existing separated trajectory. Its time is
respectively the literal original perturbed pair time or the fixed early
time, and the common perturbation bound precedes every diameter. -/
theorem toySeparatedPolygonTrajectory_collision_occurrence_equiv
    (m : ℕ) (hm : 2 ≤ m) (tau : ℝ) (htau : 0 < tau) :
    let alpha := Real.pi / (2 * m + 2)
    let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / tau) * Real.sin (angle label)
    let tStar := (tau * (1 + Real.tan ((0 - 3 / 2) * alpha) / c)) / 2
    let horizon : ℝ≥0 := ⟨2 * tau, by positivity⟩
    ∃ eta : ℝ, 0 < eta ∧ ∀ u ∈ Set.Ioc 0 eta, ∀ epsilon ∈ Set.Ioo (0 : ℝ) 1,
      ∃ eventMap :
        ({index : Fin 4 × Fin (2 * m + 1) // index.2.val % 2 = index.1.val % 2} ⊕ Unit) ≃
          CollisionOccurrenceOn epsilon (toySeparatedPolygonTrajectory m tau u epsilon) horizon,
        (∀ index, ((eventMap (Sum.inl index)).1 : ℝ) =
          toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V
            (toyPolygonPairFirst m index.1.1 index.1.2)
            (toyPolygonPairSecond m index.1.1 index.1.2)) ∧
        ((eventMap (Sum.inr ())).1 : ℝ) = tStar := by
  let alpha : ℝ := Real.pi / (2 * m + 2)
  let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
  let c := Real.tan (2 * alpha)
  let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
  let V := fun label => (c / tau) * Real.sin (angle label)
  let tStar := (tau * (1 + Real.tan ((0 - 3 / 2) * alpha) / c)) / 2
  let horizon : ℝ≥0 := ⟨2 * tau, by positivity⟩
  let direction : Velocity 3 := EuclideanSpace.single (0 : Fin 3) 1
  let shift : Position 3 := (2 : ℝ) • EuclideanSpace.single (1 : Fin 3) 1
  let core := fun u epsilon =>
    toySortedRodTrajectory direction epsilon (fun label => X label + u * V label ^ 2) V
  let tail := fun epsilon => toyTrajectoryTranslate shift
    (toySortedRodTrajectory direction epsilon ![-tStar, tStar] ![1, -1])
  obtain ⟨etaOccurrences, hetaOccurrences, hoccurrences⟩ :=
    toy_polygon_collision_occurrence_equiv m hm tau htau
  obtain ⟨etaCore, hetaCore, hcoreAdmissible⟩ :=
    toy_polygon_sorted_admissible_on m hm tau htau
  obtain ⟨htStar, htStarLayer, etaEarly, hetaEarly, hearly⟩ :=
    toy_polygon_fixed_early_time m hm tau htau
  change 0 < tStar at htStar
  change tStar < tau at htStarLayer
  let timeStar : ℝ≥0 := ⟨tStar, htStar.le⟩
  have htimeStar : timeStar ≤ horizon := by change tStar ≤ 2 * tau; linarith
  have hunit : ‖direction‖ = 1 := by simp [direction]
  have hV : Function.Injective V := by
    have h := toy_polygon_velocity_injective (2 * m + 2) ⟨m + 1, by omega⟩
      (by omega) tau htau
    push_cast at h
    exact h
  have htwoV : Function.Injective (![1, -1] : Fin 2 → ℝ) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | norm_num at hab
  refine ⟨min etaOccurrences (min etaCore etaEarly),
    lt_min hetaOccurrences (lt_min hetaCore hetaEarly), ?_⟩
  intro u hu epsilon hepsilon
  have huOccurrences : u ∈ Set.Ioc 0 etaOccurrences := ⟨hu.1, hu.2.trans (min_le_left _ _)⟩
  have huCore : u ∈ Set.Ioc 0 etaCore :=
    ⟨hu.1, hu.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have huEarly : u ∈ Set.Icc 0 etaEarly :=
    ⟨hu.1.le, hu.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨coreMap, hcoreTime⟩ := hoccurrences u huOccurrences 3 direction hunit epsilon hepsilon.1
  have hleft : AdmissibleTrajectoryOn epsilon (core u epsilon) (Set.Icc 0 horizon) :=
    hcoreAdmissible u huCore 3 direction epsilon hunit hepsilon.1
  have htailAll : AdmissibleTrajectoryOn epsilon (tail epsilon) Set.univ :=
    (toyTrajectoryTranslate_admissibleOn_iff shift _ epsilon Set.univ).mpr
      (toy_sorted_two_particle_admissible direction hunit epsilon hepsilon.1 _ _ htwoV)
  have hright : AdmissibleTrajectoryOn epsilon (tail epsilon) (Set.Icc 0 horizon) :=
    admissibleOn_univ_restrict htailAll _
  have hrightEvents : velocityDiscontinuityTimes (tail epsilon) = {timeStar} := by
    change velocityDiscontinuityTimes
      (toySortedRodTrajectory direction epsilon ![-tStar, tStar] ![1, -1]) = {timeStar}
    exact toy_sorted_two_particle_discontinuityTimes direction hunit epsilon hepsilon.1 timeStar
  have hdisjoint : Disjoint (velocityDiscontinuityTimes (core u epsilon) ∩ Set.Icc 0 horizon)
      (velocityDiscontinuityTimes (tail epsilon) ∩ Set.Icc 0 horizon) := by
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
  let tailMap := translatedTwoParticleEventEquiv direction hunit shift epsilon hepsilon.1
    timeStar horizon htimeStar
  let appendMap := toyAppendTrajectory_collisionOccurrenceEquiv (core u epsilon) (tail epsilon)
    epsilon horizon hleft hright hdisjoint
  let eventMap := (Equiv.sumCongr coreMap tailMap).trans appendMap
  refine ⟨eventMap, ?_, ?_⟩
  · intro index
    change ((appendMap (Sum.inl (coreMap index))).1 : ℝ) = _
    exact hcoreTime index
  · rfl

namespace ToyPathSequence

/-- Every original collision atom of the same native candidate corresponds
bijectively to an actual collision of the existing full separated trajectory.
The displayed formula preserves its actual source group/interface or its
original isolated-atom time. All original candidate parameters are retained. -/
theorem candidateCollisionAtomEquivOccurrences
    (parameters : Proposition325Parameters) (hL : 2 ≤ parameters.L)
    (m : ℕ) (hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1)
    (hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2) (hm : 2 ≤ m)
    (tau : ℝ) (htau : 0 < tau) :
    let alpha := Real.pi / (2 * m + 2)
    let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / tau) * Real.sin (angle label)
    let tStar := (tau * (1 + Real.tan ((0 - 3 / 2) * alpha) / c)) / 2
    let horizon : ℝ≥0 := ⟨2 * tau, by positivity⟩
    ∃ eta : ℝ, 0 < eta ∧ ∀ u ∈ Set.Ioc 0 eta, ∀ epsilon ∈ Set.Ioo (0 : ℝ) 1,
      ∃ eventMap : (candidate parameters hL m hcap₁ hcap₂).data.incidence.CollisionAtom ≃
          CollisionOccurrenceOn epsilon (toySeparatedPolygonTrajectory m tau u epsilon) horizon,
        ∀ atom, ((eventMap atom).1 : ℝ) =
          match candidateCollisionAtomEquivEventIndex parameters hL m hcap₁ hcap₂ atom with
          | Sum.inl index => toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V
              (toyPolygonPairFirst m index.1.1 index.1.2)
              (toyPolygonPairSecond m index.1.1 index.1.2)
          | Sum.inr _ => tStar := by
  obtain ⟨eta, heta, hmaps⟩ :=
    toySeparatedPolygonTrajectory_collision_occurrence_equiv m hm tau htau
  refine ⟨eta, heta, ?_⟩
  intro u hu epsilon hepsilon
  obtain ⟨eventMap, hcoreTime, htailTime⟩ := hmaps u hu epsilon hepsilon
  refine ⟨(candidateCollisionAtomEquivEventIndex parameters hL m hcap₁ hcap₂).trans eventMap, ?_⟩
  intro atom
  change ((eventMap (candidateCollisionAtomEquivEventIndex parameters hL m hcap₁ hcap₂ atom)).1 : ℝ) = _
  cases heq : candidateCollisionAtomEquivEventIndex parameters hL m hcap₁ hcap₂ atom with
  | inl index => exact hcoreTime index
  | inr current => cases current; exact htailTime

end ToyPathSequence

end

end Boltzmann.Molecule
