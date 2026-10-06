module

public import Boltzmann.Molecule.Cutting.ToySortedVelocityCriterion
public import Boltzmann.Molecule.Cutting.ToySortedEventSwap
public import Boltzmann.Molecule.Cutting.ToySortedContact
public import Boltzmann.Molecule.Cutting.ToySortedDiscontinuities
public import Boltzmann.Molecule.Cutting.ToySortedFreeFlight
public import Boltzmann.Molecule.TopologicalReduction

/-!
# Original collisions and local admissibility of the sorted trajectory

At a sole equal-position pair, the actual incoming and outgoing permutations
exchange precisely the original labels of that pair. The established limit
criterion therefore gives exactly two velocity discontinuities. The original
strict contact and elastic exchange law identify the joint outgoing phase
limit, proving the original `CollisionAtPair` predicate.

Local admissibility follows when each actual scalar crossing in the specified
time set has a unique unordered original pair. This simplicity premise is
explicit and must still be proved for a particular perturbed polygon family.
No collision, trajectory-existence or reduction conclusion is an assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- A simple scalar event changes exactly the two original physical ranks
occupied by its original labels. -/
theorem toySortedRodTrajectory_exactlyDiscontinuousPairAt {d N : ℕ}
    (direction : Velocity d) (hdirection : direction ≠ 0)
    (epsilon : ℝ) (X V : Fin N → ℝ) (hV : Function.Injective V)
    (time : ℝ≥0) (first second : Fin N) (hne : first ≠ second)
    (hposition : X first + (time : ℝ) * V first = X second + (time : ℝ) * V second)
    (hunique : ∀ a b : Fin N, a ≠ b → X a + (time : ℝ) * V a = X b + (time : ℝ) * V b →
      (a = first ∧ b = second) ∨ (a = second ∧ b = first)) :
    let incoming := toyGhostLabelPermutation X V (time : ℝ)
    ExactlyDiscontinuousPairAt (toySortedRodTrajectory direction epsilon X V) time
      (incoming.symm first) (incoming.symm second) := by
  let incoming := toyGhostLabelPermutation X V (time : ℝ)
  have hswap := toyGhostLabelPermutation_event_swap X V hV (time : ℝ)
    first second hposition hunique
  have hiff (rank : Fin N) :
      VelocityDiscontinuousAt (toySortedRodTrajectory direction epsilon X V) rank time ↔
        rank = incoming.symm first ∨ rank = incoming.symm second := by
    rw [toySortedRodTrajectory_velocity_discontinuous_iff direction hdirection epsilon X V hV,
      hswap]
    simp only [Equiv.trans_apply, Equiv.swap_apply_ne_self_iff,
      Equiv.apply_eq_iff_eq_symm_apply, incoming]
    exact ⟨fun h => h.2, fun h => ⟨hne, h⟩⟩
  exact ⟨incoming.symm.injective.ne hne, (hiff _).mpr (Or.inl rfl),
    (hiff _).mpr (Or.inr rfl), hiff⟩

/-- A simple original-pair crossing is an actual collision of its adjacent
physical ranks with the original oriented normal and joint elastic right limit. -/
theorem toySortedRodTrajectory_collisionAtPair_of_simple {d N : ℕ}
    (direction : Velocity d) (hunit : ‖direction‖ = 1)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (X V : Fin N → ℝ)
    (hV : Function.Injective V) (time : ℝ≥0) (first second : Fin N)
    (hposition : X first + (time : ℝ) * V first = X second + (time : ℝ) * V second)
    (hvelocity : V second < V first)
    (hunique : ∀ a b : Fin N, a ≠ b → X a + (time : ℝ) * V a = X b + (time : ℝ) * V b →
      (a = first ∧ b = second) ∨ (a = second ∧ b = first)) :
    let incoming := toyGhostLabelPermutation X V (time : ℝ)
    CollisionAtPair epsilon (toySortedRodTrajectory direction epsilon X V) time
      (incoming.symm first) (incoming.symm second) (-direction) := by
  let incoming := toyGhostLabelPermutation X V (time : ℝ)
  let r := incoming.symm first
  let s := incoming.symm second
  let trajectory := toySortedRodTrajectory direction epsilon X V
  have hne : first ≠ second := fun h => hvelocity.ne' (congrArg V h)
  have hdirection : direction ≠ 0 := by intro h; simp [h] at hunit
  obtain ⟨hrs, hadj⟩ := toyGhostLabelPermutation_event_pair_adjacent X V (time : ℝ)
    first second hposition hvelocity hunique
  have hcontact : dist (trajectoryPosition trajectory r time)
      (trajectoryPosition trajectory s time) = epsilon := by
    apply (toySortedRodTrajectory_contact_iff direction hunit epsilon hepsilon X V time r s hrs).mpr
    refine ⟨hadj, ?_⟩
    simpa only [r, s, incoming, Equiv.apply_symm_apply] using hposition
  have hprec := (toySortedRodTrajectory_precollisional_of_contact direction hunit epsilon hepsilon
    X V hV time r s hrs hcontact).1
  have hjump := toySortedRodTrajectory_exactlyDiscontinuousPairAt direction hdirection epsilon X V hV
    time first second hne hposition hunique
  have hout := toySortedRodTrajectory_hasOutgoingPhasePairAt direction epsilon X V hV r s time
  have hswap := toyGhostLabelPermutation_event_swap X V hV (time : ℝ)
    first second hposition hunique
  dsimp only at hout
  rw [hswap] at hout
  simp only [Equiv.trans_apply, r, s, incoming, Equiv.apply_symm_apply,
    Equiv.swap_apply_left, Equiv.swap_apply_right] at hout
  have hvr : Boltzmann.velocity (trajectory time r) = V first • direction := by
    simp only [trajectory, r, incoming, toySortedRodTrajectory, Equiv.apply_symm_apply,
      Boltzmann.velocity]
  have hvs : Boltzmann.velocity (trajectory time s) = V second • direction := by
    simp only [trajectory, s, incoming, toySortedRodTrajectory, Equiv.apply_symm_apply,
      Boltzmann.velocity]
  have hserial := toy_definition73_rod_crossing_serial direction hunit epsilon hepsilon
    0 0 0 (V first) (V second) 0 (by simp)
  dsimp only at hserial
  have hcoef : collisionCoefficient (V first • direction) (V second • direction)
      (-direction) = V second - V first := by
    simpa only [hserial.1] using hserial.2.1
  have hfirst : postVelocity (V first • direction) (V second • direction) (-direction) =
      V second • direction := by
    rw [postVelocity, hcoef]
    module
  have hsecond : postPartnerVelocity (V first • direction) (V second • direction) (-direction) =
      V first • direction := by
    rw [postPartnerVelocity, hcoef]
    module
  have hmap : phaseCollisionMap (trajectory time r) (trajectory time s) (-direction) =
      ((trajectoryPosition trajectory r time, V second • direction),
        (trajectoryPosition trajectory s time, V first • direction)) := by
    unfold phaseCollisionMap
    rw [hvr, hvs, hfirst, hsecond]
    rfl
  refine ⟨⟨hrs.ne, hprec⟩, hjump, ?_⟩
  rw [hmap]
  exact hout

/-- On a time set where every scalar event has one unordered original pair,
the concrete sorted path satisfies the original localized admissibility.
Simplicity is a property of the supplied original affine coordinates. -/
theorem toySortedRodTrajectory_admissibleOn_of_simple {d N : ℕ}
    (direction : Velocity d) (hunit : ‖direction‖ = 1)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (X V : Fin N → ℝ)
    (hV : Function.Injective V) (times : Set ℝ≥0)
    (hsimple : ∀ time ∈ times, ∀ first second : Fin N, first ≠ second →
      X first + (time : ℝ) * V first = X second + (time : ℝ) * V second →
      ∀ a b : Fin N, a ≠ b → X a + (time : ℝ) * V a = X b + (time : ℝ) * V b →
        (a = first ∧ b = second) ∨ (a = second ∧ b = first)) :
    AdmissibleTrajectoryOn epsilon (toySortedRodTrajectory direction epsilon X V) times := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro rank
    obtain ⟨breaks, hdiscrete, hflight⟩ :=
      toySortedRodTrajectory_piecewiseAffine direction epsilon X V hV rank
    exact ⟨breaks, hdiscrete.mono Set.inter_subset_left, fun a b _ _ hab hdis =>
      hflight a b hab hdis⟩
  · intro rank
    exact (toySortedRodTrajectory_position_continuous direction epsilon X V rank).continuousOn
  · intro rank time _
    exact (toySortedRodTrajectory_velocity_leftContinuous direction epsilon X V hV rank time).mono
      Set.inter_subset_right
  · exact (toySortedRodTrajectory_discontinuityTimes_finite direction epsilon X V hV).isDiscrete.mono
      Set.inter_subset_left
  · intro time htime hdiscontinuous
    have hcross := toySortedRodTrajectory_discontinuityTimes_subset direction epsilon X V hV
      hdiscontinuous
    obtain ⟨first, second, horder, hposition⟩ :=
      (mem_toyAffineCrossingTimes_iff X V hV (time : ℝ)).mp hcross
    have hvelocity : V first ≠ V second := fun h => horder.ne (hV h)
    rcases lt_or_gt_of_ne hvelocity with hlt | hgt
    · exact ⟨_, _, _, toySortedRodTrajectory_collisionAtPair_of_simple direction hunit epsilon
        hepsilon X V hV time second first hposition.symm hlt
        (hsimple time htime second first horder.ne.symm hposition.symm)⟩
    · exact ⟨_, _, _, toySortedRodTrajectory_collisionAtPair_of_simple direction hunit epsilon
        hepsilon X V hV time first second hposition hgt
        (hsimple time htime first second horder.ne hposition)⟩

end
end Boltzmann.Molecule
