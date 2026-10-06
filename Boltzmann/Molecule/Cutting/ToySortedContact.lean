module

public import Boltzmann.Molecule.Cutting.ToySortedRods
public import Boltzmann.Molecule.Cutting.ToyAffineCrossing
public import Boltzmann.Molecule.Cutting.ToyCollisionRodSwap

/-!
# Original contact conditions for the constructed sorted trajectory

Every contact of distinct physical ranks is incoming in the paper's
oriented normal convention. Its coefficient is strictly negative when the
original ghost velocities are distinct. Outside the complete original-pair
crossing set there are no physical contacts. These are contact statements;
an outgoing limit and a velocity jump are still needed for `CollisionAt`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- A contact in increasing physical-rank order is an original strict
incoming contact with normal minus the fixed unit direction. -/
theorem toySortedRodTrajectory_precollisional_of_contact {d N : ℕ}
    (direction : Velocity d) (hunit : ‖direction‖ = 1)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (X V : Fin N → ℝ)
    (hV : Function.Injective V) (t : ℝ≥0) (first second : Fin N)
    (horder : first < second)
    (hcontact : dist
      (trajectoryPosition (toySortedRodTrajectory direction epsilon X V) first t)
      (trajectoryPosition (toySortedRodTrajectory direction epsilon X V) second t) = epsilon) :
    PrecollisionalAtNormal epsilon
        (toySortedRodTrajectory direction epsilon X V t first)
        (toySortedRodTrajectory direction epsilon X V t second) (-direction) ∧
      collisionCoefficient
        (trajectoryVelocity (toySortedRodTrajectory direction epsilon X V) first t)
        (trajectoryVelocity (toySortedRodTrajectory direction epsilon X V) second t)
        (-direction) < 0 := by
  obtain ⟨hadj, heq⟩ := (toySortedRodTrajectory_contact_iff direction hunit epsilon hepsilon
    X V t first second horder).mp hcontact
  have hspeed := toyGhostLabelPermutation_incoming_velocity X V hV (t : ℝ)
    first second horder heq
  let i := toyGhostLabelPermutation X V (t : ℝ) first
  let j := toyGhostLabelPermutation X V (t : ℝ) second
  have hserial := toy_definition73_rod_crossing_serial direction hunit epsilon hepsilon
    (first.val : ℝ) 0 0 (V i) (V j) 0 (by simp)
  dsimp only at hserial
  have hcoefficient : collisionCoefficient (V i • direction) (V j • direction)
      (-direction) = V j - V i := by
    simpa only [hserial.1] using hserial.2.1
  have hstrict : collisionCoefficient
      (trajectoryVelocity (toySortedRodTrajectory direction epsilon X V) first t)
      (trajectoryVelocity (toySortedRodTrajectory direction epsilon X V) second t)
      (-direction) < 0 := by
    change collisionCoefficient (V i • direction) (V j • direction) (-direction) < 0
    rw [hcoefficient]
    exact sub_neg.mpr hspeed
  refine ⟨⟨⟨?_, by simpa using hunit⟩, hstrict.le⟩, hstrict⟩
  change ((X i + (t : ℝ) * V i) + (first.val : ℝ) * epsilon) • direction -
      ((X j + (t : ℝ) * V j) + (second.val : ℝ) * epsilon) • direction =
    epsilon • (-direction)
  have hadjreal : (second.val : ℝ) = (first.val : ℝ) + 1 := by exact_mod_cast hadj
  rw [← sub_smul, smul_neg, ← neg_smul]
  congr 1
  dsimp only [i, j]
  nlinarith [heq]

/-- No original physical pair is in contact outside the complete finite
set of scalar crossings of the original ghost labels. -/
theorem toySortedRodTrajectory_no_contact_outside_crossings {d N : ℕ}
    (direction : Velocity d) (hunit : ‖direction‖ = 1)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (X V : Fin N → ℝ)
    (hV : Function.Injective V) (t : ℝ≥0) (ht : (t : ℝ) ∉ toyAffineCrossingTimes X V)
    (first second : Fin N) (hne : first ≠ second) :
    dist (trajectoryPosition (toySortedRodTrajectory direction epsilon X V) first t)
      (trajectoryPosition (toySortedRodTrajectory direction epsilon X V) second t) ≠ epsilon := by
  have hcoords := toyAffine_coordinates_injective_of_not_mem X V hV (t : ℝ) ht
  have forward (r s : Fin N) (hrs : r < s) :
      dist (trajectoryPosition (toySortedRodTrajectory direction epsilon X V) r t)
        (trajectoryPosition (toySortedRodTrajectory direction epsilon X V) s t) ≠ epsilon := by
    intro hc
    have heq := ((toySortedRodTrajectory_contact_iff direction hunit epsilon hepsilon
      X V t r s hrs).mp hc).2
    exact hrs.ne ((toyGhostLabelPermutation X V (t : ℝ)).injective (hcoords heq))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact forward first second hlt
  · simpa only [dist_comm] using forward second first hgt

end
end Boltzmann.Molecule
