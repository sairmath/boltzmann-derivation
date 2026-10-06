module

public import Boltzmann.Molecule.Definition73OneCollisionFullReduction

/-!
# An inhabited full single-collision example from explicit head-on data

The actual collision and associated-reduction definitions follow locked
arXiv:2408.07818v3, Definitions 3.7--3.8 and 3.12, printed pages 27--29.
An explicit coordinate unit vector supplies contact data in every paper
dimension. At the requested collision time, the relative position is
`epsilon` times that vector and the incoming scalar is `-epsilon`.

The full reduction is the existing concrete construction applied to these
proved identities. No contact, velocity-jump, phase-alignment or reduction
certificate is assumed. Initial and terminal event times remain allowed.
This is one inhabited example, not a general physical-indicator converse,
prescribed governing flow, history-locality claim or Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

private def headOnAxis {d : ℕ} (hd : 2 ≤ d) : Velocity d :=
  EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)

private theorem norm_headOnAxis {d : ℕ} (hd : 2 ≤ d) :
    ‖headOnAxis hd‖ = 1 := by
  simp [headOnAxis, PiLp.norm_single]

/-- Literal incoming virtual phases for a head-on collision at the supplied
nonnegative time. The second particle is initially stationary at the origin. -/
def definition73HeadOnIncoming {d : ℕ} (hd : 2 ≤ d)
    (epsilon : ℝ) (time : ℝ≥0) : PhasePoint d × PhasePoint d :=
  ((epsilon • headOnAxis hd + (time : ℝ) • headOnAxis hd, -headOnAxis hd), (0, 0))

/-- Positive diameter alone supplies the two exact contact premises of the
actual one-collision trajectory, for every allowed dimension and time. -/
theorem definition73HeadOnIncoming_contact {d : ℕ} (hd : 2 ≤ d)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (time : ℝ≥0) :
    (time : ℝ) ∈ definition73IncomingTimes
      ((definition73HeadOnIncoming hd epsilon time).1.1 -
        (definition73HeadOnIncoming hd epsilon time).2.1)
      ((definition73HeadOnIncoming hd epsilon time).1.2 -
        (definition73HeadOnIncoming hd epsilon time).2.2) ∧
      ‖(definition73HeadOnIncoming hd epsilon time).1.1 -
        (definition73HeadOnIncoming hd epsilon time).2.1 +
        (time : ℝ) • ((definition73HeadOnIncoming hd epsilon time).1.2 -
          (definition73HeadOnIncoming hd epsilon time).2.2)‖ = epsilon := by
  have hseparation :
      (definition73HeadOnIncoming hd epsilon time).1.1 -
        (definition73HeadOnIncoming hd epsilon time).2.1 +
        (time : ℝ) • ((definition73HeadOnIncoming hd epsilon time).1.2 -
          (definition73HeadOnIncoming hd epsilon time).2.2) =
        epsilon • headOnAxis hd := by
    change (epsilon • headOnAxis hd + (time : ℝ) • headOnAxis hd) - 0 +
      (time : ℝ) • (-headOnAxis hd - 0) = epsilon • headOnAxis hd
    simp only [sub_zero, smul_neg, add_neg_cancel_right]
  have hscalar :
      inner ℝ ((definition73HeadOnIncoming hd epsilon time).1.2 -
        (definition73HeadOnIncoming hd epsilon time).2.2)
        ((definition73HeadOnIncoming hd epsilon time).1.1 -
          (definition73HeadOnIncoming hd epsilon time).2.1 +
          (time : ℝ) • ((definition73HeadOnIncoming hd epsilon time).1.2 -
            (definition73HeadOnIncoming hd epsilon time).2.2)) = -epsilon := by
    rw [hseparation]
    change inner ℝ (-headOnAxis hd - 0) (epsilon • headOnAxis hd) = -epsilon
    simp [inner_neg_left, inner_smul_right, norm_headOnAxis]
  constructor
  · change inner ℝ ((definition73HeadOnIncoming hd epsilon time).1.2 -
      (definition73HeadOnIncoming hd epsilon time).2.2)
      ((definition73HeadOnIncoming hd epsilon time).1.1 -
        (definition73HeadOnIncoming hd epsilon time).2.1 +
        (time : ℝ) • ((definition73HeadOnIncoming hd epsilon time).1.2 -
          (definition73HeadOnIncoming hd epsilon time).2.2)) < 0
    rw [hscalar]
    exact neg_neg_of_pos hepsilon
  · rw [hseparation, norm_smul, Real.norm_eq_abs, abs_of_pos hepsilon,
      norm_headOnAxis, mul_one]

/-- A genuinely inhabited full single-C associated reduction with no
contact or certificate premise: all collision geometry is computed above. -/
def definition73HeadOnCollisionFullReduction {d : ℕ} (hd : 2 ≤ d)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (time : ℝ≥0)
    (layer : ℕ) (hlayer : 1 ≤ layer)
    (tau : ℝ≥0) (htau : 0 < tau) (htime : time ≤ tau) :
    AssociatedTopologicalReduction (definition73OneCollisionFullMoleculeData layer) epsilon
      (definition73OneCollisionTrajectory epsilon
        (definition73HeadOnIncoming hd epsilon time) time) tau :=
  definition73OneCollisionFullReduction hepsilon (definition73HeadOnIncoming hd epsilon time)
    time (definition73HeadOnIncoming_contact hd hepsilon time).1
    (definition73HeadOnIncoming_contact hd hepsilon time).2 hd layer hlayer tau htau htime

end

end Boltzmann.Molecule
