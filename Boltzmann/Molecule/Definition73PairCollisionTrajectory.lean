module

public import Boltzmann.Molecule.Definition73OneCollisionTrajectory

/-!
# One genuine collision at two specified labels of an arbitrary configuration

Locked source: arXiv:2408.07818v3, Definition 3.7 and equations (1.2)--(1.3),
printed pages 4 and 27, with the affine contact construction used in
Proposition 7.5, printed pages 66--67. The selected pair is the existing
literal two-particle collision trajectory, with its original ordered input
phases and serial output. Every other labeled particle freely propagates
its own initial phase. The event value is incoming, including at time zero.

The selected-pair and bystander reader equations are exact representation
bridges for every nonnegative query time. Strict incoming radius contact
and positive diameter derive the actual ordered collision: the two selected
velocities really jump, all other velocities are constant, and the original
joint outgoing right germ and contact normal are retained. No pairwise
nonoverlap or extra collision-exclusion assumption is introduced.

Global admissibility, maximal pieces, a prescribed governing gate, repeated
collision splicing and physical-indicator identification are not claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {d N : ℕ}

/-- Put the actual two-particle C trajectory at the two selected labels;
every remaining label has its literal uninterrupted free-flight orbit. -/
def definition73PairCollisionTrajectory (epsilon : ℝ) (initial : Configuration d N)
    (first second : Fin N) (time : ℝ≥0) : RawTrajectory d N :=
  fun query particle ↦
    if particle = first then
      definition73OneCollisionTrajectory epsilon (initial first, initial second) time query 0
    else if particle = second then
      definition73OneCollisionTrajectory epsilon (initial first, initial second) time query 1
    else
      Kinetic.freeTransport (query : ℝ) (initial particle)

/-- The first selected label reads exactly coordinate zero of the original
two-particle trajectory at every query time. -/
theorem definition73PairCollisionTrajectory_first
    (epsilon : ℝ) (initial : Configuration d N) (first second : Fin N)
    (time query : ℝ≥0) :
    definition73PairCollisionTrajectory epsilon initial first second time query first =
      definition73OneCollisionTrajectory epsilon (initial first, initial second) time query 0 := by
  simp only [definition73PairCollisionTrajectory, ite_true]

/-- Distinctness of the selected labels gives the exact second coordinate,
with no supplied phase alignment or collision witness. -/
theorem definition73PairCollisionTrajectory_second
    (epsilon : ℝ) (initial : Configuration d N) (first second : Fin N)
    (hdistinct : first ≠ second) (time query : ℝ≥0) :
    definition73PairCollisionTrajectory epsilon initial first second time query second =
      definition73OneCollisionTrajectory epsilon (initial first, initial second) time query 1 := by
  simp only [definition73PairCollisionTrajectory, ite_eq_right hdistinct.symm, ite_true]

/-- Each actual bystander keeps its own initial phase and free-flight slope. -/
theorem definition73PairCollisionTrajectory_of_ne
    (epsilon : ℝ) (initial : Configuration d N) (first second : Fin N)
    (time query : ℝ≥0) (particle : Fin N)
    (hfirst : particle ≠ first) (hsecond : particle ≠ second) :
    definition73PairCollisionTrajectory epsilon initial first second time query particle =
      Kinetic.freeTransport (query : ℝ) (initial particle) := by
  simp only [definition73PairCollisionTrajectory, ite_eq_right hfirst, ite_eq_right hsecond]

/-- The complete initial configuration is retained, even for a zero-time
collision whose path value is incoming. -/
theorem definition73PairCollisionTrajectory_zero
    (epsilon : ℝ) (initial : Configuration d N) (first second : Fin N)
    (time : ℝ≥0) :
    definition73PairCollisionTrajectory epsilon initial first second time 0 = initial := by
  funext particle
  by_cases hfirst : particle = first
  · subst particle
    simp [definition73PairCollisionTrajectory, definition73OneCollisionTrajectory]
  · by_cases hsecond : particle = second
    · subst particle
      simp [definition73PairCollisionTrajectory, definition73OneCollisionTrajectory, hfirst]
    · simp [definition73PairCollisionTrajectory, hfirst, hsecond]

/-- Every actual position is continuous: the selected positions use the
proved C serial-output splice and bystanders follow continuous free flight. -/
theorem continuous_trajectoryPosition_definition73PairCollisionTrajectory
    (epsilon : ℝ) (initial : Configuration d N) (first second : Fin N)
    (time : ℝ≥0) (particle : Fin N) :
    Continuous (trajectoryPosition
      (definition73PairCollisionTrajectory epsilon initial first second time) particle) := by
  by_cases hfirst : particle = first
  · subst particle
    change Continuous (fun query : ℝ≥0 ↦
      (definition73PairCollisionTrajectory epsilon initial first second time query first).1)
    simp_rw [definition73PairCollisionTrajectory_first]
    exact continuous_trajectoryPosition_definition73OneCollisionTrajectory
      epsilon (initial first, initial second) time 0
  · by_cases hsecond : particle = second
    · subst particle
      change Continuous (fun query : ℝ≥0 ↦
        (definition73PairCollisionTrajectory epsilon initial first second time query second).1)
      simp_rw [definition73PairCollisionTrajectory_second epsilon initial first second (Ne.symm hfirst)]
      exact continuous_trajectoryPosition_definition73OneCollisionTrajectory
        epsilon (initial first, initial second) time 1
    · change Continuous (fun query : ℝ≥0 ↦
        (definition73PairCollisionTrajectory epsilon initial first second time query particle).1)
      simp only [definition73PairCollisionTrajectory, ite_eq_right hfirst, ite_eq_right hsecond,
        Kinetic.freeTransport]
      fun_prop

/-- Strict affine contact constructs the genuine collision at the selected
ordered pair. Exactly those two velocities are discontinuous, regardless of
the other particles' positions or incidental geometric contacts. -/
theorem collisionAtPair_definition73PairCollisionTrajectory
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (initial : Configuration d N)
    (first second : Fin N) (hdistinct : first ≠ second) (time : ℝ≥0)
    (hstrict : (time : ℝ) ∈ definition73IncomingTimes
      ((initial first).1 - (initial second).1) ((initial first).2 - (initial second).2))
    (hradius : ‖(initial first).1 - (initial second).1 +
      (time : ℝ) • ((initial first).2 - (initial second).2)‖ = epsilon) :
    CollisionAtPair epsilon
      (definition73PairCollisionTrajectory epsilon initial first second time)
      time first second
      (definition73ContactNormal epsilon ((time : ℝ), (initial first, initial second))) := by
  let gamma := definition73PairCollisionTrajectory epsilon initial first second time
  let pair := definition73OneCollisionTrajectory epsilon (initial first, initial second) time
  have hpair := collisionAtPair_definition73OneCollisionTrajectory
    hepsilon (initial first, initial second) time hstrict hradius
  have hfirst (query : ℝ≥0) : gamma query first = pair query 0 :=
    definition73PairCollisionTrajectory_first epsilon initial first second time query
  have hsecond (query : ℝ≥0) : gamma query second = pair query 1 :=
    definition73PairCollisionTrajectory_second epsilon initial first second hdistinct time query
  have hfirstJump : VelocityDiscontinuousAt gamma first time := by
    change ¬ ContinuousAt (fun query : ℝ≥0 ↦ (gamma query first).2) time
    simp_rw [hfirst]
    exact hpair.discontinuities.first
  have hsecondJump : VelocityDiscontinuousAt gamma second time := by
    change ¬ ContinuousAt (fun query : ℝ≥0 ↦ (gamma query second).2) time
    simp_rw [hsecond]
    exact hpair.discontinuities.second
  refine
    { precollisional := ?_
      discontinuities :=
        { distinct := hdistinct
          first := hfirstJump
          second := hsecondJump
          only := ?_ }
      outgoing := ?_ }
  · refine ⟨hdistinct, ?_⟩
    change PrecollisionalAtNormal epsilon (gamma time first) (gamma time second) _
    rw [hfirst, hsecond]
    exact hpair.precollisional.2
  · intro particle
    constructor
    · intro hdiscontinuous
      by_cases hfirstLabel : particle = first
      · exact Or.inl hfirstLabel
      · by_cases hsecondLabel : particle = second
        · exact Or.inr hsecondLabel
        · have hvelocity : trajectoryVelocity gamma particle =
              fun _ : ℝ≥0 ↦ (initial particle).2 := by
            funext query
            change (gamma query particle).2 = (initial particle).2
            rw [show gamma query particle = Kinetic.freeTransport (query : ℝ)
              (initial particle) from definition73PairCollisionTrajectory_of_ne
                epsilon initial first second time query particle hfirstLabel hsecondLabel]
            rfl
          apply False.elim
          apply hdiscontinuous
          change ContinuousAt (trajectoryVelocity gamma particle) time
          rw [hvelocity]
          exact continuousAt_const
    · rintro (rfl | rfl)
      · exact hfirstJump
      · exact hsecondJump
  · change HasOutgoingPhasePairAt gamma first second time
      (phaseCollisionMap (gamma time first) (gamma time second)
        (definition73ContactNormal epsilon ((time : ℝ), (initial first, initial second))))
    unfold HasOutgoingPhasePairAt
    simp_rw [hfirst, hsecond]
    exact hpair.outgoing

end

end Boltzmann.Molecule
