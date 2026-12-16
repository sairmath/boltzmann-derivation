module

public import Boltzmann.HardSphere.ModifiedDynamics
public import Boltzmann.HardSphere.CollisionQuotient
public import Boltzmann.Molecule.ActualTwoLineCollisionRestrictedVolume
public import Boltzmann.Molecule.Definition715PhysicalAffineContactBridge

/-!
# The full outgoing state of an actual collision, without a molecule reduction

Locked source: arXiv:2408.07818v3, Definitions 3.7 and 3.15, equation
(1.2), and Appendix A, printed pages 27, 29--30 and 186--188.
A genuine collision's full physical right limit is the EXISTING
two-particle configuration update. The actual pair supplies its joint
right limit; every other particle has continuous velocity by the
exactly-two-discontinuities clause and continuous position by admissibility.

For an explicit full-line affine reader of the incoming physical state,
the actual contact selector chooses exactly the event time. Its literal
all-line update, transported to that time, is the same full outgoing
right limit. The strict radial sign is derived from actual discontinuity,
not assumed. Every complementary particle is retained.

No associated molecule reduction, separation, finite collision count,
chosen history or Alexander hypothesis is used here. The affine reader
is explicit in the representation helper; later interval propagation must
derive it. The incoming path value at the event is never replaced by the
outgoing state, including at time zero.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open Filter Set
open scoped NNReal Topology

noncomputable section

namespace Boltzmann.HardSphere.AdmissibleTrajectory

/-- The full phase path is continuous at a noncollision time: position
continuity and the exact collision/discontinuity law supply both factors. -/
theorem continuousAt_of_not_collisionAt
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (admissible : AdmissibleTrajectory epsilon gamma) {time : ℝ≥0}
    (noCollision : ¬ CollisionAt epsilon gamma time) :
    ContinuousAt gamma time := by
  apply continuousAt_pi.mpr
  intro particle
  have velocityContinuous : VelocityContinuousAt gamma particle time := by
    by_contra discontinuous
    exact noCollision (admissible.collisionLaw ⟨particle, discontinuous⟩)
  simpa only [trajectoryPosition, trajectoryVelocity, Boltzmann.position,
    Boltzmann.velocity, Prod.mk.eta] using
      (admissible.positionContinuous particle).continuousAt.prodMk velocityContinuous

/-- The existing physical configuration update is the genuine FULL right
limit, not just a limit on the two active particles. -/
theorem tendsto_configurationCollisionUpdate_of_collisionAtPair
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (admissible : AdmissibleTrajectory epsilon gamma)
    {time : ℝ≥0} {first second : Fin N} {normal : Velocity d}
    (collision : CollisionAtPair epsilon gamma time first second normal) :
    Tendsto gamma (𝓝[Ioi time] time)
      (𝓝 (configurationCollisionUpdate (gamma time) first second normal)) := by
  apply tendsto_pi_nhds.mpr
  intro particle
  by_cases isSecond : particle = second
  · subst particle
    rw [configurationCollisionUpdate_apply_second]
    exact collision.outgoing.snd_nhds
  · by_cases isFirst : particle = first
    · subst particle
      rw [configurationCollisionUpdate_apply_first _ _ _ _ collision.discontinuities.distinct]
      exact collision.outgoing.fst_nhds
    · rw [configurationCollisionUpdate_apply_other _ _ _ _ _ isFirst isSecond]
      have velocityContinuous : VelocityContinuousAt gamma particle time := by
        by_contra discontinuous
        rcases (collision.discontinuities.only particle).mp discontinuous with equal | equal
        · exact isFirst equal
        · exact isSecond equal
      have positionLimit : Tendsto (trajectoryPosition gamma particle)
          (𝓝[Ioi time] time) (𝓝 (trajectoryPosition gamma particle time)) :=
        (admissible.positionContinuous particle).continuousAt.continuousWithinAt.tendsto
      have velocityLimit : Tendsto (trajectoryVelocity gamma particle)
          (𝓝[Ioi time] time) (𝓝 (trajectoryVelocity gamma particle time)) :=
        velocityContinuous.continuousWithinAt.tendsto
      simpa only [trajectoryPosition, trajectoryVelocity, Boltzmann.position,
        Boltzmann.velocity, Prod.mk.eta] using positionLimit.prodMk_nhds velocityLimit

end Boltzmann.HardSphere.AdmissibleTrajectory

namespace Boltzmann.Molecule

open Boltzmann.HardSphere

/-- An actual incoming affine reader derives the genuine selected time and
the complete outgoing update. There is no associated-reduction premise. -/
theorem actualCollision_selectedTime_and_twoLineUpdate_rightGerm
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    {gamma : RawTrajectory d M.lineCount}
    (admissible : AdmissibleTrajectory epsilon gamma)
    (labels : NormalizedLineLabeling M)
    (phases : Definition73LinePhaseConfiguration d M)
    {time : ℝ≥0} {first second : M.Line} {normal : Velocity d}
    (collision : CollisionAtPair epsilon gamma time (labels first) (labels second) normal)
    (reader : ∀ line, gamma time (labels line) = Kinetic.freeTransport (time : ℝ) (phases line)) :
    (phases first, phases second) ∈ definition73StrictIncomingContactDomain epsilon ∧
      definition73ActualCollisionContactTime epsilon (phases first, phases second) = (time : ℝ) ∧
      Tendsto (fun query => fun line => gamma query (labels line))
        (𝓝[Ioi time] time)
        (𝓝 (fun line => Kinetic.freeTransport (time : ℝ)
          (definition73ActualTwoLineCollisionMap epsilon first second phases line))) := by
  have different : first ≠ second :=
    fun equal => collision.discontinuities.distinct (congrArg labels equal)
  let bridge := Definition715PhysicalAffineContactBridge.ofCollisionAtPair
    (z := (phases first, phases second)) he admissible collision (reader first) (reader second)
  have incoming := bridge.time_mem_definition73IncomingTimes
  have contact := bridge.separationNorm_eq_diameter
  have selected := definition73ActualCollisionContactTime_eq_of_contact
    epsilon (phases first, phases second) incoming contact
  refine ⟨⟨(time : ℝ), incoming, contact⟩, selected, ?_⟩
  have pairOutput :
      (Kinetic.freeTransport (time : ℝ)
          (definition73ActualCollisionMap epsilon (phases first, phases second)).1,
       Kinetic.freeTransport (time : ℝ)
          (definition73ActualCollisionMap epsilon (phases first, phases second)).2) =
        phaseCollisionMap (gamma time (labels first)) (gamma time (labels second)) normal := by
    rw [definition73ActualCollisionMap_eq_serialOutput
      epsilon (phases first, phases second) incoming contact]
    exact bridge.collisionOutput_at_event
  have full := admissible.tendsto_configurationCollisionUpdate_of_collisionAtPair collision
  apply tendsto_pi_nhds.mpr
  intro line
  have limit := (tendsto_pi_nhds.mp full) (labels line)
  by_cases isSecond : line = second
  · subst line
    rw [configurationCollisionUpdate_apply_second] at limit
    change Tendsto _ _ (𝓝 (Kinetic.freeTransport (time : ℝ)
      (Function.update (Function.update phases first
        (definition73ActualCollisionMap epsilon (phases first, phases second)).1)
        second (definition73ActualCollisionMap epsilon (phases first, phases second)).2 second)))
    rw [Function.update_self]
    have component := congrArg Prod.snd pairOutput
    dsimp only at component
    rw [component]
    exact limit
  · by_cases isFirst : line = first
    · subst line
      rw [configurationCollisionUpdate_apply_first _ _ _ _ collision.discontinuities.distinct] at limit
      change Tendsto _ _ (𝓝 (Kinetic.freeTransport (time : ℝ)
        (Function.update (Function.update phases first
          (definition73ActualCollisionMap epsilon (phases first, phases second)).1)
          second (definition73ActualCollisionMap epsilon (phases first, phases second)).2 first)))
      rw [Function.update_of_ne different, Function.update_self]
      have component := congrArg Prod.fst pairOutput
      dsimp only at component
      rw [component]
      exact limit
    · have notFirst : labels line ≠ labels first := fun equal => isFirst (labels.injective equal)
      have notSecond : labels line ≠ labels second := fun equal => isSecond (labels.injective equal)
      rw [configurationCollisionUpdate_apply_other _ _ _ _ _ notFirst notSecond, reader line] at limit
      simpa only [definition73ActualTwoLineCollisionMap,
        Function.update_of_ne isFirst, Function.update_of_ne isSecond] using limit

end Boltzmann.Molecule

end
