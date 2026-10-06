module

public import Boltzmann.Molecule.Definition73LocalVectorDelta
public import Boltzmann.Molecule.Definition73RadialContactMeasure
public import Boltzmann.HardSphere.Trajectory
public import Mathlib.Topology.Order.DenselyOrdered

/-!
# A genuine one-collision trajectory from the literal affine contact data

Locked source: arXiv:2408.07818v3, Definition 3.7(1)--(2), equations
(1.2)--(1.3), and Proposition 7.5, equation (7.15)(i)--(iv), printed
pages 27 and 66--67. The incoming virtual phases and the actual C serial
output define a two-particle trajectory by free transport on the two
sides of the given event. The path value at the event is incoming.

Positive diameter and the literal strict incoming radius equation prove
an actual `CollisionAtPair`: contact, a unit normal, both genuine velocity
discontinuities, exactly two participating labels, and the joint outgoing
right limit are all derived. None is supplied as a phase-alignment,
admissibility, jump, or right-limit hypothesis. The event may be time zero;
its outgoing right filter on nonnegative time remains nontrivial.

Positions are continuous and velocities are continuous away from the one
event for every real diameter and incoming datum. No global admissibility,
topological reduction, prescribed governing gate, physical indicator,
multi-event gluing, or exceptional-set theorem is claimed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical Filter Set Boltzmann.HardSphere
open scoped NNReal Topology InnerProductSpace

noncomputable section

/-- Free transport of the actual ordered incoming and C serial-output
phases, with the incoming value retained at the event time. -/
def definition73OneCollisionTrajectory {d : ℕ} (epsilon : ℝ)
    (incoming : PhasePoint d × PhasePoint d) (time : ℝ≥0) : RawTrajectory d 2 :=
  fun s particle ↦
    if s ≤ time then
      Kinetic.freeTransport (s : ℝ) (if particle = 0 then incoming.1 else incoming.2)
    else
      let outgoing := definition73SerialOutput .C epsilon ((time : ℝ), incoming)
      Kinetic.freeTransport (s : ℝ) (if particle = 0 then outgoing.1 else outgoing.2)

/-- The literal C position residuals make both positions continuous across
the splice, without a contact or sign assumption. -/
theorem continuous_trajectoryPosition_definition73OneCollisionTrajectory
    {d : ℕ} (epsilon : ℝ) (incoming : PhasePoint d × PhasePoint d)
    (time : ℝ≥0) (particle : Fin 2) :
    Continuous (trajectoryPosition
      (definition73OneCollisionTrajectory epsilon incoming time) particle) := by
  let outgoing := definition73SerialOutput .C epsilon ((time : ℝ), incoming)
  let before := if particle = 0 then incoming.1 else incoming.2
  let after := if particle = 0 then outgoing.1 else outgoing.2
  have hgeometry := definition73SerialOutput_collision_geometry
    epsilon ((time : ℝ), incoming)
  have hjoin : (Kinetic.freeTransport (time : ℝ) before).1 =
      (Kinetic.freeTransport (time : ℝ) after).1 := by
    by_cases hparticle : particle = 0
    · simpa only [before, after, hparticle, ite_true, outgoing] using
        (congrArg Prod.fst hgeometry.1).symm
    · simpa only [before, after, hparticle, ite_false, outgoing] using
        (congrArg Prod.fst hgeometry.2).symm
  have hposition : trajectoryPosition
      (definition73OneCollisionTrajectory epsilon incoming time) particle =
      fun s : ℝ≥0 ↦ if s ≤ time then (Kinetic.freeTransport (s : ℝ) before).1
        else (Kinetic.freeTransport (s : ℝ) after).1 := by
    funext s
    by_cases hs : s ≤ time <;>
      simp [trajectoryPosition, definition73OneCollisionTrajectory,
        Boltzmann.position, hs, before, after, outgoing]
  rw [hposition]
  have hbefore : Continuous (fun s : ℝ≥0 ↦
      (Kinetic.freeTransport (s : ℝ) before).1) := by
    unfold Kinetic.freeTransport
    fun_prop
  have hafter : Continuous (fun s : ℝ≥0 ↦
      (Kinetic.freeTransport (s : ℝ) after).1) := by
    unfold Kinetic.freeTransport
    fun_prop
  exact hbefore.if_le hafter continuous_id continuous_const (by
    intro s hs
    subst s
    exact hjoin)

/-- Away from the literal event, each velocity is locally constant. This
does not assume the contact equation or infer regularity from support. -/
theorem velocityContinuousAt_definition73OneCollisionTrajectory_of_ne
    {d : ℕ} (epsilon : ℝ) (incoming : PhasePoint d × PhasePoint d)
    (time : ℝ≥0) (particle : Fin 2) {s : ℝ≥0} (hs : s ≠ time) :
    VelocityContinuousAt (definition73OneCollisionTrajectory epsilon incoming time)
      particle s := by
  rcases lt_or_gt_of_ne hs with hbefore | hafter
  · apply (continuousAt_const : ContinuousAt
      (fun _ : ℝ≥0 ↦ (if particle = 0 then incoming.1 else incoming.2).2) s).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hbefore] with r hr
    change r < time at hr
    simp [trajectoryVelocity, definition73OneCollisionTrajectory,
      Boltzmann.velocity, Kinetic.freeTransport, hr.le]
  · let outgoing := definition73SerialOutput .C epsilon ((time : ℝ), incoming)
    apply (continuousAt_const : ContinuousAt
      (fun _ : ℝ≥0 ↦ (if particle = 0 then outgoing.1 else outgoing.2).2) s).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hafter] with r hr
    change time < r at hr
    simp [trajectoryVelocity, definition73OneCollisionTrajectory,
      Boltzmann.velocity, Kinetic.freeTransport, not_le_of_gt hr, outgoing]

/-- Strict affine incoming contact constructs the genuine ordered physical
collision of the explicit trajectory. Both velocity jumps and the outgoing
right limit are proved from its formula, including when the time is zero. -/
theorem collisionAtPair_definition73OneCollisionTrajectory
    {d : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (incoming : PhasePoint d × PhasePoint d) (time : ℝ≥0)
    (hstrict : (time : ℝ) ∈ definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2))
    (hradius : ‖incoming.1.1 - incoming.2.1 +
      (time : ℝ) • (incoming.1.2 - incoming.2.2)‖ = epsilon) :
    CollisionAtPair epsilon (definition73OneCollisionTrajectory epsilon incoming time)
      time 0 1 (definition73ContactNormal epsilon ((time : ℝ), incoming)) := by
  let gamma := definition73OneCollisionTrajectory epsilon incoming time
  let outgoing := definition73SerialOutput .C epsilon ((time : ℝ), incoming)
  let omega := definition73ContactNormal epsilon ((time : ℝ), incoming)
  have hnormal : ‖omega‖ = 1 :=
    norm_definition73ContactNormal hepsilon ((time : ℝ), incoming) hradius
  have hnormal_ne : omega ≠ 0 := by
    intro hzero
    simp only [hzero, norm_zero, zero_ne_one] at hnormal
  have hcoefficient : collisionCoefficient incoming.1.2 incoming.2.2 omega < 0 := by
    change ⟪incoming.1.2 - incoming.2.2,
      epsilon⁻¹ • (incoming.1.1 - incoming.2.1 +
        (time : ℝ) • (incoming.1.2 - incoming.2.2))⟫_ℝ < 0
    rw [real_inner_smul_right]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hepsilon) hstrict
  have hfirst : gamma time 0 = Kinetic.freeTransport (time : ℝ) incoming.1 := by
    simp [gamma, definition73OneCollisionTrajectory]
  have hsecond : gamma time 1 = Kinetic.freeTransport (time : ℝ) incoming.2 := by
    simp [gamma, definition73OneCollisionTrajectory]
  have hcontact : PrecollisionalAtNormal epsilon (gamma time 0) (gamma time 1) omega := by
    rw [hfirst, hsecond]
    refine ⟨⟨?_, hnormal⟩, hcoefficient.le⟩
    change (incoming.1.1 + (time : ℝ) • incoming.1.2) -
        (incoming.2.1 + (time : ℝ) • incoming.2.2) = epsilon • omega
    dsimp only [omega, definition73ContactNormal]
    rw [smul_smul, mul_inv_cancel₀ hepsilon.ne', one_smul]
    module
  have houtgoing : Tendsto (fun s : ℝ≥0 ↦ (gamma s 0, gamma s 1))
      (𝓝[Ioi time] time)
      (𝓝 (Kinetic.freeTransport (time : ℝ) outgoing.1,
        Kinetic.freeTransport (time : ℝ) outgoing.2)) := by
    have hcontinuous : Continuous (fun s : ℝ≥0 ↦
        (Kinetic.freeTransport (s : ℝ) outgoing.1,
          Kinetic.freeTransport (s : ℝ) outgoing.2)) := by
      unfold Kinetic.freeTransport
      fun_prop
    apply hcontinuous.continuousAt.continuousWithinAt.tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    change time < s at hs
    simp [gamma, definition73OneCollisionTrajectory, not_le_of_gt hs, outgoing]
  have hfirstRight : Tendsto (trajectoryVelocity gamma 0) (𝓝[Ioi time] time)
      (𝓝 outgoing.1.2) := by
    exact (continuous_snd.comp continuous_fst).continuousAt.tendsto.comp houtgoing
  have hsecondRight : Tendsto (trajectoryVelocity gamma 1) (𝓝[Ioi time] time)
      (𝓝 outgoing.2.2) := by
    exact (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp houtgoing
  have hfirstJump : VelocityDiscontinuousAt gamma 0 time := by
    intro hcontinuous
    have heq := tendsto_nhds_unique hcontinuous.continuousWithinAt.tendsto hfirstRight
    change Boltzmann.velocity (gamma time 0) = outgoing.1.2 at heq
    rw [hfirst] at heq
    change incoming.1.2 = postVelocity incoming.1.2 incoming.2.2 omega at heq
    have hzero : collisionCoefficient incoming.1.2 incoming.2.2 omega • omega = 0 :=
      sub_eq_self.mp heq.symm
    simp only [smul_eq_zero, hcoefficient.ne, hnormal_ne, or_self] at hzero
  have hsecondJump : VelocityDiscontinuousAt gamma 1 time := by
    intro hcontinuous
    have heq := tendsto_nhds_unique hcontinuous.continuousWithinAt.tendsto hsecondRight
    change Boltzmann.velocity (gamma time 1) = outgoing.2.2 at heq
    rw [hsecond] at heq
    change incoming.2.2 = postPartnerVelocity incoming.1.2 incoming.2.2 omega at heq
    have hzero : collisionCoefficient incoming.1.2 incoming.2.2 omega • omega = 0 := by
      have hsub := congrArg (fun v : Velocity d ↦ v - incoming.2.2) heq.symm
      simpa only [postPartnerVelocity, add_sub_cancel_left, sub_self] using hsub
    simp only [smul_eq_zero, hcoefficient.ne, hnormal_ne, or_self] at hzero
  have hgeometry := definition73SerialOutput_collision_geometry
    epsilon ((time : ℝ), incoming)
  have hphysicalOutput :
      (Kinetic.freeTransport (time : ℝ) outgoing.1,
        Kinetic.freeTransport (time : ℝ) outgoing.2) =
      phaseCollisionMap (gamma time 0) (gamma time 1) omega := by
    rw [hfirst, hsecond]
    exact Prod.ext hgeometry.1 hgeometry.2
  refine
    { precollisional := ⟨by decide, hcontact⟩
      discontinuities :=
        { distinct := by decide
          first := hfirstJump
          second := hsecondJump
          only := ?_ }
      outgoing := ?_ }
  · intro particle
    fin_cases particle
    · exact iff_of_true hfirstJump (Or.inl rfl)
    · exact iff_of_true hsecondJump (Or.inr rfl)
  · rw [← hphysicalOutput]
    exact houtgoing

end

end Boltzmann.Molecule
