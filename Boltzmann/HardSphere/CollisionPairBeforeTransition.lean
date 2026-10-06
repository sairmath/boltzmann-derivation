module

public import Boltzmann.HardSphere.ExtendedPairTransitionTimes
public import Boltzmann.HardSphere.RegularTrajectoryStrictPastCollisionEnumeration
public import Boltzmann.HardSphere.FreeFlightVirtualPhase

/-!
# An actual colliding pair separated strictly before its positive collision

Locked source: arXiv:2408.07818v3, Definitions 3.7 and 4.1, Remark 4.2,
and the COMPLETE proof of Proposition 4.5(6), Appendix A, printed pages
27, 35 and 187--188. The actual finite strict-past collision catalogue
supplies a nonempty collision-free interval ending at the tested collision.
Left continuity identifies the endpoint with its INCOMING affine phase.
The genuine discontinuity forces a strictly negative incoming coefficient;
backwards along that same free flight the pair's distance is strictly
greater than epsilon. Thus its own first separation time is earlier.

This conclusion concerns ONLY the colliding unordered pair. Another,
possibly disjoint pair is not asserted to avoid a transition at this time.
At time zero the own-pair threshold is exactly zero; no negative earlier
time is introduced. Separation persistence is not needed for this stronger
local fact: the attained first-time infimum is bounded by an actual earlier
separation witness. No no-cut-collision assumption, global collision bound,
subcollection-billiard law or BFK estimate is used or concluded.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Filter Set
open scoped NNReal InnerProductSpace Topology

noncomputable section

/-- Local incoming reader proved from the actual interval flight and the
original left-continuous velocity, not a right limit at its upper endpoint. -/
private theorem incoming_reader_on_open_gap
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon} {initial : Configuration d N}
    (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
    {lower terminal : ℝ≥0}
    (gap : CollisionFreeInterval epsilon certificate.trajectory lower terminal)
    (particle : Fin N) {time : ℝ≥0} (inside : time ∈ Ioo lower terminal) :
    certificate.trajectory time particle =
      Kinetic.freeTransport ((time : ℝ) - (terminal : ℝ))
        (certificate.trajectory terminal particle) := by
  let flight := certificate.freeFlightTrajectory particle (gap.particle particle)
  let phase := flight.virtualPhase
  have affine : Continuous (fun query : ℝ≥0 => Kinetic.freeTransport (query : ℝ) phase) := by
    unfold Kinetic.freeTransport
    fun_prop
  have reader : EqOn (fun query => certificate.trajectory query particle)
      (fun query => Kinetic.freeTransport (query : ℝ) phase) (Ioo lower terminal) :=
    fun _ member => flight.eq_freeTransport_virtualPhase member
  haveI : NeBot (𝓝[Ioo lower terminal] terminal) := right_nhdsWithin_Ioo_neBot gap.1
  have positionLimit : Tendsto (trajectoryPosition certificate.trajectory particle)
      (𝓝[Ioo lower terminal] terminal)
      (𝓝 (trajectoryPosition certificate.trajectory particle terminal)) :=
    (certificate.admissible.positionContinuous particle).continuousAt.continuousWithinAt.tendsto
  have velocityLimit : Tendsto (trajectoryVelocity certificate.trajectory particle)
      (𝓝[Ioo lower terminal] terminal)
      (𝓝 (trajectoryVelocity certificate.trajectory particle terminal)) :=
    (certificate.admissible.velocityLeftContinuous particle terminal).tendsto.mono_left
      (nhdsWithin_mono terminal (fun _ member => member.2.le))
  have incomingLimit : Tendsto (fun query => certificate.trajectory query particle)
      (𝓝[Ioo lower terminal] terminal) (𝓝 (certificate.trajectory terminal particle)) := by
    simpa only [trajectoryPosition, trajectoryVelocity, position, velocity, Prod.mk.eta] using
      positionLimit.prodMk_nhds velocityLimit
  have atTerminal : certificate.trajectory terminal particle =
      Kinetic.freeTransport (terminal : ℝ) phase :=
    tendsto_nhds_unique_of_eventuallyEq incomingLimit
      affine.continuousAt.continuousWithinAt.tendsto
      (reader.eventuallyEq_of_mem self_mem_nhdsWithin)
  have atTime : certificate.trajectory time particle =
      Kinetic.freeTransport (time : ℝ) phase := reader inside
  rw [atTime, atTerminal, ← Kinetic.freeTransport_add, sub_add_cancel]

namespace ExtendedDynamicsCertificate

variable {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N}

/-- Every actual positive-time collision in a finite actual horizon has
a genuine earlier time where its OWN pair is strictly separated. -/
theorem exists_strictlySeparated_before_collisionAtPair
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    {horizon time : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon certificate.trajectory horizon)
    (timeBound : time ≤ horizon) (positive : 0 < time)
    {first second : Fin N} {normal : Velocity d}
    (collision : CollisionAtPair epsilon certificate.trajectory time first second normal) :
    ∃ earlier : ℝ≥0, earlier < time ∧
      epsilon < dist (position (certificate.trajectory earlier first))
        (position (certificate.trajectory earlier second)) := by
  let localRegular := regular.mono timeBound
  obtain ⟨lower, gap⟩ : ∃ lower : ℝ≥0,
      CollisionFreeInterval epsilon certificate.trajectory lower time := by
    by_cases empty : localRegular.strictPastCollisionCount = 0
    · exact ⟨0, localRegular.collisionFreeInterval_strictPast_empty empty positive⟩
    · have countPositive : 0 < localRegular.strictPastCollisionCount := Nat.pos_of_ne_zero empty
      let last : Fin localRegular.strictPastCollisionCount :=
        ⟨localRegular.strictPastCollisionCount - 1, by omega⟩
      refine ⟨localRegular.strictPastCollisionTime last,
        localRegular.collisionFreeInterval_strictPast_terminal last ?_⟩
      dsimp only [last]
      omega
  obtain ⟨earlier, afterLower, before⟩ := exists_between gap.1
  have firstReader := incoming_reader_on_open_gap certificate gap first ⟨afterLower, before⟩
  have secondReader := incoming_reader_on_open_gap certificate gap second ⟨afterLower, before⟩
  have negativeTime : (earlier : ℝ) - (time : ℝ) < 0 :=
    sub_neg.mpr (NNReal.coe_lt_coe.mpr before)
  have strict := collisionCoefficient_lt_zero_of_collisionAtPair certificate.admissible collision
  have positiveProduct : 0 < ((earlier : ℝ) - (time : ℝ)) *
      ⟪velocity (certificate.trajectory time first) -
        velocity (certificate.trajectory time second), normal⟫_ℝ :=
    mul_pos_of_neg_of_neg negativeTime strict
  have difference : position (certificate.trajectory earlier first) -
      position (certificate.trajectory earlier second) =
      epsilon • normal + ((earlier : ℝ) - (time : ℝ)) •
        (velocity (certificate.trajectory time first) -
          velocity (certificate.trajectory time second)) := by
    rw [firstReader, secondReader, ← collision.precollisional.2.1.1]
    dsimp only [Kinetic.freeTransport, position, velocity]
    module
  have radial : epsilon <
      ⟪position (certificate.trajectory earlier first) -
        position (certificate.trajectory earlier second), normal⟫_ℝ := by
    rw [difference, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, collision.precollisional.2.1.2, one_pow, mul_one]
    exact lt_add_of_pos_right epsilon positiveProduct
  have cauchy := real_inner_le_norm
    (position (certificate.trajectory earlier first) -
      position (certificate.trajectory earlier second)) normal
  rw [collision.precollisional.2.1.2, mul_one] at cauchy
  refine ⟨earlier, before, ?_⟩
  rw [dist_eq_norm]
  exact radial.trans_le cauchy

/-- The same actual unordered pair's canonical FIRST separation is
strictly earlier than its positive collision. No other pair is constrained. -/
theorem pairFirstSeparationTime_lt_of_collisionAtPair
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    {horizon time : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon certificate.trajectory horizon)
    (timeBound : time ≤ horizon) (positive : 0 < time)
    {first second : Fin N} {normal : Velocity d}
    (collision : CollisionAtPair epsilon certificate.trajectory time first second normal) :
    certificate.pairFirstSeparationTime
      (distinctParticlePair first second collision.precollisional.1) < time := by
  obtain ⟨earlier, before, separated⟩ :=
    certificate.exists_strictlySeparated_before_collisionAtPair regular timeBound positive collision
  let pair := distinctParticlePair first second collision.precollisional.1
  have separatedEarlier : epsilon ≤ certificate.unorderedPairDistance pair earlier := by
    exact separated.le
  have least := certificate.pairFirstSeparationTime_isLeast pair ⟨earlier, separatedEarlier⟩
  exact (least.2 separatedEarlier).trans_lt before

/-- At a zero-time collision the own pair is already at radius epsilon,
so its first separation is zero, without any asserted earlier event or time. -/
theorem pairFirstSeparationTime_eq_zero_of_collisionAtPair_zero
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    {first second : Fin N} {normal : Velocity d}
    (collision : CollisionAtPair epsilon certificate.trajectory 0 first second normal) :
    certificate.pairFirstSeparationTime
      (distinctParticlePair first second collision.precollisional.1) = 0 := by
  let pair := distinctParticlePair first second collision.precollisional.1
  have separated : epsilon ≤ certificate.unorderedPairDistance pair 0 :=
    (contactAtNormal_dist certificate.diameter_positive.le collision.precollisional.2.1).ge
  have least := certificate.pairFirstSeparationTime_isLeast pair ⟨0, separated⟩
  exact le_antisymm (least.2 separated) bot_le

end ExtendedDynamicsCertificate

end

end Boltzmann.HardSphere
