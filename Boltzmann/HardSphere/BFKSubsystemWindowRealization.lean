import Boltzmann.HardSphere.BFKSubsystemWindowExtraction

/-!
# Genuine event equivalence and incoming/outgoing state preservation

The equivalence below is built event by event from absolute times and the
actual unordered physical pair. It is not inferred from equal cardinalities.
The common outgoing phase is a genuine right limit in BOTH trajectories.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section

namespace Boltzmann.HardSphere

open Set
open scoped NNReal

/-- A constructed finite subsystem path with an equivalence to the ACTUAL
window events, exact unordered physical labels, signed absolute clock, all
incoming states and the same outgoing phase-pair limit on both sides. -/
theorem exists_subsystemWindowRealization {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N}
    (admissible : AdmissibleTrajectory ε γ) (free : FreeFlightTrajectory ε γ)
    (S : Finset (Fin N)) (W : Set ℝ≥0) (connected : OrdConnected W)
    (isolated : NoCrossBoundaryCollisions ε γ S W)
    (finite : (subsystemCollisionTimes ε γ S W).Finite)
    (nonempty : (subsystemCollisionTimes ε γ S W).Nonempty) :
    ∃ p : BFK.PhysicalFiniteTrajectory S.card d ε,
      ∃ events : Fin p.collisionCount ≃ SubsystemWindowEvent ε γ S W,
        ∃ offset : ℝ, ∀ k : Fin p.collisionCount,
          offset + (p.eventTime k : ℝ) = ((events k).1.1 : ℝ) ∧
          (events k).1.2 = s(subsystemLabel S (p.first k), subsystemLabel S (p.second k)) ∧
          (∀ i, p.rawTrajectory (p.eventTime k) i = γ (events k).1.1 (subsystemLabel S i)) ∧
          HasOutgoingPhasePairAt γ (subsystemLabel S (p.first k))
            (subsystemLabel S (p.second k)) (events k).1.1
            (phaseCollisionMap (p.rawTrajectory (p.eventTime k) (p.first k))
              (p.rawTrajectory (p.eventTime k) (p.second k)) (p.normal k)) ∧
          HasOutgoingPhasePairAt p.rawTrajectory (p.first k) (p.second k) (p.eventTime k)
            (phaseCollisionMap (p.rawTrajectory (p.eventTime k) (p.first k))
              (p.rawTrajectory (p.eventTime k) (p.second k)) (p.normal k)) := by
  obtain ⟨p, _count, timeEquiv, _ordered, offset, data⟩ :=
    exists_subsystemPhysicalPath admissible free S W connected isolated finite nonempty
  let eventMap : Fin p.collisionCount → SubsystemWindowEvent ε γ S W := fun k =>
    ⟨((timeEquiv k).1, s(subsystemLabel S (p.first k), subsystemLabel S (p.second k))),
      (timeEquiv k).2.1, p.first k, p.second k, p.normal k, rfl, (data k).2.2⟩
  have bijective : Function.Bijective eventMap := by
    constructor
    · intro a b equal
      apply timeEquiv.injective
      apply Subtype.ext
      exact congrArg (fun event : SubsystemWindowEvent ε γ S W => event.1.1) equal
    · intro event
      obtain ⟨k, sameTime⟩ := timeEquiv.surjective ((subsystemEventTimeEquiv ε γ S W) event)
      refine ⟨k, SubsystemWindowEvent.time_injective ?_⟩
      exact congrArg Subtype.val sameTime
  refine ⟨p, Equiv.ofBijective eventMap bijective, offset, ?_⟩
  intro k
  change offset + (p.eventTime k : ℝ) = ((timeEquiv k).1 : ℝ) ∧ _
  refine ⟨(data k).1, rfl, (data k).2.1, ?_, (p.rawTrajectory_collisionAtPair k).outgoing⟩
  change HasOutgoingPhasePairAt γ _ _ (timeEquiv k).1 _
  rw [(data k).2.1 (p.first k), (data k).2.1 (p.second k)]
  exact (data k).2.2.outgoing

/-- Exact signed time identification yields the image of the WHOLE actual
collision carrier of the artificial path, including both boundary events. -/
theorem subsystemRealization_image_collisionTimes {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} {S : Finset (Fin N)} {W : Set ℝ≥0}
    (p : BFK.PhysicalFiniteTrajectory S.card d ε)
    (events : Fin p.collisionCount ≃ SubsystemWindowEvent ε γ S W)
    (offset : ℝ)
    (clock : ∀ k, offset + (p.eventTime k : ℝ) = ((events k).1.1 : ℝ)) :
    (fun t : ℝ≥0 => offset + (t : ℝ)) '' collisionTimes ε p.rawTrajectory =
      (fun t : ℝ≥0 => (t : ℝ)) '' subsystemCollisionTimes ε γ S W := by
  rw [p.rawTrajectory_collisionTimes_eq]
  ext t
  constructor
  · rintro ⟨u, ⟨k, rfl⟩, rfl⟩
    refine ⟨(events k).1.1, ((subsystemEventTimeEquiv ε γ S W) (events k)).2, ?_⟩
    exact (clock k).symm
  · rintro ⟨u, member, rfl⟩
    obtain ⟨k, equal⟩ := ((events.trans (subsystemEventTimeEquiv ε γ S W))).surjective ⟨u, member⟩
    have timeEqual : (events k).1.1 = u := congrArg Subtype.val equal
    exact ⟨p.eventTime k, ⟨k, rfl⟩, (clock k).trans (congrArg (fun x : ℝ≥0 => (x : ℝ)) timeEqual)⟩

/-- A collision at original time zero necessarily has a NEGATIVE clock
offset, because every artificial leading flight is strictly positive.
This rules out silently truncating the offset with nonnegative subtraction. -/
theorem subsystemRealization_offset_neg_of_zero {n d : ℕ} {ε : ℝ}
    (p : BFK.PhysicalFiniteTrajectory n d ε) (k : Fin p.collisionCount)
    (offset : ℝ) (clock : offset + (p.eventTime k : ℝ) = 0) : offset < 0 := by
  have positive : (0 : ℝ) < p.eventTime k := by exact_mod_cast p.eventTime_pos k
  linarith

end Boltzmann.HardSphere
