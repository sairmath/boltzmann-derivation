module

public import Boltzmann.HardSphere.SeparatedProfileRightNeighborhood
public import Boltzmann.HardSphere.ActualCollisionFullOutgoingState
public import Boltzmann.HardSphere.ExtendedCollisionFreeIntervalReader
public import Mathlib.Topology.DiscreteSubset

/-!
# Genuine closed right extensions after an actual profile collision

Locked source: arXiv:2408.07818v3, Definition 3.7 and the COMPLETE
Appendix A proof of Proposition 4.5(6), printed pages 27 and 187--188.
An ACTUAL collision is isolated by original admissibility. Combining
that fact with the proved actual right profile neighborhood gives a
strictly longer CLOSED time interval in the SAME profile, with no
additional collision after the initial event. No collision-finiteness
or unproved no-accumulation assertion at a non-event time is used.

The true full outgoing update then gives actual free flight throughout
the half-open interval following the event, including its new terminal
time. This retains an event at a closed query endpoint when a finite
reflection fragment must be extended past its last counted event.
It does not supply an incoming left germ at a profile's first time,
discard that first reflection, or assert any BFK bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ExtendedDynamicsCertificate

open Filter Set
open scoped NNReal Topology

noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N}

/-- Every actual event has a genuine closed right extension in its
same physical-pair profile, without ANY later collision on that extension.
The original event itself remains and can occur at time zero or a cut. -/
theorem exists_postCollision_sameProfile_noCollision
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (preserved : ExtendedSeparationPreserved certificate)
    {start : ℝ≥0} (collision : CollisionAt epsilon certificate.trajectory start) :
    ∃ terminal : ℝ≥0, start < terminal ∧
      (∀ time ∈ Icc start terminal,
        certificate.separatedPairProfile time = certificate.separatedPairProfile start) ∧
      (∀ time ∈ Ioc start terminal, ¬CollisionAt epsilon certificate.trajectory time) := by
  obtain ⟨region, openRegion, onlyEvent⟩ :=
    isDiscrete_iff_forall_mem_exists_isOpen.mp
      certificate.admissible.collisionTimesDiscrete start collision
  have startInRegion : start ∈ region := by
    have member : start ∈ region ∩ collisionTimes epsilon certificate.trajectory := by
      rw [onlyEvent]
      exact mem_singleton start
    exact member.1
  have nearby : ∀ᶠ time in 𝓝[Ici start] start,
      certificate.separatedPairProfile time = certificate.separatedPairProfile start ∧
        (CollisionAt epsilon certificate.trajectory time → time = start) := by
    filter_upwards [certificate.separatedPairProfile_eventuallyEq_right preserved start,
      nhdsWithin_le_nhds (openRegion.mem_nhds startInRegion)]
      with time sameProfile inside
    refine ⟨sameProfile, ?_⟩
    intro event
    have belongs : time ∈ region ∩ collisionTimes epsilon certificate.trajectory := ⟨inside, event⟩
    rw [onlyEvent] at belongs
    exact belongs
  obtain ⟨upper, upperBound, localProperty⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp nearby
  obtain ⟨terminal, after, before⟩ := exists_between (show start < upper from upperBound)
  refine ⟨terminal, after, ?_, ?_⟩
  · intro time between
    exact (localProperty ⟨between.1, between.2.trans_lt before⟩).1
  · intro time between event
    have equal := (localProperty ⟨between.1.le, between.2.trans_lt before⟩).2 event
    exact (ne_of_gt between.1) equal

/-- The derived right extension follows the ORIGINAL full outgoing
configuration, including all spectators and its closed terminal time.
Neither the collision-free extension nor its outgoing limit is assumed. -/
theorem exists_postCollision_sameProfile_fullFlight
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (preserved : ExtendedSeparationPreserved certificate)
    {start : ℝ≥0} {first second : Fin N} {normal : Velocity d}
    (collision : CollisionAtPair epsilon certificate.trajectory start first second normal) :
    ∃ terminal : ℝ≥0, start < terminal ∧
      (∀ time ∈ Icc start terminal,
        certificate.separatedPairProfile time = certificate.separatedPairProfile start) ∧
      (∀ time ∈ Ioc start terminal,
        certificate.trajectory time = fun particle =>
          Kinetic.freeTransport ((time : ℝ) - (start : ℝ))
            (configurationCollisionUpdate (certificate.trajectory start)
              first second normal particle)) := by
  obtain ⟨terminal, ordered, sameProfile, noCollision⟩ :=
    certificate.exists_postCollision_sameProfile_noCollision preserved
      ⟨first, second, normal, collision⟩
  have gap : CollisionFreeInterval epsilon certificate.trajectory start terminal := by
    refine ⟨ordered, Set.disjoint_left.mpr ?_⟩
    intro time between event
    exact noCollision time ⟨between.1, between.2.le⟩ event
  refine ⟨terminal, ordered, sameProfile, ?_⟩
  intro time between
  exact certificate.eq_freeTransport_of_collisionFreeInterval_of_outgoing gap
    (certificate.admissible.tendsto_configurationCollisionUpdate_of_collisionAtPair collision) between

end

end Boltzmann.HardSphere.ExtendedDynamicsCertificate
