module

public import Boltzmann.HardSphere.FixedSeparatedPairProfileCells
public import Boltzmann.HardSphere.ActualCollisionProfilePartition
public import Boltzmann.HardSphere.FreeFlight
public import Mathlib.Data.Finset.Sort

/-!
# Actual consecutive collision gaps inside a fixed pair profile

Locked source: arXiv:2408.07818v3, Definition 3.7 and the COMPLETE
Appendix A proof of Proposition 4.5(6), printed pages 27 and 187--188.
We sort the ORIGINAL closed-horizon collision-time fiber of an actual
separated-pair profile. Its index type has exactly that fiber's cardinality,
and its range retains the actual collision predicate and closed horizon.

Separation persistence makes the SAME profile's time cell order connected.
Consequently every actual collision between two fiber events belongs to
that fiber as well; its horizon bound is inherited from the later event.
This proves genuine collision-free open gaps between consecutive sorted
fiber events, not merely the absence of a listed or selected collision.

Zero-time collisions, horizon-time collisions and events at transition
cuts are retained. There is no proposed event list, no assumed absence of
extra events, and no claim that a cut itself is collision-free. No pair
orientation, separate billiard realization or BFK bound is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Set
open scoped NNReal

noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N} {horizon : ℝ≥0}

namespace ExtendedDynamicsCertificate

/-- The literal increasing enumeration of the ORIGINAL closed-horizon
profile fiber, indexed by its exact actual cardinality. -/
def collisionTimeProfileFiberTime
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory horizon)
    (profile : Finset (DistinctParticlePair N)) :
    Fin (certificate.collisionTimeProfileFiber regular profile).card ↪o ℝ≥0 :=
  (certificate.collisionTimeProfileFiber regular profile).orderEmbOfFin rfl

/-- Every enumerated event is an actual collision at or before the original
horizon, with the SAME physical profile at its incoming time. -/
theorem collisionTimeProfileFiberTime_spec
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory horizon)
    (profile : Finset (DistinctParticlePair N))
    (index : Fin (certificate.collisionTimeProfileFiber regular profile).card) :
    (Boltzmann.HardSphere.CollisionAt epsilon certificate.trajectory
        (certificate.collisionTimeProfileFiberTime regular profile index) ∧
      certificate.collisionTimeProfileFiberTime regular profile index ≤ horizon) ∧
      certificate.separatedPairProfile
        (certificate.collisionTimeProfileFiberTime regular profile index) = profile := by
  apply (certificate.mem_collisionTimeProfileFiber regular profile _).mp
  exact (certificate.collisionTimeProfileFiber regular profile).orderEmbOfFin_mem rfl index

/-- Exact range: neither a zero event nor a horizon event is dropped, and
no substitute carrier or cardinality-only matching is used. -/
theorem exists_collisionTimeProfileFiberTime_iff
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory horizon)
    (profile : Finset (DistinctParticlePair N)) {time : ℝ≥0} :
    (∃ index, certificate.collisionTimeProfileFiberTime regular profile index = time) ↔
      (Boltzmann.HardSphere.CollisionAt epsilon certificate.trajectory time ∧ time ≤ horizon) ∧
        certificate.separatedPairProfile time = profile := by
  have exactRange : Set.range (certificate.collisionTimeProfileFiberTime regular profile) =
      (certificate.collisionTimeProfileFiber regular profile : Set ℝ≥0) :=
    (certificate.collisionTimeProfileFiber regular profile).range_orderEmbOfFin rfl
  change time ∈ Set.range (certificate.collisionTimeProfileFiberTime regular profile) ↔ _
  rw [exactRange]
  exact certificate.mem_collisionTimeProfileFiber regular profile time

/-- Strict ordering is ordering of the literal actual event times. -/
theorem strictMono_collisionTimeProfileFiberTime
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory horizon)
    (profile : Finset (DistinctParticlePair N)) :
    StrictMono (certificate.collisionTimeProfileFiberTime regular profile) :=
  (certificate.collisionTimeProfileFiberTime regular profile).strictMono

/-- Any ACTUAL collision between two members belongs to the SAME fiber.
Both endpoints are allowed; the later member supplies the horizon bound. -/
theorem mem_collisionTimeProfileFiber_of_collision_between
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory horizon)
    (preserved : ExtendedSeparationPreserved certificate)
    (profile : Finset (DistinctParticlePair N)) {first second time : ℝ≥0}
    (firstMember : first ∈ certificate.collisionTimeProfileFiber regular profile)
    (secondMember : second ∈ certificate.collisionTimeProfileFiber regular profile)
    (between : time ∈ Icc first second)
    (collision : Boltzmann.HardSphere.CollisionAt epsilon certificate.trajectory time) :
    time ∈ certificate.collisionTimeProfileFiber regular profile := by
  have firstSpec := (certificate.mem_collisionTimeProfileFiber regular profile first).mp firstMember
  have secondSpec := (certificate.mem_collisionTimeProfileFiber regular profile second).mp secondMember
  have sameCell : time ∈ certificate.separatedPairProfileTimeCell profile :=
    (certificate.separatedPairProfileTimeCell_ordConnected preserved profile).out
      firstSpec.2 secondSpec.2 between
  exact (certificate.mem_collisionTimeProfileFiber regular profile time).mpr
    ⟨⟨collision, between.2.trans secondSpec.1.2⟩, sameCell⟩

/-- Consecutive ORIGINAL profile-fiber events enclose no actual collision
of any pair. The absence of additional events is derived, not supplied. -/
theorem collisionFreeInterval_profile_adjacent
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory horizon)
    (preserved : ExtendedSeparationPreserved certificate)
    (profile : Finset (DistinctParticlePair N))
    (first second : Fin (certificate.collisionTimeProfileFiber regular profile).card)
    (adjacent : first.val + 1 = second.val) :
    CollisionFreeInterval epsilon certificate.trajectory
      (certificate.collisionTimeProfileFiberTime regular profile first)
      (certificate.collisionTimeProfileFiberTime regular profile second) := by
  have indexLess : first < second := by
    change first.val < second.val
    omega
  have increasing := certificate.strictMono_collisionTimeProfileFiberTime regular profile
  refine ⟨increasing indexLess, Set.disjoint_left.mpr ?_⟩
  intro time timeIn collision
  have member := certificate.mem_collisionTimeProfileFiber_of_collision_between
    regular preserved profile
    ((certificate.collisionTimeProfileFiber regular profile).orderEmbOfFin_mem rfl first)
    ((certificate.collisionTimeProfileFiber regular profile).orderEmbOfFin_mem rfl second)
    ⟨timeIn.1.le, timeIn.2.le⟩ collision
  obtain ⟨index, rfl⟩ := (certificate.exists_collisionTimeProfileFiberTime_iff regular profile).mpr
    ((certificate.mem_collisionTimeProfileFiber regular profile time).mp member)
  have afterFirst := increasing.lt_iff_lt.mp timeIn.1
  have beforeSecond := increasing.lt_iff_lt.mp timeIn.2
  change first.val < index.val at afterFirst
  change index.val < second.val at beforeSecond
  omega

end ExtendedDynamicsCertificate

end

end Boltzmann.HardSphere
