module

public import Boltzmann.HardSphere.ProfileCollisionConsecutiveGaps
public import Boltzmann.HardSphere.ProfilePostCollisionExtension
public import Boltzmann.HardSphere.SeparatedProfileFirstTime

/-!
# Exact closed fragments of the actual profile collision sequence

Locked source: arXiv:2408.07818v3, Definition 3.7 and the COMPLETE
Appendix A proof of Proposition 4.5(6), printed pages 27 and 187--188.
For a nonempty ORIGINAL closed-horizon profile collision fiber, extend
its actual last collision slightly to the right, inside the same
physical profile and with no new collision. Join this extension to the
profile's derived attained first time by its proved order connectedness.

The resulting CLOSED interval has EXACTLY the original fiber as its
actual collision set. This is a set identity, not merely a comparison
of lengths or an assumed absence of unlisted reflections. In particular,
an initial reflection, a profile-cut reflection and a collision at the
original closed query are retained. The new terminal time is strictly
after every counted event, but need not be after the original horizon.

Empty collision fibers require no fragment and contribute zero to the
already proved collision partition. This construction does not extend
the selected table to a two-sided incoming germ at its first time,
or assume/prove any BFK bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ExtendedDynamicsCertificate

open Set
open scoped NNReal

noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N} {horizon : ℝ≥0}

/-- A genuine closed same-profile fragment whose actual collision set
is the ORIGINAL closed-horizon fiber, including both original endpoints.
The interval and absence of any additional event are constructed. -/
theorem exists_exact_closed_profile_fragment
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory horizon)
    (preserved : ExtendedSeparationPreserved certificate)
    (profile : Finset (DistinctParticlePair N))
    (nonempty : 0 < (certificate.collisionTimeProfileFiber regular profile).card) :
    ∃ terminal : ℝ≥0,
      (∀ index, certificate.collisionTimeProfileFiberTime regular profile index < terminal) ∧
      (∀ time ∈ Icc (certificate.separatedProfileFirstTime profile) terminal,
        certificate.separatedPairProfile time = profile) ∧
      {time | time ∈ Icc (certificate.separatedProfileFirstTime profile) terminal ∧
        CollisionAt epsilon certificate.trajectory time} =
          (certificate.collisionTimeProfileFiber regular profile : Set ℝ≥0) := by
  classical
  let last : Fin (certificate.collisionTimeProfileFiber regular profile).card :=
    ⟨(certificate.collisionTimeProfileFiber regular profile).card - 1, by omega⟩
  have lastSpec := certificate.collisionTimeProfileFiberTime_spec regular profile last
  have lastBounds (index : Fin (certificate.collisionTimeProfileFiber regular profile).card) :
      certificate.collisionTimeProfileFiberTime regular profile index ≤
        certificate.collisionTimeProfileFiberTime regular profile last := by
    apply (certificate.strictMono_collisionTimeProfileFiberTime regular profile).monotone
    change index.val ≤ (certificate.collisionTimeProfileFiber regular profile).card - 1
    omega
  obtain ⟨terminal, after, sameAfter, noCollision⟩ :=
    certificate.exists_postCollision_sameProfile_noCollision preserved lastSpec.1.1
  have firstCell := certificate.separatedProfileFirstTime_mem preserved lastSpec.2
  have terminalCell : terminal ∈ certificate.separatedPairProfileTimeCell profile :=
    (sameAfter terminal ⟨after.le, le_rfl⟩).trans lastSpec.2
  have sameInterval : ∀ time ∈ Icc (certificate.separatedProfileFirstTime profile) terminal,
      certificate.separatedPairProfile time = profile := by
    intro time between
    exact (certificate.separatedPairProfileTimeCell_ordConnected preserved profile).out
      firstCell terminalCell between
  refine ⟨terminal, fun index => (lastBounds index).trans_lt after, sameInterval, ?_⟩
  ext time
  constructor
  · rintro ⟨between, collision⟩
    have beforeLast : time ≤ certificate.collisionTimeProfileFiberTime regular profile last := by
      by_contra later
      exact noCollision time ⟨lt_of_not_ge later, between.2⟩ collision
    exact (certificate.mem_collisionTimeProfileFiber regular profile time).mpr
      ⟨⟨collision, beforeLast.trans lastSpec.1.2⟩, sameInterval time between⟩
  · intro member
    have spec := (certificate.mem_collisionTimeProfileFiber regular profile time).mp member
    obtain ⟨index, equal⟩ :=
      (certificate.exists_collisionTimeProfileFiberTime_iff regular profile).mpr spec
    refine ⟨⟨certificate.separatedProfileFirstTime_le_of_mem spec.2, ?_⟩, spec.1.1⟩
    rw [← equal]
    exact ((lastBounds index).trans_lt after).le

end

end Boltzmann.HardSphere.ExtendedDynamicsCertificate
