module

public import Boltzmann.HardSphere.ExtendedSeparatedPairProfiles
public import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Exact fixed-profile time cells of an actual E trajectory

Locked source: arXiv:2408.07818v3, Definitions 3.7 and 4.1, Remark 4.2,
and the COMPLETE Proposition 4.5(6) proof in Appendix A, printed pages
27, 35 and 187--188. A time cell is the literal fiber of the actual
separated-pair profile. Separation persistence makes this fiber order
connected. Selected pairs obey distance >= epsilon throughout it, while
unselected pairs have distance STRICTLY less than epsilon.

The original E collision iff and pointwise equation (1.3) consequently
use exactly the selected fixed pairs on that cell. The collision predicate
is unchanged: its incoming value, actual velocity jumps and full outgoing
scattering limit are retained. Every actual event has a unique realized
nonempty profile owner, including zero-time events and events coinciding
with another pair's first-separation cut. No open-cell restriction discards
the initial region, final region or a boundary reflection.

These are deterministic consequences of an actual certificate, not a
supplied billiard-identification premise. No initial D_N, collision count,
finite history, BFK bound, new realization or per-profile collision bound
is assumed. In particular, this does not prove a subcollection billiard
collision theorem or infer it from the ordinary BFK input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Set
open scoped NNReal

noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N}

namespace ExtendedDynamicsCertificate

/-- Exact time fiber of one actual physical-pair profile. No endpoint is
removed from this definition and the empty profile is allowed. -/
def separatedPairProfileTimeCell
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (profile : Finset (DistinctParticlePair N)) : Set ℝ≥0 :=
  {time | certificate.separatedPairProfile time = profile}

/-- The actual profile cannot leave and return: every time BETWEEN two
members, including both endpoints, has the same literal pair set. -/
theorem separatedPairProfileTimeCell_ordConnected
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (preserved : ExtendedSeparationPreserved certificate)
    (profile : Finset (DistinctParticlePair N)) :
    OrdConnected (certificate.separatedPairProfileTimeCell profile) := by
  refine ⟨?_⟩
  intro left leftMember right rightMember time between
  have leftEqual : certificate.separatedPairProfile left = profile := leftMember
  have rightEqual : certificate.separatedPairProfile right = profile := rightMember
  show certificate.separatedPairProfile time = profile
  apply le_antisymm
  · calc
      certificate.separatedPairProfile time ≤ certificate.separatedPairProfile right :=
        certificate.separatedPairProfile_mono preserved between.2
      _ = profile := rightEqual
  · calc
      profile = certificate.separatedPairProfile left := leftEqual.symm
      _ ≤ certificate.separatedPairProfile time :=
        certificate.separatedPairProfile_mono preserved between.1

/-- The fixed profile describes ALL pair constraints at a member time:
selected pairs are nonoverlapping; unselected pairs strictly overlap. -/
theorem separatedPairProfileTimeCell_geometry
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    {profile : Finset (DistinctParticlePair N)} {time : ℝ≥0}
    (member : time ∈ certificate.separatedPairProfileTimeCell profile)
    (pair : DistinctParticlePair N) :
    (pair ∈ profile ↔ epsilon ≤ certificate.unorderedPairDistance pair time) ∧
      (pair ∉ profile ↔ certificate.unorderedPairDistance pair time < epsilon) := by
  have equal : certificate.separatedPairProfile time = profile := member
  have selected : pair ∈ profile ↔ epsilon ≤ certificate.unorderedPairDistance pair time := by
    rw [← equal]
    exact certificate.mem_separatedPairProfile time pair
  refine ⟨selected, ?_⟩
  simpa only [not_le] using not_congr selected

private theorem profile_mem_of_precollisional
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    {time : ℝ≥0} {pair : DistinctParticlePair N}
    (pre : ParticlePairPrecollisionalAt epsilon certificate.trajectory time pair) :
    pair ∈ certificate.separatedPairProfile time := by
  obtain ⟨first, second, normal, pairEqual, contact⟩ := pre
  have represented : pair = distinctParticlePair first second contact.1 :=
    Subtype.ext pairEqual
  rw [represented]
  apply (certificate.mem_separatedPairProfile time _).mpr
  exact ((certificate.unorderedPairDistance_distinctParticlePair
    first second contact.1 time).trans
      (contactAtNormal_dist certificate.diameter_positive.le contact.2.1)).ge

/-- At ANY cell member, the actual executed unordered pair is precisely
a selected fixed pair satisfying the original NONSTRICT incoming gate.
The actual collision predicate, not merely a contact surrogate, is kept. -/
theorem pairCollision_iff_selectedProfile_precollisional
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    {profile : Finset (DistinctParticlePair N)} {time : ℝ≥0}
    (member : time ∈ certificate.separatedPairProfileTimeCell profile)
    (pair : DistinctParticlePair N) :
    ParticlePairCollisionAt epsilon certificate.trajectory time pair ↔
      pair ∈ profile ∧ ParticlePairPrecollisionalAt epsilon certificate.trajectory time pair := by
  have equal : certificate.separatedPairProfile time = profile := member
  constructor
  · intro collision
    have pre := (certificate.pairCollision_iff_precollisional time pair).mp collision
    have selected := profile_mem_of_precollisional certificate pre
    rw [equal] at selected
    exact ⟨selected, pre⟩
  · intro selectedPre
    exact (certificate.pairCollision_iff_precollisional time pair).mpr selectedPre.2

/-- The original pointwise free-flight equation is derived when this
particle has no precollisional SELECTED partner in the fixed profile.
Unselected overlapping pairs introduce no omitted collision gate. -/
theorem freeFlightAt_of_profile_no_precollisionalPartner
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    {profile : Finset (DistinctParticlePair N)} {time : ℝ≥0}
    (member : time ∈ certificate.separatedPairProfileTimeCell profile)
    (particle : Fin N)
    (noSelected : ¬ ∃ (partner : Fin N) (different : particle ≠ partner),
      distinctParticlePair particle partner different ∈ profile ∧
        ParticlePairPrecollisionalAt epsilon certificate.trajectory time
          (distinctParticlePair particle partner different)) :
    ModifiedFreeFlightAt certificate.trajectory particle time := by
  apply certificate.freeFlight_of_no_precollisionalPartner particle time
  rintro ⟨partner, different, pre⟩
  have selected := profile_mem_of_precollisional certificate pre
  have equal : certificate.separatedPairProfile time = profile := member
  rw [equal] at selected
  exact noSelected ⟨partner, different, selected, pre⟩

/-- Every actual incoming reflection has exactly one realized NONEMPTY
profile owner. Zero time and transition cuts are included without invoking
any claim that a first-separation cut itself is collision-free. -/
theorem collisionAtPair_unique_profile
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    {time : ℝ≥0} {first second : Fin N} {normal : Velocity d}
    (collision : CollisionAtPair epsilon certificate.trajectory time first second normal) :
    ∃! profile : Finset (DistinctParticlePair N),
      profile ∈ certificate.realizedNonemptySeparatedPairProfiles ∧
        time ∈ certificate.separatedPairProfileTimeCell profile ∧
        distinctParticlePair first second collision.precollisional.1 ∈ profile := by
  have pre : ParticlePairPrecollisionalAt epsilon certificate.trajectory time
      (distinctParticlePair first second collision.precollisional.1) :=
    ⟨first, second, normal, rfl, collision.precollisional⟩
  refine ⟨certificate.separatedPairProfile time, ?_, ?_⟩
  · exact ⟨certificate.separatedPairProfile_mem_realizedNonempty_of_collisionAtPair collision,
      rfl, profile_mem_of_precollisional certificate pre⟩
  · intro profile owned
    exact (show certificate.separatedPairProfile time = profile from owned.2.1).symm

end ExtendedDynamicsCertificate

end

end Boltzmann.HardSphere
