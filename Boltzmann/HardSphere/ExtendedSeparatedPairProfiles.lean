module

public import Boltzmann.HardSphere.ExtendedPairTransitionTimes
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Nonempty actual separated-pair profiles

Locked source: arXiv:2408.07818v3, Remark 4.2 and the COMPLETE proof of
Proposition 4.5(6), Appendix A, printed pages 187--188. The actual set of
unordered distinct pairs at distance at least epsilon is monotone along
an E trajectory with separation persistence. Its distinct NONEMPTY
realized values therefore have distinct cardinalities in 1,...,N.choose 2.

The finite carrier below consists of actual profiles realized at genuine
nonnegative times, not prescribed cells or proposed collision histories.
Every actual collision belongs to a nonempty profile, including at zero
and at a first-separation cut of another pair. An empty initial profile
is not silently removed: it has no actual collision. Neither outer time
region is discarded and no initial D_N premise is imposed.

This is only the finite profile count. It does not identify the individual
time cells with subcollection billiards, bound collisions within a profile,
invoke ordinary or subcollection BFK, or assert the final G0 collision bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open scoped NNReal

noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N}

namespace ExtendedDynamicsCertificate

private instance separatedProfilePairFintype : Fintype (DistinctParticlePair N) :=
  inferInstanceAs (Fintype {pair : Sym2 (Fin N) // ¬pair.IsDiag})

/-- The actual unordered pairs satisfying the ORIGINAL non-strict distance
bound at this time. This definition does not assume persistence. -/
def separatedPairProfile (certificate : ExtendedDynamicsCertificate epsilon initial)
    (time : ℝ≥0) : Finset (DistinctParticlePair N) := by
  classical
  exact Finset.univ.filter (fun pair => epsilon ≤ certificate.unorderedPairDistance pair time)

/-- Exact membership in the actual separated-pair profile. -/
@[simp]
theorem mem_separatedPairProfile
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (time : ℝ≥0) (pair : DistinctParticlePair N) :
    pair ∈ certificate.separatedPairProfile time ↔
      epsilon ≤ certificate.unorderedPairDistance pair time := by
  classical
  simp only [separatedPairProfile, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The proved-input separation law makes the literal profiles monotone. -/
theorem separatedPairProfile_mono
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (preserved : ExtendedSeparationPreserved certificate) :
    Monotone certificate.separatedPairProfile := by
  intro start time ordered pair member
  exact (certificate.mem_separatedPairProfile time pair).mpr
    (certificate.unorderedPairDistance_separation preserved pair ordered
      ((certificate.mem_separatedPairProfile start pair).mp member))

/-- On this actual time-ordered chain, equal cardinality forces equality
of the whole physical-pair sets, not merely equality of an aggregate count. -/
theorem separatedPairProfile_eq_of_card_eq
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (preserved : ExtendedSeparationPreserved certificate)
    {firstTime secondTime : ℝ≥0}
    (sameCard : (certificate.separatedPairProfile firstTime).card =
      (certificate.separatedPairProfile secondTime).card) :
    certificate.separatedPairProfile firstTime =
      certificate.separatedPairProfile secondTime := by
  rcases le_total firstTime secondTime with ordered | ordered
  · exact Finset.eq_of_subset_of_card_le
      (certificate.separatedPairProfile_mono preserved ordered) sameCard.ge
  · exact (Finset.eq_of_subset_of_card_le
      (certificate.separatedPairProfile_mono preserved ordered) sameCard.le).symm

/-- The finite carrier of all NONEMPTY profiles realized at some actual
time, including time zero and times at transition cuts. -/
def realizedNonemptySeparatedPairProfiles
    (certificate : ExtendedDynamicsCertificate epsilon initial) :
    Finset (Finset (DistinctParticlePair N)) := by
  classical
  exact (Finset.univ : Finset (DistinctParticlePair N)).powerset.filter
    (fun profile => profile.Nonempty ∧
      ∃ time : ℝ≥0, certificate.separatedPairProfile time = profile)

/-- Membership retains a literal realizing time and excludes only the
empty physical-pair profile, not either outer time region. -/
theorem mem_realizedNonemptySeparatedPairProfiles
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (profile : Finset (DistinctParticlePair N)) :
    profile ∈ certificate.realizedNonemptySeparatedPairProfiles ↔
      profile.Nonempty ∧ ∃ time : ℝ≥0, certificate.separatedPairProfile time = profile := by
  classical
  constructor
  · intro member
    exact (Finset.mem_filter.mp member).2
  · intro realized
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ profile), realized⟩

/-- Distinct nonempty realized profiles inject by cardinality into
1,...,N.choose 2. This gives the printed number of possible collision-bearing
profiles without adding one for an empty initial region. -/
theorem card_realizedNonemptySeparatedPairProfiles_le
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (preserved : ExtendedSeparationPreserved certificate) :
    certificate.realizedNonemptySeparatedPairProfiles.card ≤ N.choose 2 := by
  classical
  have maps : Set.MapsTo (fun profile : Finset (DistinctParticlePair N) => profile.card)
      (certificate.realizedNonemptySeparatedPairProfiles : Set (Finset (DistinctParticlePair N)))
      (Finset.Icc 1 (N.choose 2) : Set ℕ) := by
    intro profile member
    have nonempty := (certificate.mem_realizedNonemptySeparatedPairProfiles profile).mp member
    refine Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (Finset.card_pos.mpr nonempty.1), ?_⟩
    calc
      profile.card ≤ (Finset.univ : Finset (DistinctParticlePair N)).card :=
        Finset.card_le_card (Finset.subset_univ profile)
      _ = N.choose 2 := by
        rw [Finset.card_univ]
        exact (Sym2.card_subtype_not_diag (α := Fin N)).trans
          (congrArg (fun count => count.choose 2) (Fintype.card_fin N))
  have injective : Set.InjOn (fun profile : Finset (DistinctParticlePair N) => profile.card)
      (certificate.realizedNonemptySeparatedPairProfiles : Set (Finset (DistinctParticlePair N))) := by
    intro first firstMember second secondMember sameCard
    obtain ⟨_, firstTime, rfl⟩ :=
      (certificate.mem_realizedNonemptySeparatedPairProfiles first).mp firstMember
    obtain ⟨_, secondTime, rfl⟩ :=
      (certificate.mem_realizedNonemptySeparatedPairProfiles second).mp secondMember
    exact certificate.separatedPairProfile_eq_of_card_eq preserved sameCard
  calc
    certificate.realizedNonemptySeparatedPairProfiles.card ≤
        (Finset.Icc 1 (N.choose 2)).card :=
      Finset.card_le_card_of_injOn _ maps injective
    _ = N.choose 2 := by
      simp only [Nat.card_Icc, Nat.add_sub_cancel_right]

/-- An actual collision's own unordered pair is in the profile at the
SAME incoming time. No positivity or transition-cut exclusion is needed. -/
theorem separatedPairProfile_nonempty_of_collisionAtPair
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    {time : ℝ≥0} {first second : Fin N} {normal : Velocity d}
    (collision : CollisionAtPair epsilon certificate.trajectory time first second normal) :
    (certificate.separatedPairProfile time).Nonempty := by
  refine ⟨distinctParticlePair first second collision.precollisional.1, ?_⟩
  apply (certificate.mem_separatedPairProfile time _).mpr
  exact ((certificate.unorderedPairDistance_distinctParticlePair
    first second collision.precollisional.1 time).trans
      (contactAtNormal_dist certificate.diameter_positive.le collision.precollisional.2.1)).ge

/-- Every actual collision is represented by a member of the SAME finite
nonempty-profile carrier; empty profiles therefore omit no collision. -/
theorem separatedPairProfile_mem_realizedNonempty_of_collisionAtPair
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    {time : ℝ≥0} {first second : Fin N} {normal : Velocity d}
    (collision : CollisionAtPair epsilon certificate.trajectory time first second normal) :
    certificate.separatedPairProfile time ∈ certificate.realizedNonemptySeparatedPairProfiles := by
  exact (certificate.mem_realizedNonemptySeparatedPairProfiles _).mpr
    ⟨certificate.separatedPairProfile_nonempty_of_collisionAtPair collision, time, rfl⟩

end ExtendedDynamicsCertificate

end

end Boltzmann.HardSphere
