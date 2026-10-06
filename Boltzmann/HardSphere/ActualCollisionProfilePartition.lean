module

public import Boltzmann.HardSphere.ExtendedSeparatedPairProfiles
public import Boltzmann.HardSphere.RegularTrajectory
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Exact closed-horizon collision partition by actual profiles

Locked source: arXiv:2408.07818v3, Definition 3.7 and the COMPLETE
Proposition 4.5(6) proof in Appendix A, printed pages 27 and 187--188.
The original closed-horizon collisionTimeFinset is filtered by the actual
separated-pair profile. These literal fibers are disjoint and their union
over the SAME realized nonempty profile carrier is exactly the original
event finset. Thus the original collisionCount equals the sum of their
cardinalities, including events at zero, the query endpoint and pair cuts.

The partition and equality need no separation-persistence assumption.
Persistence is used only for the finite number of possible profiles in
the final explicitly CONDITIONAL estimate. Its per-profile bound concerns
these actual collision fibers and remains a hypothesis, not an inferred
consequence of finiteness or of ordinary BFK. A real-valued B preserves
the Appendix's numerical normalization without a ceiling or an extra cell.
No subcollection BFK theorem or final G0 collision bound is proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open scoped NNReal BigOperators

noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N} {horizon : ℝ≥0}

namespace ExtendedDynamicsCertificate

/-- The original CLOSED-horizon collision times having exactly this
actual separated-pair profile. No surrogate assignment is supplied. -/
def collisionTimeProfileFiber
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory horizon)
    (profile : Finset (DistinctParticlePair N)) : Finset ℝ≥0 := by
  classical
  exact regular.collisionTimeFinset.filter
    (fun time => certificate.separatedPairProfile time = profile)

/-- Membership retains the original collision predicate, the CLOSED
horizon bound and literal equality with the profile at the event time. -/
theorem mem_collisionTimeProfileFiber
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory horizon)
    (profile : Finset (DistinctParticlePair N)) (time : ℝ≥0) :
    time ∈ certificate.collisionTimeProfileFiber regular profile ↔
      (Boltzmann.HardSphere.CollisionAt epsilon certificate.trajectory time ∧ time ≤ horizon) ∧
        certificate.separatedPairProfile time = profile := by
  classical
  simp only [collisionTimeProfileFiber, Finset.mem_filter, regular.mem_collisionTimeFinset]

/-- Distinct actual profile values have disjoint original collision-time
fibers, with no endpoint exclusions or independently supplied partition. -/
theorem collisionTimeProfileFiber_disjoint
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory horizon)
    {first second : Finset (DistinctParticlePair N)} (different : first ≠ second) :
    Disjoint (certificate.collisionTimeProfileFiber regular first)
      (certificate.collisionTimeProfileFiber regular second) := by
  classical
  apply Finset.disjoint_left.mpr
  intro time firstMember secondMember
  have firstEqual := (certificate.mem_collisionTimeProfileFiber regular first time).mp firstMember
  have secondEqual := (certificate.mem_collisionTimeProfileFiber regular second time).mp secondMember
  exact different (firstEqual.2.symm.trans secondEqual.2)

/-- Every original event belongs to its actual nonempty profile, so the
literal union includes all and only the original closed-horizon events. -/
theorem biUnion_collisionTimeProfileFiber
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory horizon) :
    certificate.realizedNonemptySeparatedPairProfiles.biUnion
        (certificate.collisionTimeProfileFiber regular) = regular.collisionTimeFinset := by
  classical
  ext time
  constructor
  · intro member
    obtain ⟨profile, _realized, event⟩ := Finset.mem_biUnion.mp member
    exact regular.mem_collisionTimeFinset.mpr
      ((certificate.mem_collisionTimeProfileFiber regular profile time).mp event).1
  · intro event
    have actual := regular.mem_collisionTimeFinset.mp event
    obtain ⟨first, second, normal, collision⟩ := actual.1
    apply Finset.mem_biUnion.mpr
    refine ⟨certificate.separatedPairProfile time,
      certificate.separatedPairProfile_mem_realizedNonempty_of_collisionAtPair collision, ?_⟩
    exact (certificate.mem_collisionTimeProfileFiber regular _ time).mpr ⟨actual, rfl⟩

/-- EXACT cardinal decomposition of the ORIGINAL collisionCount. Empty
fibers contribute zero; no event at a boundary is discarded or duplicated. -/
theorem collisionCount_eq_sum_profileFiber_card
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory horizon) :
    regular.collisionCount =
      ∑ profile ∈ certificate.realizedNonemptySeparatedPairProfiles,
        (certificate.collisionTimeProfileFiber regular profile).card := by
  classical
  have disjoint :
      (certificate.realizedNonemptySeparatedPairProfiles : Set (Finset (DistinctParticlePair N))).PairwiseDisjoint
        (certificate.collisionTimeProfileFiber regular) := by
    intro first _firstMember second _secondMember different
    exact certificate.collisionTimeProfileFiber_disjoint regular different
  calc
    regular.collisionCount = regular.collisionTimeFinset.card := regular.collisionCount_eq_card
    _ = (certificate.realizedNonemptySeparatedPairProfiles.biUnion
        (certificate.collisionTimeProfileFiber regular)).card :=
      (congrArg Finset.card (certificate.biUnion_collisionTimeProfileFiber regular)).symm
    _ = ∑ profile ∈ certificate.realizedNonemptySeparatedPairProfiles,
        (certificate.collisionTimeProfileFiber regular profile).card :=
      Finset.card_biUnion disjoint

/-- CONDITIONAL numerical consequence: a bound on EACH ACTUAL profile
fiber gives choose(N,2)*B. The displayed fiberBounds is not discharged by
this theorem, is not ordinary BFK, and is not a bound on a proxy carrier. -/
theorem collisionCount_le_of_actual_profile_fiber_bounds
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory horizon)
    (preserved : ExtendedSeparationPreserved certificate)
    {B : ℝ} (nonnegative : 0 ≤ B)
    (fiberBounds : ∀ profile ∈ certificate.realizedNonemptySeparatedPairProfiles,
      ((certificate.collisionTimeProfileFiber regular profile).card : ℝ) ≤ B) :
    (regular.collisionCount : ℝ) ≤ (N.choose 2 : ℝ) * B := by
  classical
  have equality : (regular.collisionCount : ℝ) =
      ∑ profile ∈ certificate.realizedNonemptySeparatedPairProfiles,
        ((certificate.collisionTimeProfileFiber regular profile).card : ℝ) := by
    exact_mod_cast certificate.collisionCount_eq_sum_profileFiber_card regular
  calc
    (regular.collisionCount : ℝ) =
        ∑ profile ∈ certificate.realizedNonemptySeparatedPairProfiles,
          ((certificate.collisionTimeProfileFiber regular profile).card : ℝ) := equality
    _ ≤ ∑ _profile ∈ certificate.realizedNonemptySeparatedPairProfiles, B :=
      Finset.sum_le_sum fiberBounds
    _ = (certificate.realizedNonemptySeparatedPairProfiles.card : ℝ) * B := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N.choose 2 : ℝ) * B :=
      mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (certificate.card_realizedNonemptySeparatedPairProfiles_le preserved))
        nonnegative

end ExtendedDynamicsCertificate

end

end Boltzmann.HardSphere
