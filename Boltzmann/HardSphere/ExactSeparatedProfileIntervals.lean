module

public import Boltzmann.HardSphere.SeparatedProfileRightNeighborhood
public import Boltzmann.HardSphere.SeparatedProfileFirstTime

/-!
# Exact half-open and final actual profile cells

Locked source: arXiv:2408.07818v3, Remark 4.2 and the COMPLETE
Proposition 4.5(6) proof in Appendix A, printed pages 187--188.
A realized profile fiber is exactly a half-open interval from its
derived attained first time to its actual supremum, if bounded above;
otherwise it is exactly the final closed ray from that same first time.
The endpoint shape is proved from actual separation and continuity,
not supplied as a partition hypothesis. The first and final regions
and incoming collisions at lower endpoints are retained.

These interval identities do not assert collision-freeness of cuts,
subcollection billiard existence, or any bound on boundary reflections.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ExtendedDynamicsCertificate

open Set
open scoped NNReal

noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N}

/-- A bounded realized cell is EXACTLY the left-closed, right-open
interval of its actual least time and supremum. Neither endpoint is
an independent parameter and nonemptiness is not silently presumed. -/
theorem separatedPairProfileTimeCell_eq_Ico_of_bddAbove
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (preserved : ExtendedSeparationPreserved certificate)
    {profile : Finset (DistinctParticlePair N)}
    (realized : (certificate.separatedPairProfileTimeCell profile).Nonempty)
    (bounded : BddAbove (certificate.separatedPairProfileTimeCell profile)) :
    certificate.separatedPairProfileTimeCell profile =
      Ico (certificate.separatedProfileFirstTime profile)
        (sSup (certificate.separatedPairProfileTimeCell profile)) := by
  have least := certificate.separatedProfileFirstTime_isLeast preserved realized
  have connected := certificate.separatedPairProfileTimeCell_ordConnected preserved profile
  have excluded := certificate.separatedPairProfileTimeCell_csSup_not_mem preserved profile bounded
  ext time
  constructor
  · intro member
    refine ⟨least.2 member, ?_⟩
    apply lt_of_le_of_ne (le_csSup bounded member)
    intro equal
    exact excluded (equal ▸ member)
  · intro between
    obtain ⟨later, laterMember, after⟩ := exists_lt_of_lt_csSup realized between.2
    exact connected.out least.1 laterMember ⟨between.1, after.le⟩

/-- The unbounded realized cell is the ENTIRE final ray, including its
derived first time. The last region is not discarded for lacking a next cut. -/
theorem separatedPairProfileTimeCell_eq_Ici_of_not_bddAbove
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (preserved : ExtendedSeparationPreserved certificate)
    {profile : Finset (DistinctParticlePair N)}
    (realized : (certificate.separatedPairProfileTimeCell profile).Nonempty)
    (unbounded : ¬BddAbove (certificate.separatedPairProfileTimeCell profile)) :
    certificate.separatedPairProfileTimeCell profile =
      Ici (certificate.separatedProfileFirstTime profile) := by
  have least := certificate.separatedProfileFirstTime_isLeast preserved realized
  have connected := certificate.separatedPairProfileTimeCell_ordConnected preserved profile
  ext time
  constructor
  · exact fun member => least.2 member
  · intro after
    obtain ⟨later, laterMember, before⟩ := not_bddAbove_iff.mp unbounded time
    exact connected.out least.1 laterMember ⟨after, before.le⟩

end

end Boltzmann.HardSphere.ExtendedDynamicsCertificate
