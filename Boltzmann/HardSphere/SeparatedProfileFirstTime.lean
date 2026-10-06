module

public import Boltzmann.HardSphere.FixedSeparatedPairProfileCells

/-!
# Attained lower endpoints of actual separated-profile time cells

Locked source: arXiv:2408.07818v3, Remark 4.2 and the COMPLETE
Proposition 4.5(6) proof in Appendix A, printed pages 187--188.
The first time of an ACTUALLY realized pair profile is the maximum
of the original first-separation times of its selected unordered pairs.
For the empty profile the maximum is zero. The interpretation below
requires a genuine member time; unrealized profiles are not assigned
an artificial physical endpoint.

The lower endpoint belongs to the SAME actual cell. At a positive
endpoint, at least one selected pair genuinely first separates there,
so it is an actual positive transition cut. Zero and boundary-time
incoming collisions are not removed or asserted impossible. Neither
the whole cell's upper endpoint nor a BFK bound is postulated.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ExtendedDynamicsCertificate

open Set
open scoped NNReal

noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N}

/-- The maximum of the literal first times of selected physical pairs.
Only realized cells receive the physical interpretation proved below. -/
def separatedProfileFirstTime
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (profile : Finset (DistinctParticlePair N)) : ℝ≥0 :=
  profile.sup certificate.pairFirstSeparationTime

/-- Every genuine member bounds all selected pairs' first times. This
inequality does not itself need separation persistence. -/
theorem separatedProfileFirstTime_le_of_mem
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    {profile : Finset (DistinctParticlePair N)} {time : ℝ≥0}
    (member : time ∈ certificate.separatedPairProfileTimeCell profile) :
    certificate.separatedProfileFirstTime profile ≤ time := by
  apply Finset.sup_le
  intro pair selected
  have separated := (certificate.separatedPairProfileTimeCell_geometry member pair).1.mp selected
  exact (certificate.pairFirstSeparationTime_isLeast pair ⟨time, separated⟩).2 separated

/-- The maximum is attained as the ACTUAL first member of this same cell,
including an empty initial profile, rather than a new supplied endpoint. -/
theorem separatedProfileFirstTime_mem
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (preserved : ExtendedSeparationPreserved certificate)
    {profile : Finset (DistinctParticlePair N)} {time : ℝ≥0}
    (member : time ∈ certificate.separatedPairProfileTimeCell profile) :
    certificate.separatedProfileFirstTime profile ∈
      certificate.separatedPairProfileTimeCell profile := by
  classical
  have lower := certificate.separatedProfileFirstTime_le_of_mem member
  have equal : certificate.separatedPairProfile time = profile := member
  show certificate.separatedPairProfile (certificate.separatedProfileFirstTime profile) = profile
  apply Finset.Subset.antisymm
  · simpa only [equal] using certificate.separatedPairProfile_mono preserved lower
  · intro pair selected
    apply (certificate.mem_separatedPairProfile _ pair).mpr
    have atTime := (certificate.separatedPairProfileTimeCell_geometry member pair).1.mp selected
    have least := certificate.pairFirstSeparationTime_isLeast pair ⟨time, atTime⟩
    exact certificate.unorderedPairDistance_separation preserved pair
      (Finset.le_sup selected) least.1

/-- The literal profile fiber has a closed left endpoint whenever it is
inhabited. No positive lower bound or initial nonoverlap is needed. -/
theorem separatedProfileFirstTime_isLeast
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (preserved : ExtendedSeparationPreserved certificate)
    {profile : Finset (DistinctParticlePair N)}
    (realized : (certificate.separatedPairProfileTimeCell profile).Nonempty) :
    IsLeast (certificate.separatedPairProfileTimeCell profile)
      (certificate.separatedProfileFirstTime profile) := by
  obtain ⟨time, member⟩ := realized
  exact ⟨certificate.separatedProfileFirstTime_mem preserved member,
    fun _ laterMember => certificate.separatedProfileFirstTime_le_of_mem laterMember⟩

/-- A positive lower endpoint is a genuine first-separation cut, not an
invented cell boundary. The witness is an actual selected physical pair. -/
theorem separatedProfileFirstTime_mem_positiveTransitions
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (preserved : ExtendedSeparationPreserved certificate)
    {profile : Finset (DistinctParticlePair N)} {time : ℝ≥0}
    (member : time ∈ certificate.separatedPairProfileTimeCell profile)
    (positive : 0 < certificate.separatedProfileFirstTime profile) :
    certificate.separatedProfileFirstTime profile ∈ certificate.positivePairTransitionTimes := by
  classical
  have nonempty : profile.Nonempty := by
    by_contra empty
    have equal := Finset.not_nonempty_iff_eq_empty.mp empty
    simp only [separatedProfileFirstTime, equal, Finset.sup_empty, bot_eq_zero,
      lt_self_iff_false] at positive
  obtain ⟨pair, selected, maximum⟩ :=
    Finset.exists_mem_eq_sup profile nonempty certificate.pairFirstSeparationTime
  have atTime := (certificate.separatedPairProfileTimeCell_geometry member pair).1.mp selected
  have ever : ∃ query, epsilon ≤ certificate.unorderedPairDistance pair query := ⟨time, atTime⟩
  have positivePair : 0 < certificate.pairFirstSeparationTime pair := by
    simpa only [separatedProfileFirstTime, maximum] using positive
  apply certificate.mem_positivePairTransitionTimes.mpr
  exact ⟨pair, (certificate.unorderedPairOverlap_iff_lt_first preserved pair ever 0).mpr
    positivePair, ever, maximum.symm⟩

end

end Boltzmann.HardSphere.ExtendedDynamicsCertificate
