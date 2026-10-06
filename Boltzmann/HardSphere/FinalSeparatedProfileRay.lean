module

public import Boltzmann.HardSphere.SeparatedProfileFirstTime

/-!
# The actual last transition and complete final profile ray

Locked source: arXiv:2408.07818v3, Remark 4.2 and the COMPLETE
Proposition 4.5(6) proof in Appendix A, printed pages 187--188.
The maximum of the actual positive pair-transition carrier is zero
when the carrier is empty. From that time onward, the actual separated
profile is constant forever. Its literal first time is exactly that
maximum, and its entire time fiber is the closed final ray.

This identifies the previously retained final region explicitly; it
does not assert that every pair eventually separates, that the final
profile is nonempty, or that its number of collisions is bounded.
No next transition or fictitious infinity time is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ExtendedDynamicsCertificate

open Set
open scoped NNReal

noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N}

/-- The literal last positive first-separation time, or zero when there
is no positive transition. This is not a last collision time. -/
def lastPairTransitionTime
    (certificate : ExtendedDynamicsCertificate epsilon initial) : ℝ≥0 :=
  certificate.positivePairTransitionTimes.sup id

/-- Every recorded positive cut is bounded by their actual maximum. -/
theorem le_lastPairTransitionTime
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    {cut : ℝ≥0} (member : cut ∈ certificate.positivePairTransitionTimes) :
    cut ≤ certificate.lastPairTransitionTime :=
  Finset.le_sup (f := id) member

/-- The SAME actual physical-pair profile persists for the complete
unbounded future, including the last cut and the no-positive-cut case. -/
theorem separatedPairProfile_eq_last_of_le
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (preserved : ExtendedSeparationPreserved certificate)
    {time : ℝ≥0} (after : certificate.lastPairTransitionTime ≤ time) :
    certificate.separatedPairProfile time =
      certificate.separatedPairProfile certificate.lastPairTransitionTime := by
  have noCut : Disjoint (certificate.positivePairTransitionTimes : Set ℝ≥0)
      (Ioc certificate.lastPairTransitionTime time) := by
    apply Set.disjoint_left.mpr
    intro cut member between
    exact (not_le_of_gt between.1) (certificate.le_lastPairTransitionTime member)
  ext pair
  rw [certificate.mem_separatedPairProfile, certificate.mem_separatedPairProfile]
  have overlap := certificate.unorderedPairOverlap_iff_of_noTransition
    preserved after noCut pair
  simpa only [not_lt] using (not_congr overlap).symm

/-- The actual final profile starts EXACTLY at the last positive cut
(or zero), not merely at some unspecified later stabilization time. -/
theorem separatedProfileFirstTime_lastProfile
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (preserved : ExtendedSeparationPreserved certificate) :
    certificate.separatedProfileFirstTime
        (certificate.separatedPairProfile certificate.lastPairTransitionTime) =
      certificate.lastPairTransitionTime := by
  classical
  apply le_antisymm
  · exact certificate.separatedProfileFirstTime_le_of_mem (show
      certificate.lastPairTransitionTime ∈ certificate.separatedPairProfileTimeCell
        (certificate.separatedPairProfile certificate.lastPairTransitionTime) from rfl)
  · by_cases positive : 0 < certificate.lastPairTransitionTime
    · have nonempty : certificate.positivePairTransitionTimes.Nonempty := by
        by_contra empty
        have equal := Finset.not_nonempty_iff_eq_empty.mp empty
        simp only [lastPairTransitionTime, equal, Finset.sup_empty, bot_eq_zero,
          lt_self_iff_false] at positive
      obtain ⟨cut, member, maximum⟩ :=
        Finset.exists_mem_eq_sup certificate.positivePairTransitionTimes nonempty id
      have lastIsCut : certificate.lastPairTransitionTime ∈
          certificate.positivePairTransitionTimes := by
        change certificate.positivePairTransitionTimes.sup id ∈ _
        rw [maximum]
        exact member
      obtain ⟨_positive, pair, _initialOverlap, contact, firstTime⟩ :=
        certificate.positivePairTransitionTimes_spec preserved lastIsCut
      have selected : pair ∈ certificate.separatedPairProfile certificate.lastPairTransitionTime :=
        (certificate.mem_separatedPairProfile _ pair).mpr contact.ge
      calc
        certificate.lastPairTransitionTime = certificate.pairFirstSeparationTime pair :=
          firstTime.symm
        _ ≤ certificate.separatedProfileFirstTime
            (certificate.separatedPairProfile certificate.lastPairTransitionTime) :=
          Finset.le_sup selected
    · have zero : certificate.lastPairTransitionTime = 0 :=
        le_antisymm (le_of_not_gt positive) bot_le
      rw [zero]
      exact bot_le

/-- The final cell is the exact closed ray, not only a future subset of
the cell. The initial no-transition case and every lower-boundary event remain. -/
theorem finalSeparatedPairProfileTimeCell_eq_Ici
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (preserved : ExtendedSeparationPreserved certificate) :
    certificate.separatedPairProfileTimeCell
        (certificate.separatedPairProfile certificate.lastPairTransitionTime) =
      Ici certificate.lastPairTransitionTime := by
  ext time
  constructor
  · intro member
    have after := certificate.separatedProfileFirstTime_le_of_mem member
    rw [certificate.separatedProfileFirstTime_lastProfile preserved] at after
    exact after
  · intro after
    exact certificate.separatedPairProfile_eq_last_of_le preserved after

end

end Boltzmann.HardSphere.ExtendedDynamicsCertificate
