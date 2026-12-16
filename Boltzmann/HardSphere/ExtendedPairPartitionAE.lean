module

public import Boltzmann.HardSphere.ExtendedPairTransitionTimes
public import Boltzmann.HardSphere.ExtendedSeparatedPairProfiles
public import Boltzmann.HardSphere.ExtendedPairSeparationAE

/-!
# Actual finite E pair-transition partitions on one initial AE domain

Locked source: arXiv:2408.07818v3, the printed page-5 exception
convention, Remark 4.2 and the COMPLETE proof of Proposition 4.5(6)
in Appendix A, printed pages 35 and 186--188.

The proved guarded E separation theorem supplies the hypothesis of the
actual first-transition construction. ONE initial AE set gives ONE
finite cut set before ALL raw fallback choices. Its cardinal is at most
the number of original unordered distinct physical pairs. Every cut is
positive and is a genuine contact of an initially overlapping pair.

The overlap status of EVERY original ordered distinct particle pair is
constant whenever (start,time] contains no cut. Both outer cells remain,
the starting time may itself be a cut, and the endpoint convention keeps
the actual change at a cut. Fallbacks need not be measurable or physical
on the initial exceptional set. No new finite-history, geometric contact,
initial nonoverlap, BFK or selected-oracle premise is added.

This is the actual finite-transition partition, not a proof that the
number of all cells is bounded by the number of cuts. No cut-time
collision is discarded, and no subcollection-billiard or collision-count
bound is asserted. On the SAME type of initial AE domain, every E
certificate has at most N.choose 2 nonempty realized separated-pair
profiles, and every actual collision lies in that finite carrier.
The empty profile has no collision, including at time zero or a cut.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput

open MeasureTheory Set
open scoped NNReal

noncomputable section

/-- ONE actual positive cut set works before ALL raw fallback choices,
all physical pairs and all time intervals on the SAME initial AE domain.
Every cut has a genuine initially-overlapping physical contact witness. -/
theorem ae_allFallbacks_exists_finitePairTransitionPartition
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d N epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context) :
    ∀ᵐ initial : Configuration d N ∂volume,
      ∃ cuts : Finset ℝ≥0, cuts.card ≤ N.choose 2 ∧
        (∀ cut ∈ cuts, 0 < cut) ∧
        ∀ fallback : ℝ≥0 → Configuration d N → Configuration d N,
          (∀ (start time : ℝ≥0), start ≤ time →
            Disjoint (cuts : Set ℝ≥0) (Ioc start time) →
            ∀ first second : Fin N, first ≠ second →
              (dist
                (position (input.extendedAERealization.flowMapWithFallback fallback start initial first))
                (position (input.extendedAERealization.flowMapWithFallback fallback start initial second)) <
                  epsilon ↔
               dist
                (position (input.extendedAERealization.flowMapWithFallback fallback time initial first))
                (position (input.extendedAERealization.flowMapWithFallback fallback time initial second)) <
                  epsilon)) ∧
          (∀ cut ∈ cuts, ∃ first second : Fin N, first ≠ second ∧
            dist (position (initial first)) (position (initial second)) < epsilon ∧
            dist
              (position (input.extendedAERealization.flowMapWithFallback fallback cut initial first))
              (position (input.extendedAERealization.flowMapWithFallback fallback cut initial second)) =
                epsilon) := by
  filter_upwards [input.ae_allExtendedCertificates_separationPreserved,
    measure_eq_zero_iff_ae_notMem.mp input.exceptional_null]
    with initial invariant outside
  let certificate := input.extendedCertificate initial outside
  have preserved := invariant certificate
  refine ⟨certificate.positivePairTransitionTimes,
    certificate.card_positivePairTransitionTimes_le, ?_, ?_⟩
  · intro cut member
    exact (certificate.positivePairTransitionTimes_spec preserved member).1
  · intro fallback
    have selected (time : ℝ≥0) :
        input.extendedAERealization.flowMapWithFallback fallback time initial =
          certificate.trajectory time :=
      input.extendedAERealization.flowMapWithFallback_apply_of_not_mem
        fallback time initial outside
    constructor
    · intro start time ordered noTransition first second different
      rw [selected start, selected time]
      exact certificate.unorderedPairOverlap_iff_of_noTransition
        preserved ordered noTransition (distinctParticlePair first second different)
    · intro cut member
      obtain ⟨_positive, pair, initialOverlap, contact, _firstTime⟩ :=
        certificate.positivePairTransitionTimes_spec preserved member
      obtain ⟨⟨first, second⟩, represented⟩ := Sym2.mk_surjective pair.1
      have different : first ≠ second := by
        have notDiag := pair.2
        rw [← represented] at notDiag
        simpa only [Function.uncurry, Sym2.mk_isDiag_iff] using notDiag
      have pairEqual : pair = distinctParticlePair first second different :=
        Subtype.ext represented.symm
      rw [pairEqual] at initialOverlap contact
      refine ⟨first, second, different, ?_, ?_⟩
      · simpa only [ExtendedDynamicsCertificate.unorderedPairDistance_distinctParticlePair,
          certificate.initial] using initialOverlap
      · rw [selected cut]
        exact contact

/-- ONE initial AE domain precedes ALL E certificates, times and actual
collisions. The exact nonempty profile count retains every collision,
including at zero and at another pair's first-separation cut. An empty
profile is proved collision-free, not omitted by a cell convention. -/
theorem ae_allExtendedCertificates_finiteCollisionBearingProfiles
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d N epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context) :
    ∀ᵐ initial : Configuration d N ∂volume,
      ∀ certificate : ExtendedDynamicsCertificate epsilon initial,
        certificate.realizedNonemptySeparatedPairProfiles.card ≤ N.choose 2 ∧
        (∀ (time : ℝ≥0) (first second : Fin N) (normal : Velocity d),
          CollisionAtPair epsilon certificate.trajectory time first second normal →
          certificate.separatedPairProfile time ∈
            certificate.realizedNonemptySeparatedPairProfiles) ∧
        (∀ time : ℝ≥0, certificate.separatedPairProfile time = ∅ →
          ¬CollisionAt epsilon certificate.trajectory time) := by
  filter_upwards [input.ae_allExtendedCertificates_separationPreserved]
    with initial invariant
  intro certificate
  refine ⟨certificate.card_realizedNonemptySeparatedPairProfiles_le
    (invariant certificate), ?_, ?_⟩
  · intro time first second normal collision
    exact certificate.separatedPairProfile_mem_realizedNonempty_of_collisionAtPair collision
  · intro time empty collision
    obtain ⟨first, second, normal, actual⟩ := collision
    have nonempty := certificate.separatedPairProfile_nonempty_of_collisionAtPair actual
    simp only [empty, Finset.not_nonempty_empty] at nonempty

end

end Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput
