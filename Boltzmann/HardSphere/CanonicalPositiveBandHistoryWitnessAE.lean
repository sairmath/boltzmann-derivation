module

public import Boltzmann.HardSphere.CanonicalPositiveBandHistoryWitness
public import Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput

/-!
# One original full-volume set of actual positive-band history witnesses

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and
3.15--3.17 including COMPLETE Footnote 6, Remark 3.16, Proposition
4.5(1) and its COMPLETE Appendix A proof, printed pages 27--30, 35
and 186--188. The supplied genuine Alexander AE input already has one
common exceptional set and selected finite histories for E and T.

On that SAME exceptional complement, actual same-rule well-definedness
transfers selected finite-horizon collision sets to EVERY certificate.
Each certificate and query therefore has a derived regularity witness
before ALL positive layer counts, physical widths and literal band proofs.
The existing constructed positive-band view then has a genuine semantic
history-reduction witness, with no supplied reduction or label alignment.

The T context and its size reading remain unchanged; the physical width
of a displayed reduction may be chosen independently of the width in that
governing context. No governing-rule equality between these widths is
asserted. Each witness uses the actual incoming free continuation and
reproduces the entire original closed history. Original query collisions,
zero collisions and closed grid ties are not excluded.

Only the original common null set is removed. Fixed-time collision-null
fields are unused, and there is no intersection of time-indexed AE sets.
No selected-oracle identification, uniqueness of molecule data, zero-layer
first-band repair, measurability or unconditional Alexander theorem is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule MeasureTheory
open scoped NNReal

noncomputable section

/-- Actual SAME-rule uniqueness transfers the selected finite collision
set; admissibility belongs to the competing certificate itself. -/
private theorem positiveBandRegularTrajectoryOn_of_sameRule_unique
    {d N : ℕ} {epsilon : ℝ} {Pro : ModifiedGoverningProperty d N epsilon}
    {initial : Configuration d N} {query : ℝ≥0}
    (certificate selected : ModifiedDynamicsCertificate epsilon Pro initial)
    (wellDefined : ModifiedDynamicsWellDefinedAt epsilon Pro initial)
    (finiteHistory : (collisionTimesUpTo epsilon selected.trajectory query).Finite) :
    RegularTrajectoryOn epsilon certificate.trajectory query := by
  obtain ⟨reference, identifies⟩ := wellDefined
  have sameTrajectory : certificate.trajectory = selected.trajectory :=
    (identifies certificate).trans (identifies selected).symm
  refine ⟨certificate.admissible, ?_⟩
  rw [sameTrajectory]
  exact finiteHistory

namespace Proposition45AlexanderAERegularityInput

/-- ONE original initial AE set precedes BOTH dynamics, ALL same-rule
certificates and queries, and ALL positive prescribed bands. For each
certificate/query the SAME derived regularity witness determines every
literal canonical positive view appearing in the conclusion. -/
theorem ae_allCertificates_allQueries_positiveBandHistoryWitnesses
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d N epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context) :
    ∀ᵐ initial : Configuration d N ∂volume,
      (∀ (certificate : ExtendedDynamicsCertificate epsilon initial) (query : ℝ≥0),
        ∃ regular : RegularTrajectoryOn epsilon certificate.trajectory query,
          ∀ (ell : ℕ) (ellPositive : 1 ≤ ell) (width : PositiveLayerWidth)
            (band : InPrescribedLayerBand ell width.1 query),
            Nonempty (Definition43HistoryReductionWitness (tau := width.1)
              (certificate.history query)
              (.positiveLayers (certificate.strictPastCollisionWordPositiveBandView
                regular ell ellPositive width band)))) ∧
      (∀ (certificate : Definition43TruncatedDynamicsCertificate reading context initial)
        (query : ℝ≥0),
        ∃ regular : RegularTrajectoryOn epsilon certificate.trajectory query,
          ∀ (ell : ℕ) (ellPositive : 1 ≤ ell) (width : PositiveLayerWidth)
            (band : InPrescribedLayerBand ell width.1 query),
            Nonempty (Definition43HistoryReductionWitness (tau := width.1)
              (certificate.history query)
              (.positiveLayers (certificate.strictPastCollisionWordPositiveBandView
                regular ell ellPositive width band)))) := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp input.exceptional_null]
    with initial outside
  constructor
  · intro certificate query
    let regular : RegularTrajectoryOn epsilon certificate.trajectory query :=
      positiveBandRegularTrajectoryOn_of_sameRule_unique certificate
        (input.extendedCertificate initial outside)
        (input.extended_wellDefined_off_exceptional initial outside)
        (input.extended_finiteCollisions_off_exceptional initial outside query)
    refine ⟨regular, ?_⟩
    intro ell ellPositive width band
    exact ⟨certificate.strictPastCollisionWordPositiveBandHistoryWitness
      regular ell ellPositive width band⟩
  · intro certificate query
    let regular : RegularTrajectoryOn epsilon certificate.trajectory query :=
      positiveBandRegularTrajectoryOn_of_sameRule_unique certificate
        (input.truncatedCertificate initial outside)
        (input.truncated_wellDefined_off_exceptional initial outside)
        (input.truncated_finiteCollisions_off_exceptional initial outside query)
    refine ⟨regular, ?_⟩
    intro ell ellPositive width band
    exact ⟨certificate.strictPastCollisionWordPositiveBandHistoryWitness
      regular ell ellPositive width band⟩

end Proposition45AlexanderAERegularityInput

end

end Boltzmann.HardSphere
