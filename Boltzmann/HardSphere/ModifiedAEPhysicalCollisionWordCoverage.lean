module

public import Boltzmann.HardSphere.BareModifiedFiniteHistoryCollisionWord
public import Boltzmann.HardSphere.ExtendedAEFiniteHistoryCoverage
public import Boltzmann.Molecule.PhysicalCollisionWordBranch

/-!
# Exact physical word coverage for arbitrary selected finite histories

Locked source: arXiv:2408.07818v3, Definitions 3.7 and 3.15, Remark 3.16,
Definition 4.3 and the complete Proposition 4.5 proof in Appendix A,
printed pages 27, 29--30, 35 and 186--188. Conjugate the actual collision
word by the original labeling, retaining the initial clock zero and the
actual query clock. Its original physical source, output and exact
strict-past collision count are all derived from the finite certificate.

For a guarded selection with finite histories, ONE initial AE set works
before ALL queries and ALL labelings. Both actual E and T selections of
the corrected Alexander input satisfy this generic theorem. The T case
does not assert the E-only open-gap condition, nor any governing-dependent
source converse, measurable partition, finite fiber bound or integral law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate

open Boltzmann.Molecule Set
open scoped NNReal

noncomputable section

/-- The actual unrestricted word in the SAME physical initial/query
carriers, with its exact strict-past collision count. -/
theorem physicalQuery_unrestrictedPhysicalCollisionWord_of_regularTrajectoryOn
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d M.lineCount epsilon}
    {initial : Configuration d M.lineCount}
    (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
    (labels : NormalizedLineLabeling M) (query : ℝ≥0)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query) :
    ∃ word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2},
      word.length = regular.strictPastCollisionTimeFinset.card ∧
      initial ∈ (definition73PhysicalCollisionWordBranch
        certificate.diameter_positive labels 0 (query : ℝ) word).source ∧
      definition73PhysicalCollisionWordBranch certificate.diameter_positive
        labels 0 (query : ℝ) word initial = certificate.trajectory query := by
  obtain ⟨word, length, admitted, output⟩ :=
    certificate.physicalQuery_unrestrictedCollisionWord_of_regularTrajectoryOn labels query regular
  have chart : definition73PhysicalLineClockMeasurableEquiv labels 0 initial =
      (fun line => initial (labels line)) := by
    funext line
    change Kinetic.freeTransport (-0) (initial (labels line)) = _
    rw [neg_zero, Kinetic.freeTransport_zero]
  refine ⟨word, length, ?_, ?_⟩
  · change definition73PhysicalLineClockMeasurableEquiv labels 0 initial ∈
      (definition73ActualCollisionWordBranch certificate.diameter_positive word).source
    rw [chart]
    exact admitted
  · change (definition73PhysicalLineClockMeasurableEquiv labels (query : ℝ)).symm
      (definition73ActualCollisionWordBranch certificate.diameter_positive word
        (definition73PhysicalLineClockMeasurableEquiv labels 0 initial)) =
          certificate.trajectory query
    rw [chart, output, MeasurableEquiv.symm_apply_apply]

end

end Boltzmann.HardSphere.ModifiedDynamicsCertificate

namespace Boltzmann.HardSphere.ModifiedDynamicsAERealization

open Boltzmann.Molecule MeasureTheory Set
open scoped NNReal

noncomputable section

/-- ONE initial AE set covers ALL queries and original labelings for any
supplied guarded selection with finite actual histories. The word's length
is the actual raw trajectory's strict-past event count, not a free bound. -/
theorem ae_allQueries_physicalCollisionWord_of_finiteCollisions
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    {Pro : ModifiedGoverningProperty d M.lineCount epsilon}
    (realization : ModifiedDynamicsAERealization epsilon Pro)
    (finiteHistory : ∀ initial (outside : initial ∉ realization.exceptional) (query : ℝ≥0),
      (collisionTimesUpTo epsilon (realization.certificate initial outside).trajectory query).Finite) :
    ∀ᵐ initial : Configuration d M.lineCount ∂volume,
      ∀ (query : ℝ≥0) (labels : NormalizedLineLabeling M),
        ∃ word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2},
          word.length =
            (collisionTimesUpTo epsilon
              (fun time => realization.flowMap time initial) query ∩ Iio query).ncard ∧
          initial ∈ (definition73PhysicalCollisionWordBranch he labels 0 (query : ℝ) word).source ∧
          definition73PhysicalCollisionWordBranch he labels 0 (query : ℝ) word initial =
            realization.flowMap query initial := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp realization.exceptional_null]
    with initial outside
  intro query labels
  let certificate := realization.certificate initial outside
  have actualTrajectory : (fun time => realization.flowMap time initial) =
      certificate.trajectory := by
    funext time
    exact realization.flowMapWithFallback_apply_of_not_mem
      (fun _ state => state) time initial outside
  let regular : RegularTrajectoryOn epsilon certificate.trajectory query :=
    ⟨certificate.admissible, finiteHistory initial outside query⟩
  obtain ⟨word, length, admitted, output⟩ :=
    certificate.physicalQuery_unrestrictedPhysicalCollisionWord_of_regularTrajectoryOn
      labels query regular
  refine ⟨word, ?_, admitted, ?_⟩
  · rw [actualTrajectory]
    exact length.trans regular.strictPastCollisionCount_eq_ncard
  · rw [congrFun actualTrajectory query]
    exact output

end

end Boltzmann.HardSphere.ModifiedDynamicsAERealization

namespace Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput

open Boltzmann.Molecule MeasureTheory Set
open scoped NNReal

noncomputable section

/-- T coverage on one initial AE set before ALL queries/labelings. Only
actual collisions occur in the unrestricted word; ignored contacts remain
ignored, and the Definition-4.3 size reading is unchanged. -/
theorem ae_truncated_allQueries_physicalCollisionWord
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    {tau : ℝ≥0} {Lambda Gamma : ℕ} {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d M.lineCount epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context) :
    ∀ᵐ initial : Configuration d M.lineCount ∂volume,
      ∀ (query : ℝ≥0) (labels : NormalizedLineLabeling M),
        ∃ word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2},
          word.length =
            (collisionTimesUpTo epsilon
              (fun time => input.truncatedAERealization.flowMap time initial) query ∩ Iio query).ncard ∧
          initial ∈ (definition73PhysicalCollisionWordBranch he labels 0 (query : ℝ) word).source ∧
          definition73PhysicalCollisionWordBranch he labels 0 (query : ℝ) word initial =
            input.truncatedAERealization.flowMap query initial := by
  exact input.truncatedAERealization.ae_allQueries_physicalCollisionWord_of_finiteCollisions
    he (fun initial outside query =>
      input.truncated_finiteCollisions_off_exceptional initial outside query)

/-- The same generic unrestricted coverage for E. Its stronger open-gap
coverage remains separate and is not needed for this corollary. -/
theorem ae_extended_allQueries_physicalCollisionWord
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    {tau : ℝ≥0} {Lambda Gamma : ℕ} {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d M.lineCount epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context) :
    ∀ᵐ initial : Configuration d M.lineCount ∂volume,
      ∀ (query : ℝ≥0) (labels : NormalizedLineLabeling M),
        ∃ word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2},
          word.length =
            (collisionTimesUpTo epsilon
              (fun time => input.extendedAERealization.flowMap time initial) query ∩ Iio query).ncard ∧
          initial ∈ (definition73PhysicalCollisionWordBranch he labels 0 (query : ℝ) word).source ∧
          definition73PhysicalCollisionWordBranch he labels 0 (query : ℝ) word initial =
            input.extendedAERealization.flowMap query initial := by
  exact input.extendedAERealization.ae_allQueries_physicalCollisionWord_of_finiteCollisions
    he (fun initial outside query =>
      input.extended_finiteCollisions_off_exceptional initial outside query)

end

end Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput
