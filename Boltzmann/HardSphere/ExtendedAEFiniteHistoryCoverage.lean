module

public import Boltzmann.HardSphere.ModifiedDynamicsAERealization
public import Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput
public import Boltzmann.HardSphere.BareExtendedFiniteHistoryCollisionWord
public import Boltzmann.Molecule.PhysicalOpenGapCollisionWordBranch

/-!
# Genuine finite-word coverage with only AE-selected E-trajectories

Locked source: arXiv:2408.07818v3, Remark 3.16, Proposition 4.5(1)
and the complete proof of Proposition 4.5 in Appendix A, printed
pages 30, 35--36 and 186--188. Convert the corrected Alexander input's
good-domain E/T certificates into the exact generic AE realizations.
Their common exceptional set and selected certificates are unchanged.

For E-dynamics, actual bounded-horizon finiteness constructs a genuine
word at every query. Its length is the literal strict-past collision
count of the totalized raw trajectory, and its physical output is the
selected raw query. ONE initial AE set precedes all queries and labels.
No certificate is required on exceptional inputs; the raw identity
fallback there carries no dynamical interpretation.

This is a one-way branch coverage result conditional on the source
Alexander input, not an existence proof for that input, measurable flow,
branch converse/partition, separation or integral identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput

open Boltzmann.Molecule MeasureTheory Set
open scoped NNReal

noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
  {reading : Definition43ClusterSizeReading}
  {context : Definition43TruncationContext d N epsilon tau Lambda Gamma}

/-- Preserve the exact common null set and selected E-certificates of the
source input; there is no new selection or bad-state certification. -/
def extendedAERealization
    (input : Proposition45AlexanderAERegularityInput reading context) :
    ModifiedDynamicsAERealization epsilon (extendedGoverningProperty d N epsilon) where
  exceptional := input.exceptional
  exceptional_null := input.exceptional_null
  certificate := input.extendedCertificate

/-- The T-realization uses the SAME exceptional set and the original
explicit Definition-4.3 size reading, without a total certificate. -/
def truncatedAERealization
    (input : Proposition45AlexanderAERegularityInput reading context) :
    ModifiedDynamicsAERealization epsilon (definition43GoverningProperty reading context) where
  exceptional := input.exceptional
  exceptional_null := input.exceptional_null
  certificate := input.truncatedCertificate

/-- Actual selected E-queries admit exact physical open-gap words on ONE
initial AE set before all queries and labels. No total certified
realization, associated molecule reduction or new regularity field occurs. -/
theorem ae_extended_allQueries_physicalOpenGapCollisionBranch
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    {tau : ℝ≥0} {Lambda Gamma : ℕ} {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d M.lineCount epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context) :
    ∀ᵐ initial : Configuration d M.lineCount ∂volume,
      ∀ (query : ℝ≥0) (labels : NormalizedLineLabeling M),
        ∃ word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2},
          word.length =
            (collisionTimesUpTo epsilon
              (fun time => input.extendedAERealization.flowMap time initial) query ∩
                Iio query).ncard ∧
          initial ∈ (definition73PhysicalOpenGapCollisionWordBranch
            he labels 0 (query : ℝ) word).source ∧
          definition73PhysicalOpenGapCollisionWordBranch he labels 0 (query : ℝ) word initial =
            input.extendedAERealization.flowMap query initial := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp input.exceptional_null]
    with initial outside
  intro query labels
  let certificate := input.extendedCertificate initial outside
  have actualTrajectory : (fun time => input.extendedAERealization.flowMap time initial) =
      certificate.trajectory := by
    funext time
    exact input.extendedAERealization.flowMapWithFallback_apply_of_not_mem
      (fun _ state => state) time initial outside
  let regular : RegularTrajectoryOn epsilon certificate.trajectory query :=
    ⟨certificate.admissible, input.extended_finiteCollisions_off_exceptional initial outside query⟩
  obtain ⟨word, length, gate, output⟩ :=
    ExtendedDynamicsCertificate.physicalQuery_collisionWord_of_regularTrajectoryOn
      certificate labels query regular
  have chart : definition73PhysicalLineClockMeasurableEquiv labels 0 initial =
      (fun line => initial (labels line)) := by
    funext line
    change Kinetic.freeTransport (-0) (initial (labels line)) = _
    rw [neg_zero, Kinetic.freeTransport_zero]
  refine ⟨word, ?_, ?_, ?_⟩
  · rw [actualTrajectory]
    exact length.trans regular.strictPastCollisionCount_eq_ncard
  · rw [definition73PhysicalOpenGapCollisionWordBranch_source]
    change definition73ActualCollisionWordOpenGapGate he
      word 0 (query : ℝ) (definition73PhysicalLineClockMeasurableEquiv labels 0 initial)
    rw [chart]
    exact gate
  · rw [congrFun actualTrajectory query]
    change (definition73PhysicalLineClockMeasurableEquiv labels (query : ℝ)).symm
      (definition73ActualCollisionWordBranch he word
        (definition73PhysicalLineClockMeasurableEquiv labels 0 initial)) =
          certificate.trajectory query
    rw [chart, output, MeasurableEquiv.symm_apply_apply]

end

end Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput
