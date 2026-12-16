module

public import Boltzmann.HardSphere.BareExtendedFiniteHistoryCollisionWord
public import Boltzmann.HardSphere.Proposition45
public import Boltzmann.Molecule.PhysicalOpenGapCollisionWordBranch

/-!
# Actual selected E-flow branch coverage from the unchanged Alexander input

Locked source: arXiv:2408.07818v3, Definition 4.1 and the complete proof
of Proposition 4.5 in Appendix A, printed pages 35 and 186--188.
Use ONLY the existing Alexander input's common null set and actual
bounded-horizon collision finiteness for its selected E-realization.
For every initial state outside that set, the bare finite-history word
constructor applies at every original query and every physical labeling.

Consequently ONE initial AE set precedes ALL nonnegative query times and
ALL original label choices. The resulting genuine physical open-gap word
branch contains that initial state and has exactly the selected E-query
output. Its word length is the cardinality of the literal actual collision
set strictly before the query; a query-time collision remains incoming.

No associated molecule reduction, separation claim, BFK subcollection
extension, additional Alexander field, exceptional-time union or
measurable trajectory selection is assumed. This is one-way actual
selected-flow coverage by genuine branches, not their converse, a
disjoint partition, measurability of the selected flow, an integral law,
or the whole Proposition 4.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition45AlexanderRegularityInput

open Boltzmann.Molecule MeasureTheory Set
open scoped NNReal

noncomputable section

/-- The existing Alexander finite-horizon input gives genuine physical
branch coverage of its selected E-flow, uniformly over all queries and
labels after ONE initial AE quantifier. The collision count is exact. -/
theorem ae_extended_allQueries_physicalOpenGapCollisionBranch
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d M.lineCount epsilon tau Lambda Gamma}
    {extended : ExtendedDynamicsRealization d M.lineCount epsilon}
    {truncated : Definition43TruncatedDynamicsRealization reading context}
    (input : Proposition45AlexanderRegularityInput reading context extended truncated) :
    ∀ᵐ initial : Configuration d M.lineCount ∂volume,
      ∀ (query : ℝ≥0) (labels : NormalizedLineLabeling M),
        ∃ word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2},
          word.length =
            (collisionTimesUpTo epsilon (extended.certificate initial).trajectory query ∩
              Iio query).ncard ∧
          initial ∈ (definition73PhysicalOpenGapCollisionWordBranch
            (extended.certificate initial).diameter_positive labels 0 (query : ℝ) word).source ∧
          definition73PhysicalOpenGapCollisionWordBranch
            (extended.certificate initial).diameter_positive labels 0 (query : ℝ) word initial =
              extendedFlowMap extended query initial := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp input.exceptional_null]
    with initial outside
  intro query labels
  let certificate := extended.certificate initial
  let regular : RegularTrajectoryOn epsilon certificate.trajectory query :=
    ⟨certificate.admissible, input.extended_finiteCollisions_off_exceptional initial outside query⟩
  obtain ⟨word, length, gate, output⟩ :=
    ExtendedDynamicsCertificate.physicalQuery_collisionWord_of_regularTrajectoryOn
      certificate labels query regular
  have count : word.length =
      (collisionTimesUpTo epsilon certificate.trajectory query ∩ Iio query).ncard :=
    length.trans regular.strictPastCollisionCount_eq_ncard
  have chart : definition73PhysicalLineClockMeasurableEquiv labels 0 initial =
      (fun line => initial (labels line)) := by
    funext line
    change Kinetic.freeTransport (-0) (initial (labels line)) = _
    rw [neg_zero, Kinetic.freeTransport_zero]
  refine ⟨word, count, ?_, ?_⟩
  · rw [definition73PhysicalOpenGapCollisionWordBranch_source]
    change definition73ActualCollisionWordOpenGapGate certificate.diameter_positive
      word 0 (query : ℝ) (definition73PhysicalLineClockMeasurableEquiv labels 0 initial)
    rw [chart]
    exact gate
  · change (definition73PhysicalLineClockMeasurableEquiv labels (query : ℝ)).symm
      (definition73ActualCollisionWordBranch certificate.diameter_positive word
        (definition73PhysicalLineClockMeasurableEquiv labels 0 initial)) =
          certificate.trajectory query
    rw [chart, output, MeasurableEquiv.symm_apply_apply]

end

end Boltzmann.HardSphere.Proposition45AlexanderRegularityInput
