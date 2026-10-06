module

public import Boltzmann.HardSphere.Section15CausalCanonicalWord
public import Boltzmann.HardSphere.ModifiedDynamicsAERealization
public import Boltzmann.Molecule.Section15CausalPhysicalWordBranch

/-!
# Actual physical source coverage for the causal collision-history rule

Source: arXiv:2408.07818v3, Definitions 3.15 and 4.3 and Appendix A,
printed pages 29--30, 35 and 187--188. The SAME canonical actual word
belongs to the cap-qualified physical branch and returns the original
incoming query configuration. No phase coordinates, clock or particle
label are replaced. This also gives ONE initial full-volume set before
ALL queries, labels and raw fallback choices for an explicitly supplied
AE realization with finite histories on its good domain.

This constructs source coverage, not a realization, uniqueness, a
measurable flow or the physical error identity (3.20). In particular no
certificate is assigned to a bad initial configuration. Finiteness and
AE certificate existence remain explicit independent upstream inputs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate

open Boltzmann.Molecule MeasureTheory Set
open scoped NNReal

noncomputable section

/-- The actual canonical causal word covers the original physical state,
with the literal strict-past length and unchanged incoming query output. -/
theorem section15_canonical_causal_physical_source_output
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {initial : Configuration d M.lineCount}
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (certificate : ModifiedDynamicsCertificate epsilon
      (section15CausalHistoryGoverning reading Lambda Gamma) initial)
    (labels : NormalizedLineLabeling M) {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query) :
    let word := regular.strictPastCanonicalCollisionLineWord labels
    let branch := section15CausalPhysicalWordBranch certificate.diameter_positive
      reading Lambda Gamma labels 0 (query : ℝ) word []
    word.length = regular.strictPastCollisionCount ∧
      initial ∈ branch.source ∧ branch initial = certificate.trajectory query := by
  have chart : definition73PhysicalLineClockMeasurableEquiv labels 0 initial =
      (fun line => initial (labels line)) := by
    funext line
    change Kinetic.freeTransport (-0) (initial (labels line)) = _
    rw [neg_zero, Kinetic.freeTransport_zero]
  refine ⟨regular.strictPastCanonicalCollisionLineWord_length labels, ?_, ?_⟩
  · rw [section15CausalPhysicalWordBranch_source]
    change section15CausalWordGate _ _ _ _ _ _ _ _
      (definition73PhysicalLineClockMeasurableEquiv labels 0 initial)
    rw [chart]
    exact certificate.section15_canonical_causal_word_gate reading Lambda Gamma labels regular
  · change (definition73PhysicalLineClockMeasurableEquiv labels (query : ℝ)).symm
      (definition73ActualCollisionWordBranch certificate.diameter_positive
        (regular.strictPastCanonicalCollisionLineWord labels)
        (definition73PhysicalLineClockMeasurableEquiv labels 0 initial)) = _
    rw [chart, (certificate.physicalQuery_canonicalCollisionWord_of_regularTrajectoryOn
      labels query regular).2.1, MeasurableEquiv.symm_apply_apply]

end

end Boltzmann.HardSphere.ModifiedDynamicsCertificate

namespace Boltzmann.HardSphere.ModifiedDynamicsAERealization

open Boltzmann.Molecule MeasureTheory Set
open scoped NNReal

noncomputable section

/-- ONE initial AE set covers every query and every raw fallback by the
actual causal physical word. No exceptional input is certified. -/
theorem section15_ae_allQueries_allFallbacks_causal_physical_source_output
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (realization : ModifiedDynamicsAERealization epsilon
      (section15CausalHistoryGoverning reading Lambda Gamma))
    (finiteHistory : ∀ initial (outside : initial ∉ realization.exceptional) (query : ℝ≥0),
      (collisionTimesUpTo epsilon (realization.certificate initial outside).trajectory query).Finite) :
    ∀ᵐ initial : Configuration d M.lineCount ∂volume,
      ∀ (query : ℝ≥0) (labels : NormalizedLineLabeling M)
        (fallback : ℝ≥0 → Configuration d M.lineCount → Configuration d M.lineCount),
        ∃ word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2},
          word.length = (collisionTimesUpTo epsilon
            (fun time => realization.flowMapWithFallback fallback time initial) query ∩
              Iio query).ncard ∧
          initial ∈ (section15CausalPhysicalWordBranch he reading Lambda Gamma
            labels 0 (query : ℝ) word []).source ∧
          section15CausalPhysicalWordBranch he reading Lambda Gamma
            labels 0 (query : ℝ) word [] initial =
              realization.flowMapWithFallback fallback query initial := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp realization.exceptional_null]
    with initial outside
  intro query labels fallback
  let certificate := realization.certificate initial outside
  let regular : RegularTrajectoryOn epsilon certificate.trajectory query :=
    ⟨certificate.admissible, finiteHistory initial outside query⟩
  have actualTrajectory : (fun time => realization.flowMapWithFallback fallback time initial) =
      certificate.trajectory := by
    funext time
    exact realization.flowMapWithFallback_apply_of_not_mem fallback time initial outside
  have covered := certificate.section15_canonical_causal_physical_source_output
    reading Lambda Gamma labels regular
  refine ⟨regular.strictPastCanonicalCollisionLineWord labels, ?_, covered.2.1, ?_⟩
  · rw [actualTrajectory]
    exact covered.1.trans regular.strictPastCollisionCount_eq_ncard
  · rw [congrFun actualTrajectory query]
    exact covered.2.2

end

end Boltzmann.HardSphere.ModifiedDynamicsAERealization
