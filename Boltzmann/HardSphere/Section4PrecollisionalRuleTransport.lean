module

public import Boltzmann.HardSphere.FiniteHorizonGoverningAgreement

/-!
# Finite-horizon comparison from the actual source pre-collisional histories

Source: arXiv:2408.07818v3, Definition 3.15(2), Remark 3.16 and
Proposition 4.7, printed pages 30 and 36. Only physically pre-collisional
pairs read a governing Boolean. Consequently a supplied genuine
certificate changes governing rule if the two Booleans agree on those
pairs along THAT certificate, not on every hypothetical history.

The finite-horizon theorem needs this actual-source agreement only
strictly before the query. It certifies the incoming free continuation
with the target cutoff rule and applies proved finite-history uniqueness.
Both original terminal events are allowed. No AE theorem, oracle,
assumed trajectory equality, or all-history rule agreement is used.

This is an upstream comparison theorem, not Proposition 4.7: deriving
the displayed actual-source gate agreement from the original cap-good
domain and connecting that domain to the chosen rule remain obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate

open scoped NNReal
noncomputable section

/-- A source certificate is also a certificate of the target rule whenever
the rules agree on its actual pre-collisional histories. -/
def changeGoverningPropertyOnPrecollisionalHistory
    {d N : ℕ} {epsilon : ℝ}
    {sourceProperty targetProperty : ModifiedGoverningProperty d N epsilon}
    {initial : Configuration d N}
    (source : ModifiedDynamicsCertificate epsilon sourceProperty initial)
    (agreement : ∀ (time : ℝ≥0) (pair : DistinctParticlePair N),
      ParticlePairPrecollisionalAt epsilon source.trajectory time pair →
        sourceProperty time (source.history time) pair =
          targetProperty time (source.history time) pair) :
    ModifiedDynamicsCertificate epsilon targetProperty initial where
  dimension_at_least_two := source.dimension_at_least_two
  diameter_positive := source.diameter_positive
  trajectory := source.trajectory
  admissible := source.admissible
  initial := source.initial
  collision_iff_enabled := by
    intro time pair
    change ParticlePairCollisionAt epsilon source.trajectory time pair ↔
      ParticlePairPrecollisionalAt epsilon source.trajectory time pair ∧
        targetProperty time (source.history time) pair = true
    rw [source.pairCollision_iff]
    apply and_congr_right
    intro pre
    rw [agreement time pair pre]
  freeFlight := by
    intro particle time notEnabled
    apply source.freeFlight particle time
    rintro ⟨partner, different, pre, enabled⟩
    apply notEnabled
    refine ⟨partner, different, pre, ?_⟩
    change targetProperty time (source.history time)
      (distinctParticlePair particle partner different) = true
    rw [← agreement time (distinctParticlePair particle partner different) pre]
    exact enabled

@[simp]
theorem changeGoverningPropertyOnPrecollisionalHistory_trajectory
    {d N : ℕ} {epsilon : ℝ}
    {sourceProperty targetProperty : ModifiedGoverningProperty d N epsilon}
    {initial : Configuration d N}
    (source : ModifiedDynamicsCertificate epsilon sourceProperty initial)
    (agreement : ∀ (time : ℝ≥0) (pair : DistinctParticlePair N),
      ParticlePairPrecollisionalAt epsilon source.trajectory time pair →
        sourceProperty time (source.history time) pair =
          targetProperty time (source.history time) pair) :
    (source.changeGoverningPropertyOnPrecollisionalHistory agreement).trajectory =
      source.trajectory := rfl

/-- Source-only pre-collisional agreement before the query determines the
entire incoming prefix of any second actual finite certificate from the
same initial state. No agreement on unrelated histories is required. -/
theorem prefixEquivalent_of_finiteCollisions_of_sourcePrecollisionalAgreement
    {d N : ℕ} {epsilon : ℝ}
    {Pro Que : ModifiedGoverningProperty d N epsilon}
    {sourceInitial targetInitial : Configuration d N}
    (source : ModifiedDynamicsCertificate epsilon Pro sourceInitial)
    (target : ModifiedDynamicsCertificate epsilon Que targetInitial)
    (initialEq : sourceInitial = targetInitial) (query : ℝ≥0)
    (sourceFinite : (collisionTimesUpTo epsilon source.trajectory query).Finite)
    (targetFinite : (collisionTimesUpTo epsilon target.trajectory query).Finite)
    (agreement : ∀ (time : ℝ≥0), time < query →
      ∀ (pair : DistinctParticlePair N),
        ParticlePairPrecollisionalAt epsilon source.trajectory time pair →
          Pro time (source.history time) pair = Que time (source.history time) pair) :
    TrajectoryPrefixEquivalent query source.trajectory target.trajectory := by
  let sourceRegular : RegularTrajectoryOn epsilon source.trajectory query :=
    ⟨source.admissible, sourceFinite⟩
  let targetRegular : RegularTrajectoryOn epsilon target.trajectory query :=
    ⟨target.admissible, targetFinite⟩
  let sourceCutoff := source.historyFreeContinuationCutoff sourceRegular
  let targetCutoff := target.historyFreeContinuationCutoff targetRegular
  have sourceHistory : TrajectoryPrefixEquivalent query sourceCutoff.trajectory
      source.trajectory :=
    restrictTrajectory_historyFreeContinuation (restrictTrajectory source.trajectory query)
  have targetHistory : TrajectoryPrefixEquivalent query targetCutoff.trajectory
      target.trajectory :=
    restrictTrajectory_historyFreeContinuation (restrictTrajectory target.trajectory query)
  have actualAgreement : ∀ (time : ℝ≥0) (pair : DistinctParticlePair N),
      ParticlePairPrecollisionalAt epsilon sourceCutoff.trajectory time pair →
        cutoffGoverningProperty Pro query time (sourceCutoff.history time) pair =
          cutoffGoverningProperty Que query time (sourceCutoff.history time) pair := by
    intro time pair pre
    by_cases before : time < query
    · rw [cutoffGoverningProperty_of_lt Pro before,
        cutoffGoverningProperty_of_lt Que before]
      have historyAt : TrajectoryPrefixEquivalent time sourceCutoff.trajectory
          source.trajectory := by
        apply trajectoryPrefixEquivalent_iff.mpr
        intro earlier earlierBound
        exact (trajectoryPrefixEquivalent_iff.mp sourceHistory)
          earlier (earlierBound.trans before.le)
      have historyEq : sourceCutoff.history time = source.history time :=
        admissibleHistoryOfTrajectory_eq_of_prefixEquivalent
          sourceCutoff.admissible source.admissible historyAt
      rw [historyEq]
      apply agreement time before pair
      rcases pre with ⟨first, second, normal, pairEq, pre⟩
      have same := (trajectoryPrefixEquivalent_iff.mp historyAt) time le_rfl
      have firstEq := congrFun same first
      have secondEq := congrFun same second
      exact ⟨first, second, normal, pairEq, by
        simpa only [PrecollisionalAt, firstEq, secondEq] using pre⟩
    · rw [cutoffGoverningProperty_of_ge Pro (le_of_not_gt before),
        cutoffGoverningProperty_of_ge Que (le_of_not_gt before)]
  let sourceAsTarget := sourceCutoff.changeGoverningPropertyOnPrecollisionalHistory
    actualAgreement
  have sourceReader : sourceAsTarget.trajectory =
      historyFreeContinuation (restrictTrajectory source.trajectory query) := rfl
  have targetReader : targetCutoff.trajectory =
      historyFreeContinuation (restrictTrajectory target.trajectory query) := rfl
  have sourceCutoffFinite : (collisionTimesUpTo epsilon sourceAsTarget.trajectory query).Finite := by
    rw [sourceReader]
    apply sourceFinite.subset
    rintro time ⟨collision, before⟩
    exact ⟨((collisionAt_historyFreeContinuation_iff source.admissible query time).mp
      collision).2, before⟩
  have targetCutoffFinite : (collisionTimesUpTo epsilon targetCutoff.trajectory query).Finite := by
    rw [targetReader]
    apply targetFinite.subset
    rintro time ⟨collision, before⟩
    exact ⟨((collisionAt_historyFreeContinuation_iff target.admissible query time).mp
      collision).2, before⟩
  have continued := sourceAsTarget.prefixEquivalent_of_finiteCollisions targetCutoff
    initialEq query sourceCutoffFinite targetCutoffFinite
  exact sourceHistory.symm.trans (continued.trans targetHistory)

end
end Boltzmann.HardSphere.ModifiedDynamicsCertificate
