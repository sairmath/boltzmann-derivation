module

public import Boltzmann.HardSphere.CertifiedCutoffGoverningContinuation
public import Boltzmann.HardSphere.CertifiedFiniteHistoryUniqueness

/-!
# Finite-horizon uniqueness needs governing agreement only strictly before the query

Locked source: arXiv:2408.07818v3, Definitions 3.7 and 3.15--3.17,
Remark 3.16, and Appendix A, printed pages 27, 29--30 and 186--188.
Two supplied actual certificates may obey DIFFERENT original rules.
Agreement of those rules on every admissible history strictly before the
query, equal initial data, and finite actual closed collision histories
force equality of the original CLOSED prefixes through the query.

The existing literal incoming free continuations are genuinely certified
by their explicit cutoff rules. Strict-before agreement makes these two
auxiliary rules equal everywhere, since both are false at/after the query.
Transporting one auxiliary certificate along this proved equality does not
change its actual trajectory. Each continuation's actual collision set is
a subset of its original finite history, so same-rule finite uniqueness
applies. Exact incoming-prefix recovery then returns the original paths.

Original collisions at the query remain allowed. Query zero is included,
and no rule agreement at the query or later is assumed. No selected oracle,
candidate trajectory existence, measurable source partition, global
agreement of the ORIGINAL rules, or AE conclusion is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open scoped NNReal

noncomputable section

/-- Strict-before agreement determines the entire explicit cutoff rule;
the terminal and future values are false independently of the original rules. -/
theorem cutoffGoverningProperty_eq_of_agree_before
    {d N : ℕ} {epsilon : ℝ}
    (Pro Que : ModifiedGoverningProperty d N epsilon) (query : ℝ≥0)
    (agreement : ∀ time : ℝ≥0, time < query →
      ∀ history : AdmissibleHistory d N epsilon time,
        ∀ pair : DistinctParticlePair N, Pro time history pair = Que time history pair) :
    cutoffGoverningProperty Pro query = cutoffGoverningProperty Que query := by
  funext time history pair
  by_cases before : time < query
  · rw [cutoffGoverningProperty_of_lt Pro before,
      cutoffGoverningProperty_of_lt Que before]
    exact agreement time before history pair
  · rw [cutoffGoverningProperty_of_ge Pro (le_of_not_gt before),
      cutoffGoverningProperty_of_ge Que (le_of_not_gt before)]

namespace ModifiedDynamicsCertificate

private theorem trajectory_cast_governingProperty
    {d N : ℕ} {epsilon : ℝ}
    {Pro Que : ModifiedGoverningProperty d N epsilon} {initial : Configuration d N}
    (same : Pro = Que) (certificate : ModifiedDynamicsCertificate epsilon Pro initial) :
    (same ▸ certificate : ModifiedDynamicsCertificate epsilon Que initial).trajectory =
      certificate.trajectory := by
  cases same
  rfl

/-- Actual finite histories with equal initials agree through the query
under rules that agree only STRICTLY BEFORE it on admissible histories.
No original terminal-collision exclusion or supplied phase alignment is used. -/
theorem prefixEquivalent_of_finiteCollisions_of_governingAgreement_before
    {d N : ℕ} {epsilon : ℝ}
    {Pro Que : ModifiedGoverningProperty d N epsilon}
    {sourceInitial targetInitial : Configuration d N}
    (source : ModifiedDynamicsCertificate epsilon Pro sourceInitial)
    (target : ModifiedDynamicsCertificate epsilon Que targetInitial)
    (initialEq : sourceInitial = targetInitial) (query : ℝ≥0)
    (sourceFinite : (collisionTimesUpTo epsilon source.trajectory query).Finite)
    (targetFinite : (collisionTimesUpTo epsilon target.trajectory query).Finite)
    (agreement : ∀ time : ℝ≥0, time < query →
      ∀ history : AdmissibleHistory d N epsilon time,
        ∀ pair : DistinctParticlePair N, Pro time history pair = Que time history pair) :
    TrajectoryPrefixEquivalent query source.trajectory target.trajectory := by
  let sourceRegular : RegularTrajectoryOn epsilon source.trajectory query :=
    ⟨source.admissible, sourceFinite⟩
  let targetRegular : RegularTrajectoryOn epsilon target.trajectory query :=
    ⟨target.admissible, targetFinite⟩
  let sourceCutoff := source.historyFreeContinuationCutoff sourceRegular
  let targetCutoff := target.historyFreeContinuationCutoff targetRegular
  have cutoffEq : cutoffGoverningProperty Pro query = cutoffGoverningProperty Que query :=
    cutoffGoverningProperty_eq_of_agree_before Pro Que query agreement
  let targetAsSource : ModifiedDynamicsCertificate epsilon
      (cutoffGoverningProperty Pro query) targetInitial := cutoffEq.symm ▸ targetCutoff
  have sourceReader : sourceCutoff.trajectory =
      historyFreeContinuation (restrictTrajectory source.trajectory query) :=
    source.historyFreeContinuationCutoff_trajectory sourceRegular
  have targetReader : targetAsSource.trajectory =
      historyFreeContinuation (restrictTrajectory target.trajectory query) :=
    (trajectory_cast_governingProperty cutoffEq.symm targetCutoff).trans
      (target.historyFreeContinuationCutoff_trajectory targetRegular)
  have sourceCutoffFinite : (collisionTimesUpTo epsilon sourceCutoff.trajectory query).Finite := by
    rw [sourceReader]
    apply sourceFinite.subset
    rintro time ⟨collision, before⟩
    exact ⟨((collisionAt_historyFreeContinuation_iff source.admissible query time).mp
      collision).2, before⟩
  have targetCutoffFinite : (collisionTimesUpTo epsilon targetAsSource.trajectory query).Finite := by
    rw [targetReader]
    apply targetFinite.subset
    rintro time ⟨collision, before⟩
    exact ⟨((collisionAt_historyFreeContinuation_iff target.admissible query time).mp
      collision).2, before⟩
  have continued := sourceCutoff.prefixEquivalent_of_finiteCollisions targetAsSource
    initialEq query sourceCutoffFinite targetCutoffFinite
  rw [sourceReader, targetReader] at continued
  have sourceHistory : TrajectoryPrefixEquivalent query
      (historyFreeContinuation (restrictTrajectory source.trajectory query)) source.trajectory :=
    restrictTrajectory_historyFreeContinuation (restrictTrajectory source.trajectory query)
  have targetHistory : TrajectoryPrefixEquivalent query
      (historyFreeContinuation (restrictTrajectory target.trajectory query)) target.trajectory :=
    restrictTrajectory_historyFreeContinuation (restrictTrajectory target.trajectory query)
  exact sourceHistory.symm.trans (continued.trans targetHistory)

end ModifiedDynamicsCertificate

end

end Boltzmann.HardSphere
