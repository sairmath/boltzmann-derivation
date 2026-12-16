module

public import Boltzmann.HardSphere.LocalGoverningCutoffCertificate
public import Boltzmann.HardSphere.CertifiedFiniteHistoryUniqueness

/-!
# A finite local governing candidate agrees with the actual certified prefix

Locked source: arXiv:2408.07818v3, Definitions 3.7 and 3.15--3.17,
Remark 3.16 and Appendix A, printed pages 27, 29--30 and 186--188.
The target is an arbitrary actual regular trajectory with the same initial
configuration, not a globally certified solution of the governing rule.

Only its strict-before-query collision iff and original pointwise
free-flight law are supplied. The actual incoming continuations of source
and target are constructed as certificates of the SAME explicit cutoff
rule. Their collision finiteness follows from their actual original finite
histories. The existing finite-history uniqueness theorem then applies,
and the literal incoming histories recover equality of the ORIGINAL paths
through the CLOSED query, including the incoming endpoint.

No target governing rule at/after the query, event alignment, collision
count equality, equality of target/source terminal outgoing germs, or
original terminal-collision exclusion is assumed. Query zero is included.
Global admissibility remains in RegularTrajectoryOn. Constructing a
concrete finite-word candidate and discharging its local laws, as well as
local-admissibility extension and measurable source partitions, remain
separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate

open scoped NNReal

noncomputable section

/-- The supplied local governing candidate has the SAME original closed
prefix as the actual certificate, without assuming a global candidate
certificate or any original governing law at/after the query. -/
theorem prefixEquivalent_of_localGoverningLaws
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon} {initial : Configuration d N}
    (source : ModifiedDynamicsCertificate epsilon Pro initial)
    {candidate : RawTrajectory d N} {query : ℝ≥0}
    (sourceRegular : RegularTrajectoryOn epsilon source.trajectory query)
    (candidateRegular : RegularTrajectoryOn epsilon candidate query)
    (initialEq : candidate 0 = initial)
    (collisions : ∀ time : ℝ≥0, time < query → ∀ pair : DistinctParticlePair N,
      ParticlePairCollisionAt epsilon candidate time pair ↔
        ModifiedCollisionEnabledAt Pro candidate candidateRegular.admissible time pair)
    (flight : ∀ (particle : Fin N) (time : ℝ≥0), time < query →
      ¬ ModifiedParticleEnabledAt Pro candidate candidateRegular.admissible particle time →
        OriginalFreeFlightAt candidate particle time) :
    TrajectoryPrefixEquivalent query source.trajectory candidate := by
  let sourceCutoff := source.historyFreeContinuationCutoff sourceRegular
  let candidateCutoff := historyFreeContinuationCutoffOfLocalLaws Pro
    source.dimension_at_least_two source.diameter_positive candidateRegular collisions flight
  have sourceReader : sourceCutoff.trajectory =
      historyFreeContinuation (restrictTrajectory source.trajectory query) :=
    source.historyFreeContinuationCutoff_trajectory sourceRegular
  have candidateReader : candidateCutoff.trajectory =
      historyFreeContinuation (restrictTrajectory candidate query) :=
    historyFreeContinuationCutoffOfLocalLaws_trajectory Pro
      source.dimension_at_least_two source.diameter_positive candidateRegular collisions flight
  have sourceFinite : (collisionTimesUpTo epsilon sourceCutoff.trajectory query).Finite := by
    rw [sourceReader]
    apply sourceRegular.collisionTimesFinite.subset
    rintro time ⟨collision, before⟩
    exact ⟨((collisionAt_historyFreeContinuation_iff source.admissible query time).mp
      collision).2, before⟩
  have candidateFinite : (collisionTimesUpTo epsilon candidateCutoff.trajectory query).Finite := by
    rw [candidateReader]
    apply candidateRegular.collisionTimesFinite.subset
    rintro time ⟨collision, before⟩
    exact ⟨((collisionAt_historyFreeContinuation_iff candidateRegular.admissible query time).mp
      collision).2, before⟩
  have continued := sourceCutoff.prefixEquivalent_of_finiteCollisions candidateCutoff
    initialEq.symm query sourceFinite candidateFinite
  rw [sourceReader, candidateReader] at continued
  have sourceHistory : TrajectoryPrefixEquivalent query
      (historyFreeContinuation (restrictTrajectory source.trajectory query)) source.trajectory :=
    restrictTrajectory_historyFreeContinuation (restrictTrajectory source.trajectory query)
  have candidateHistory : TrajectoryPrefixEquivalent query
      (historyFreeContinuation (restrictTrajectory candidate query)) candidate :=
    restrictTrajectory_historyFreeContinuation (restrictTrajectory candidate query)
  exact sourceHistory.symm.trans (continued.trans candidateHistory)

end

end Boltzmann.HardSphere.ModifiedDynamicsCertificate
