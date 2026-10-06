module

public import Boltzmann.HardSphere.Section4CausalSubsystemFlow

/-!
# No ambient cross-block collision from independent pair subsystems

This finite-horizon producer compares actual independently certified
causal trajectories. At a first ambient cross-block collision, the union of its
two blocks is closed-collision-isolated. The existing subsystem gate and flow
comparisons transfer the endpoint enabled predicate to its independent genuine
pair certificate, where the supplied actual no-cross condition gives a contradiction.

This module does not construct certificates or migrate legacy Section 5 records.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open scoped NNReal

noncomputable section

private theorem earliestCrossBlockCollision_closed_isolation
    {d N B : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    {initial : Boltzmann.Configuration d N}
    (source : ModifiedDynamicsCertificate epsilon Pro initial)
    (block : Fin N → Fin B)
    (query : ℝ≥0)
    (sourceFinite :
      (collisionTimesUpTo epsilon source.trajectory query).Finite)
    (crossing : ∃ time : ℝ≥0, time ≤ query ∧
      ∃ (first second : Fin N) (normal : Boltzmann.Velocity d),
        block first ≠ block second ∧
        CollisionAtPair epsilon source.trajectory time first second normal) :
    ∃ time : ℝ≥0, time ≤ query ∧
      ∃ (first second : Fin N) (normal : Boltzmann.Velocity d),
        block first ≠ block second ∧
        CollisionAtPair epsilon source.trajectory time first second normal ∧
        (∀ otherTime : ℝ≥0, otherTime ≤ query →
          ∀ (a b : Fin N) (otherNormal : Boltzmann.Velocity d),
            block a ≠ block b →
            CollisionAtPair epsilon source.trajectory otherTime a b otherNormal →
              time ≤ otherTime) ∧
        (∀ atTime ∈ Set.Icc 0 time,
          ∀ (a b : Fin N) (otherNormal : Boltzmann.Velocity d),
            (block a = block first ∨ block a = block second) →
            CollisionAtPair epsilon source.trajectory atTime a b otherNormal →
              block b = block first ∨ block b = block second) := by
  classical
  let regular : RegularTrajectoryOn epsilon source.trajectory query :=
    ⟨source.admissible, sourceFinite⟩
  let events : Finset ℝ≥0 := regular.collisionTimeFinset.filter (fun time =>
    ∃ (first second : Fin N) (normal : Boltzmann.Velocity d),
      block first ≠ block second ∧
      CollisionAtPair epsilon source.trajectory time first second normal)
  have eventSpec (time : ℝ≥0) : time ∈ events ↔
      time ≤ query ∧
        ∃ (first second : Fin N) (normal : Boltzmann.Velocity d),
          block first ≠ block second ∧
          CollisionAtPair epsilon source.trajectory time first second normal := by
    constructor
    · intro member
      obtain ⟨inFinset, crosses⟩ := Finset.mem_filter.mp member
      exact ⟨(regular.mem_collisionTimeFinset.mp inFinset).2, crosses⟩
    · rintro ⟨upper, first, second, normal, different, collision⟩
      exact Finset.mem_filter.mpr
        ⟨regular.mem_collisionTimeFinset.mpr
          ⟨⟨first, second, normal, collision⟩, upper⟩,
          ⟨first, second, normal, different, collision⟩⟩
  obtain ⟨witnessTime, witnessUpper, witnessCrossing⟩ := crossing
  have nonempty : events.Nonempty :=
    ⟨witnessTime, (eventSpec witnessTime).mpr
      ⟨witnessUpper, witnessCrossing⟩⟩
  let time := events.min' nonempty
  have atMinimum := (eventSpec time).mp (Finset.min'_mem events nonempty)
  obtain ⟨timeUpper, first, second, normal, different, firstCollision⟩ := atMinimum
  have least (otherTime : ℝ≥0) (otherUpper : otherTime ≤ query)
      (a b : Fin N) (otherNormal : Boltzmann.Velocity d)
      (crosses : block a ≠ block b)
      (collision : CollisionAtPair epsilon source.trajectory
        otherTime a b otherNormal) : time ≤ otherTime :=
    Finset.min'_le events otherTime ((eventSpec otherTime).mpr
      ⟨otherUpper, a, b, otherNormal, crosses, collision⟩)
  refine ⟨time, timeUpper, first, second, normal, different,
    firstCollision, least, ?_⟩
  intro atTime inClosed a b otherNormal aInUnion collision
  rcases eq_or_lt_of_le inClosed.2 with atEndpoint | before
  · subst atTime
    rcases collision.eq_or_swap firstCollision with ordered | reversed
    · exact Or.inr (congrArg block ordered.2)
    · exact Or.inl (congrArg block reversed.2)
  · have sameBlock : block a = block b := by
      by_contra crosses
      have minimumBefore : time ≤ atTime :=
        least atTime (before.le.trans timeUpper) a b otherNormal crosses collision
      exact (not_le_of_gt before) minimumBefore
    rcases aInUnion with inFirst | inSecond
    · exact Or.inl (sameBlock.symm.trans inFirst)
    · exact Or.inr (sameBlock.symm.trans inSecond)

private theorem sourceEndpointCollision_exists_localCollision
    {d N K : ℕ} {epsilon : ℝ}
    {initial : Boltzmann.Configuration d N}
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (source : ModifiedDynamicsCertificate epsilon
      (section4CausalHistoryGoverning reading Lambda Gamma) initial)
    (embedding : Fin K ↪ Fin N)
    (localCertificate : ModifiedDynamicsCertificate epsilon
      (section4CausalHistoryGoverning reading Lambda Gamma)
      (fun particle => initial (embedding particle)))
    (query : ℝ≥0)
    (sourceFinite :
      (collisionTimesUpTo epsilon source.trajectory query).Finite)
    (localFinite :
      (collisionTimesUpTo epsilon localCertificate.trajectory query).Finite)
    (isolated : ∀ time ∈ Set.Icc 0 query,
      ∀ (particle : Fin K) (other : Fin N) (normal : Boltzmann.Velocity d),
        CollisionAtPair epsilon source.trajectory time
          (embedding particle) other normal → other ∈ Set.range embedding)
    (first second : Fin K) (omega : Boltzmann.Velocity d)
    (sourceCollision : CollisionAtPair epsilon source.trajectory query
      (embedding first) (embedding second) omega) :
    ∃ normal : Boltzmann.Velocity d,
      CollisionAtPair epsilon localCertificate.trajectory query
        first second normal := by
  have different : first ≠ second := by
    intro same
    exact sourceCollision.precollisional.1 (congrArg embedding same)
  let U : RawTrajectory d K := fun time particle =>
    source.trajectory time (embedding particle)
  let C : RawTrajectory d K := fun time particle =>
    historyFreeContinuation (restrictTrajectory source.trajectory query)
      time (embedding particle)
  obtain ⟨CRegular, gateEq⟩ :=
    section4CausalHistoryGoverning_subsystem_of_isolated source embedding query
      sourceFinite isolated reading Lambda Gamma
  have localHistory : TrajectoryPrefixEquivalent query
      localCertificate.trajectory U :=
    section4Causal_subsystem_prefixEquivalent reading Lambda Gamma source
      embedding localCertificate query sourceFinite localFinite isolated
  have continuationHistory : TrajectoryPrefixEquivalent query C U := by
    apply trajectoryPrefixEquivalent_iff.mpr
    intro time before
    funext particle
    exact congrFun ((trajectoryPrefixEquivalent_iff.mp
      (restrictTrajectory_historyFreeContinuation
        (restrictTrajectory source.trajectory query)))
        time before) (embedding particle)
  have continuationToLocal : TrajectoryPrefixEquivalent query C
      localCertificate.trajectory :=
    continuationHistory.trans localHistory.symm
  have atQuery : C query =
      fun particle => source.trajectory query (embedding particle) :=
    (trajectoryPrefixEquivalent_iff.mp continuationHistory) query le_rfl
  have continuationPrecontact : PrecollisionalAt epsilon C query
      first second omega := by
    refine ⟨different, ?_⟩
    simpa only [atQuery] using sourceCollision.precollisional.2
  have sourceEnabled :=
    (source.exists_collisionAtPair_iff query
      (embedding.injective.ne different)).mp ⟨omega, sourceCollision⟩
  have continuationEnabled :
      ModifiedCollisionEnabledAt (section4CausalHistoryGoverning reading Lambda Gamma)
        C CRegular.admissible query (distinctParticlePair first second different) := by
    refine ⟨⟨first, second, omega, rfl, continuationPrecontact⟩, ?_⟩
    exact (gateEq first second different).trans sourceEnabled.2
  have localEnabled :
      ModifiedCollisionEnabledAt (section4CausalHistoryGoverning reading Lambda Gamma)
        localCertificate.trajectory localCertificate.admissible query
        (distinctParticlePair first second different) :=
    (modifiedCollisionEnabledAt_iff_of_prefixEquivalent
      (section4CausalHistoryGoverning reading Lambda Gamma)
      CRegular.admissible localCertificate.admissible continuationToLocal
      (distinctParticlePair first second different)).mp continuationEnabled
  apply (localCertificate.exists_collisionAtPair_iff query different).mpr
  exact ⟨(particlePairPrecollisionalAt_distinctParticlePair_iff different).mp
    localEnabled.1, localEnabled.2⟩

theorem section5Causal_noCross_of_pairSubsystems
    {d N B : ℕ} {epsilon : ℝ} {initial : Configuration d N}
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (source : ModifiedDynamicsCertificate epsilon
      (section4CausalHistoryGoverning reading Lambda Gamma) initial)
    (block : Fin N → Fin B)
    (pairSize : (first second : Fin B) → first ≠ second → ℕ)
    (pairEmbedding : (first second : Fin B) → (different : first ≠ second) →
      Fin (pairSize first second different) ↪ Fin N)
    (pairRange : ∀ (first second : Fin B) (different : first ≠ second)
      (particle : Fin N),
      particle ∈ Set.range (pairEmbedding first second different) ↔
        block particle = first ∨ block particle = second)
    (pairCertificate : (first second : Fin B) → (different : first ≠ second) →
      ModifiedDynamicsCertificate epsilon
        (section4CausalHistoryGoverning reading Lambda Gamma)
        (fun particle => initial (pairEmbedding first second different particle)))
    (query : ℝ≥0)
    (sourceFinite :
      (collisionTimesUpTo epsilon source.trajectory query).Finite)
    (pairFinite : ∀ (first second : Fin B) (different : first ≠ second),
      (collisionTimesUpTo epsilon
        (pairCertificate first second different).trajectory query).Finite)
    (pairNoCross : ∀ (first second : Fin B) (different : first ≠ second)
      (time : ℝ≥0), time ∈ Set.Icc 0 query →
      ∀ (left right : Fin (pairSize first second different)) (normal : Velocity d),
        CollisionAtPair epsilon (pairCertificate first second different).trajectory
          time left right normal →
        block (pairEmbedding first second different left) =
          block (pairEmbedding first second different right)) :
    ∀ (time : ℝ≥0), time ∈ Set.Icc 0 query →
      ∀ (left right : Fin N) (normal : Velocity d),
        CollisionAtPair epsilon source.trajectory time left right normal →
          block left = block right := by
  classical
  intro crossingTime crossingBound left right crossingNormal crossingCollision
  by_contra crossingDifferent
  obtain ⟨time, timeUpper, first, second, normal, different, firstCollision,
      _least, pairUnionIsolated⟩ :=
    earliestCrossBlockCollision_closed_isolation source block query sourceFinite
      ⟨crossingTime, crossingBound.2, left, right, crossingNormal,
        crossingDifferent, crossingCollision⟩
  let embedding : Fin (pairSize (block first) (block second) different) ↪ Fin N :=
    pairEmbedding (block first) (block second) different
  let localCertificate : ModifiedDynamicsCertificate epsilon
      (section4CausalHistoryGoverning reading Lambda Gamma)
      (fun particle => initial (embedding particle)) :=
    pairCertificate (block first) (block second) different
  have inRange (particle : Fin N) : particle ∈ Set.range embedding ↔
      block particle = block first ∨ block particle = block second :=
    pairRange (block first) (block second) different particle
  have isolated : ∀ atTime ∈ Set.Icc 0 time,
      ∀ (localParticle : Fin (pairSize (block first) (block second) different))
        (other : Fin N) (otherNormal : Velocity d),
        CollisionAtPair epsilon source.trajectory atTime
          (embedding localParticle) other otherNormal →
            other ∈ Set.range embedding := by
    intro atTime inClosed localParticle other otherNormal collision
    apply (inRange other).mpr
    exact pairUnionIsolated atTime inClosed (embedding localParticle) other
      otherNormal ((inRange (embedding localParticle)).mp ⟨localParticle, rfl⟩)
      collision
  obtain ⟨localFirst, firstLabel⟩ :=
    (inRange first).mpr (Or.inl rfl)
  obtain ⟨localSecond, secondLabel⟩ :=
    (inRange second).mpr (Or.inr rfl)
  have sourceRegular : RegularTrajectoryOn epsilon source.trajectory query :=
    ⟨source.admissible, sourceFinite⟩
  have localRegular : RegularTrajectoryOn epsilon localCertificate.trajectory query :=
    ⟨localCertificate.admissible,
      pairFinite (block first) (block second) different⟩
  have sourceFiniteAt :
      (collisionTimesUpTo epsilon source.trajectory time).Finite :=
    (sourceRegular.mono timeUpper).collisionTimesFinite
  have localFiniteAt :
      (collisionTimesUpTo epsilon localCertificate.trajectory time).Finite :=
    (localRegular.mono timeUpper).collisionTimesFinite
  have embeddedCollision : CollisionAtPair epsilon source.trajectory time
      (embedding localFirst) (embedding localSecond) normal := by
    simpa only [firstLabel, secondLabel] using firstCollision
  obtain ⟨localNormal, localCollision⟩ :=
    sourceEndpointCollision_exists_localCollision reading Lambda Gamma source
      embedding localCertificate time sourceFiniteAt localFiniteAt isolated
      localFirst localSecond normal embeddedCollision
  have sameBlock := pairNoCross (block first) (block second) different time
    ⟨bot_le, timeUpper⟩ localFirst localSecond localNormal localCollision
  change block (embedding localFirst) = block (embedding localSecond) at sameBlock
  apply different
  simpa only [firstLabel, secondLabel] using sameBlock

end

end Boltzmann.HardSphere
