module

public import Boltzmann.HardSphere.AlexanderMatchingLocalFlow
public import Boltzmann.HardSphere.AlexanderLocalVolumeRestriction

/-!
# Actual local flow volume on its genuine source and target

The local chart-conjugated map agrees with the existing actual quotient
action on every core point in its source. The negative-clock inverse has
the same recognition on the actual target. Their exact group law therefore
identifies the entire local source with the true action's preimage of the
target up to the independently proved null complement of the core.

The internal measure restriction lemma is applied only after these actual
physical identities have been proved. The local source-target homeomorphism
preserves the actual quotient-volume comaps. No measurable incoming section,
volume certificate, trajectory extension or carrier-preimage premise is
accepted by the physical conclusion. The displayed time stays inside the
actual positive centered matching horizon, including its endpoints.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set MeasureTheory

/-- The actual local map agrees with the same total quotient flow on
every genuine core point in its actual source. No chart anchor or orbit
comparison certificate is supplied; the source provides its true anchor. -/
theorem matchingLocalFlow_eq_quotientFlow_of_mem
    {d N m : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (M : CollisionLabelMatching N m)
    (witness : matchingChronologyDomain (d := d) ε (2 * δ) M)
    (s : ℝ) (time : s ∈ Icc (-δ) δ)
    (q : AlexanderCollisionQuotient d N ε hε)
    (core : q ∈ alexanderOriginalInvariantQuotientCarrier d N hε)
    (source : q ∈ (matchingLocalFlow hε hδ M witness s).source) :
    matchingLocalFlow hε hδ M witness s q = alexanderCollisionQuotientRealTimeFlow hε s q := by
  obtain ⟨inChart, shifted⟩ := (mem_matchingLocalFlow_source_iff hε hδ M witness s q).mp source
  rw [matchingTopologicalChart_source] at inChart
  obtain ⟨W, represents⟩ := inChart
  have anchor : matchingTopologicalChart hε hδ M witness q = W.1 := by
    rw [← represents, matchingTopologicalChart_apply_center]
  rw [anchor] at shifted
  have physical := matchingLocalFlow_eq_invariantAction hε hδ M witness W s shifted time
    ⟨q, core⟩ represents
  exact physical.trans (alexanderCollisionQuotientRealTimeFlow_apply_core hε s ⟨q, core⟩).symm

/-- Forward and negative-time physical recognition prove the correct
full source/target carrier correspondence almost everywhere for the
actual quotient volume. It is not inferred from equality of map values alone. -/
theorem matchingLocalFlow_source_ae_eq_preimage_target
    {d N m : ℕ} {ε δ : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (hδ : 0 < δ)
    (M : CollisionLabelMatching N m)
    (witness : matchingChronologyDomain (d := d) ε (2 * δ) M)
    (s : ℝ) (time : s ∈ Icc (-δ) δ) :
    (matchingLocalFlow hε hδ M witness s).source =ᵐ[alexanderCollisionQuotientVolume d N hε]
      alexanderCollisionQuotientRealTimeFlow hε s ⁻¹'
        (matchingLocalFlow hε hδ M witness s).target := by
  filter_upwards [ae_mem_alexanderOriginalInvariantQuotientCarrier (N := N) hd hε] with q core
  have backwardTime : -s ∈ Icc (-δ) δ := by
    constructor <;> linarith only [time.1, time.2]
  have imageCore : alexanderCollisionQuotientRealTimeFlow hε s q ∈
      alexanderOriginalInvariantQuotientCarrier d N hε := by
    rw [alexanderCollisionQuotientRealTimeFlow_apply_core hε s ⟨q, core⟩]
    exact (alexanderInvariantQuotientRealTimeEquiv hε s ⟨q, core⟩).property
  apply propext
  constructor
  · intro source
    change q ∈ (matchingLocalFlow hε hδ M witness s).source at source
    change alexanderCollisionQuotientRealTimeFlow hε s q ∈
      (matchingLocalFlow hε hδ M witness s).target
    have actual := matchingLocalFlow_eq_quotientFlow_of_mem hε hδ M witness s time q core source
    have image := (matchingLocalFlow hε hδ M witness s).map_source source
    simpa only [actual] using image
  · intro target
    change alexanderCollisionQuotientRealTimeFlow hε s q ∈
      (matchingLocalFlow hε hδ M witness s).target at target
    change q ∈ (matchingLocalFlow hε hδ M witness s).source
    have reverseSource : alexanderCollisionQuotientRealTimeFlow hε s q ∈
        (matchingLocalFlow hε hδ M witness (-s)).source := by
      apply (mem_matchingLocalFlow_source_iff hε hδ M witness (-s) _).mpr
      exact (mem_matchingLocalFlow_target_iff hε hδ M witness s _).mp target
    have actual := matchingLocalFlow_eq_quotientFlow_of_mem hε hδ M witness (-s) backwardTime
      (alexanderCollisionQuotientRealTimeFlow hε s q) imageCore reverseSource
    have inverse : (matchingLocalFlow hε hδ M witness s).symm
        (alexanderCollisionQuotientRealTimeFlow hε s q) = q := by
      rw [matchingLocalFlow_symm_apply, actual, alexanderCollisionQuotientRealTimeFlow_neg_apply]
    have member := (matchingLocalFlow hε hδ M witness s).map_target target
    simpa only [inverse] using member

/-- The genuine local fixed-time source-target homeomorphism preserves
the actual quotient volume on both displayed open carriers. Its forward
and inverse maps are separately proved smooth in the actual atlas; here
physical recognition and exact measure transport prove volume preservation.
Only the actual finite Euclidean dimension, positive diameter and chart
horizon/domain/time conditions are inputs, not a physical volume premise. -/
theorem measurePreserving_matchingLocalFlow_sourceTarget
    {d N m : ℕ} {ε δ : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (hδ : 0 < δ)
    (M : CollisionLabelMatching N m)
    (witness : matchingChronologyDomain (d := d) ε (2 * δ) M)
    (s : ℝ) (time : s ∈ Icc (-δ) δ) :
    MeasurePreserving (matchingLocalFlow hε hδ M witness s).toHomeomorphSourceTarget
      ((alexanderCollisionQuotientVolume d N hε).comap
        (Subtype.val : (matchingLocalFlow hε hδ M witness s).source →
          AlexanderCollisionQuotient d N ε hε))
      ((alexanderCollisionQuotientVolume d N hε).comap
        (Subtype.val : (matchingLocalFlow hε hδ M witness s).target →
          AlexanderCollisionQuotient d N ε hε)) := by
  letI : BorelSpace (AlexanderCollisionQuotient d N ε hε) :=
    borelSpace_alexanderCollisionQuotient hε
  obtain ⟨measurable, preserves⟩ := aemeasurable_map_alexanderCollisionQuotientRealTimeFlow hd hε s
  apply measurePreserving_sourceTarget_of_global_ae (alexanderCollisionQuotientVolume d N hε)
    (matchingLocalFlow hε hδ M witness s) (alexanderCollisionQuotientRealTimeFlow hε s)
    measurable preserves
  · filter_upwards [ae_mem_alexanderOriginalInvariantQuotientCarrier (N := N) hd hε] with q core
    exact matchingLocalFlow_eq_quotientFlow_of_mem hε hδ M witness s time q core
  · exact matchingLocalFlow_source_ae_eq_preimage_target hd hε hδ M witness s time

end Boltzmann.HardSphere
