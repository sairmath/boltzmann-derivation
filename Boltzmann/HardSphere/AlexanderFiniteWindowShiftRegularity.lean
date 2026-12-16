module

public import Boltzmann.HardSphere.AlexanderFiniteWindowShift

/-!
# Smoothness and volume of the one whole-domain finite-time shift

The actual whole-domain shift has literal original witnesses at every
source point. These agree with the constructed local diffeomorphisms by
genuine incoming uniqueness, in both forward and inverse directions.
Local agreement in the actual matching atlas proves both smoothness
statements for the SAME whole-domain partial homeomorphism.

Actual physical forward/inverse recognition supplies exact volume
preservation between its true source and true target. This is not just
AE equality of untracked maps or a family of unrelated local results.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set Topology MeasureTheory
open scoped NNReal

/-- The ONE actual whole-window partial shift is smooth in both
directions on its exact source and target for the genuine matching atlas. -/
theorem alexanderSmoothPartialTransition_alexanderFiniteWindowShift
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε)
    (T : ℝ≥0) (s : ℝ) (time : s ∈ Icc (-(T : ℝ)) (T : ℝ))
    (witness : alexanderOrdinaryFiniteWindowDomain d N hε T) :
    AlexanderSmoothPartialTransition hε (alexanderFiniteWindowShift hd hε T s time witness) := by
  letI : ChartedSpace (Boltzmann.Configuration d N)
    (AlexanderCollisionQuotient d N ε hε) := alexanderMatchingChartedSpace hε
  let E := alexanderFiniteWindowShift hd hε T s time witness
  have physical : OriginalIntervalTransition hε 0 s E :=
    originalIntervalTransition_alexanderFiniteWindowShift hd hε T s time witness
  constructor
  · intro q source
    have member : q ∈ alexanderOrdinaryFiniteWindowDomain d N hε T := by
      rwa [alexanderFiniteWindowShift_source] at source
    obtain ⟨e, localSource, _domain, localPhysical, smooth, _volume, _core⟩ :=
      exists_alexanderFiniteWindow_localDiffeomorphism hd hε T s time q member
    have same : (E : AlexanderCollisionQuotient d N ε hε → AlexanderCollisionQuotient d N ε hε)
        =ᶠ[𝓝 q] (e : AlexanderCollisionQuotient d N ε hε → AlexanderCollisionQuotient d N ε hε) := by
      filter_upwards [(E.open_source.inter e.open_source).mem_nhds ⟨source, localSource⟩] with r inside
      exact physical.eq_of_common_source localPhysical inside.1 inside.2
    exact ((smooth.1.contMDiffAt (e.open_source.mem_nhds localSource)).congr_of_eventuallyEq same).contMDiffWithinAt
  · intro q target
    let p := E.symm q
    have source : p ∈ E.source := E.map_target target
    have member : p ∈ alexanderOrdinaryFiniteWindowDomain d N hε T := by
      rwa [alexanderFiniteWindowShift_source] at source
    obtain ⟨e, localSource, _domain, localPhysical, smooth, _volume, _core⟩ :=
      exists_alexanderFiniteWindow_localDiffeomorphism hd hε T s time p member
    have baseValue : e p = q :=
      (physical.eq_of_common_source localPhysical source localSource).symm.trans (E.right_inv target)
    have localTarget : q ∈ e.target := by
      rw [← baseValue]
      exact e.map_source localSource
    have same : (E.symm : AlexanderCollisionQuotient d N ε hε → AlexanderCollisionQuotient d N ε hε)
        =ᶠ[𝓝 q] (e.symm : AlexanderCollisionQuotient d N ε hε → AlexanderCollisionQuotient d N ε hε) := by
      filter_upwards [(E.open_target.inter e.open_target).mem_nhds ⟨target, localTarget⟩] with r inside
      exact physical.symm.eq_of_common_source localPhysical.symm inside.1 inside.2
    exact ((smooth.2.contMDiffAt (e.open_target.mem_nhds localTarget)).congr_of_eventuallyEq same).contMDiffWithinAt

/-- The SAME whole-window shift preserves actual quotient volume
between its entire source and its entire actual finite-time image. -/
theorem measurePreserving_alexanderFiniteWindowShift_sourceTarget
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε)
    (T : ℝ≥0) (s : ℝ) (time : s ∈ Icc (-(T : ℝ)) (T : ℝ))
    (witness : alexanderOrdinaryFiniteWindowDomain d N hε T) :
    MeasurePreserving (alexanderFiniteWindowShift hd hε T s time witness).toHomeomorphSourceTarget
      ((alexanderCollisionQuotientVolume d N hε).comap
        (Subtype.val : (alexanderFiniteWindowShift hd hε T s time witness).source →
          AlexanderCollisionQuotient d N ε hε))
      ((alexanderCollisionQuotientVolume d N hε).comap
        (Subtype.val : (alexanderFiniteWindowShift hd hε T s time witness).target →
          AlexanderCollisionQuotient d N ε hε)) :=
  (originalIntervalTransition_alexanderFiniteWindowShift hd hε T s time witness).measurePreserving_sourceTarget hd

/-- On the actual global core, the whole-window physical shift is
the unchanged global real-time action, with the exact same real clock. -/
theorem alexanderFiniteWindowShift_eq_quotientFlow_of_mem_core
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε)
    (T : ℝ≥0) (s : ℝ) (time : s ∈ Icc (-(T : ℝ)) (T : ℝ))
    (witness q : alexanderOrdinaryFiniteWindowDomain d N hε T)
    (core : q.1 ∈ alexanderOriginalInvariantQuotientCarrier d N hε) :
    alexanderFiniteWindowShift hd hε T s time witness q.1 =
      alexanderCollisionQuotientRealTimeFlow hε s q.1 := by
  have source : q.1 ∈ (alexanderFiniteWindowShift hd hε T s time witness).source := by
    rw [alexanderFiniteWindowShift_source]
    exact q.property
  simpa only [sub_zero] using
    (originalIntervalTransition_alexanderFiniteWindowShift hd hε T s time witness).eq_quotientFlow_of_mem q.1 core source

end Boltzmann.HardSphere
