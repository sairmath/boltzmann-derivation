module

public import Boltzmann.HardSphere.AlexanderScatteringQuotientDomain
public import Boltzmann.HardSphere.AlexanderScatteringCompletion
public import Boltzmann.HardSphere.AlexanderFiniteWindowShiftPhysical
public import Boltzmann.HardSphere.AlexanderScatteringTailCoverage
public import Boltzmann.HardSphere.AlexanderInvariantQuotientGDelta

/-!
# Physical realization and conull coverage of the open scattering domain

The two finite-window evaluations are identified with the actual endpoint
phases of ANY original witness. Free singleton quotient fibers recover
the genuine past and future tail conditions. The already proved explicit
completion then constructs a whole-real original for EVERY point of the
same open domain, retaining the initial incoming physical representative.

The actual AE scattering theorem proves conull coverage of its physical
lift. This is not yet the closed-null consumer: global invariance, raw
incoming-carrier topology and a globally nonsimultaneous open subcarrier
remain separate obligations. In particular this ordinary quotient domain
can include disjoint simultaneous matching collisions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory Set
open scoped NNReal

private theorem initial_class_eq
    {d N : ℕ} {ε a b : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (positive : 0 < ε) (zeroTime : (0 : ℝ) ∈ Ioo a b)
    (z : AlexanderOrdinaryConfiguration d N ε) (initial : Γ 0 = z.1.1) :
    original.alexanderCollisionQuotientTrajectory positive ⟨0, zeroTime⟩ =
      alexanderCollisionQuotientMk positive z := by
  have state : original.alexanderOrdinaryConfigurationAt positive ⟨0, zeroTime⟩ = z := by
    apply Subtype.ext
    apply Subtype.ext
    exact initial
  exact congrArg (alexanderCollisionQuotientMk positive) state

private theorem evaluation_eq_givenOriginal
    {d N : ℕ} {ε a b : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (dimension : 2 ≤ d) (positive : 0 < ε)
    (T : ℝ≥0) (s : ℝ) (time : s ∈ Icc (-(T : ℝ)) (T : ℝ))
    (q : alexanderOrdinaryFiniteWindowDomain d N positive T)
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (zeroTime : (0 : ℝ) ∈ Ioo a b) (observed : s ∈ Ioo a b)
    (initial : original.alexanderCollisionQuotientTrajectory positive ⟨0, zeroTime⟩ = q.1) :
    alexanderFiniteWindowEvaluation dimension positive T s time q =
      original.alexanderCollisionQuotientTrajectory positive ⟨s, observed⟩ := by
  have same := alexanderFiniteWindowShift_eq_givenOriginal dimension positive T s time
    q q original zeroTime observed initial
  rw [alexanderFiniteWindowShift_apply] at same
  exact same

/-- Exact equivalence between the OPEN evaluation-defined neighborhood
and literal local original laws with actual geometric tails at both ends.
No global trajectory or extension certificate is assumed on either side. -/
theorem mem_alexanderScatteringWindowDomain_iff
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) (T : ℝ≥0)
    (q : AlexanderCollisionQuotient d N ε positive) :
    q ∈ alexanderScatteringWindowDomain dimension positive T ↔
      ∃ (Γ : ℝ → Boltzmann.Configuration d N) (a b : ℝ),
        a < -(T : ℝ) ∧ (T : ℝ) < b ∧
        OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b ∧
        ∃ z : AlexanderOrdinaryConfiguration d N ε,
          Γ 0 = z.1.1 ∧ alexanderCollisionQuotientMk positive z = q ∧
          Γ (T : ℝ) ∈ alexanderNondegenerateFreeTailDomain d N ε ∧
          reverseConfigurationVelocities (Γ (-(T : ℝ))) ∈
            alexanderNondegenerateFreeTailDomain d N ε := by
  constructor
  · rintro ⟨p, ⟨future, past⟩, rfl⟩
    obtain ⟨Γ, a, b, left, right, original, z, initial, represents⟩ := p.property
    have zeroTime : (0 : ℝ) ∈ Ioo a b := by
      constructor <;> linarith [T.property]
    have leftTime : -(T : ℝ) ∈ Ioo a b :=
      ⟨left, (neg_le_self T.property).trans_lt right⟩
    have rightTime : (T : ℝ) ∈ Ioo a b :=
      ⟨left.trans_le (neg_le_self T.property), right⟩
    have zeroClass := (initial_class_eq original positive zeroTime z initial).trans represents
    rw [evaluation_eq_givenOriginal dimension positive T (T : ℝ)
      ⟨neg_le_self T.property, le_rfl⟩ p original zeroTime rightTime zeroClass] at future
    rw [evaluation_eq_givenOriginal dimension positive T (-(T : ℝ))
      ⟨le_rfl, neg_le_self T.property⟩ p original zeroTime leftTime zeroClass] at past
    exact ⟨Γ, a, b, left, right, original, z, initial, represents,
      (mem_alexanderFutureTailQuotientDomain_iff positive
        (original.alexanderOrdinaryConfigurationAt positive ⟨T, rightTime⟩)).mp future,
      (mem_alexanderPastTailQuotientDomain_iff positive
        (original.alexanderOrdinaryConfigurationAt positive ⟨-(T : ℝ), leftTime⟩)).mp past⟩
  · rintro ⟨Γ, a, b, left, right, original, z, initial, represents, future, past⟩
    let p : alexanderOrdinaryFiniteWindowDomain d N positive T :=
      ⟨q, Γ, a, b, left, right, original, z, initial, represents⟩
    have zeroTime : (0 : ℝ) ∈ Ioo a b := by
      constructor <;> linarith [T.property]
    have leftTime : -(T : ℝ) ∈ Ioo a b :=
      ⟨left, (neg_le_self T.property).trans_lt right⟩
    have rightTime : (T : ℝ) ∈ Ioo a b :=
      ⟨left.trans_le (neg_le_self T.property), right⟩
    have zeroClass := (initial_class_eq original positive zeroTime z initial).trans represents
    refine ⟨p, ⟨?_, ?_⟩, rfl⟩
    · rw [evaluation_eq_givenOriginal dimension positive T (T : ℝ)
        ⟨neg_le_self T.property, le_rfl⟩ p original zeroTime rightTime zeroClass]
      exact (mem_alexanderFutureTailQuotientDomain_iff positive
        (original.alexanderOrdinaryConfigurationAt positive ⟨T, rightTime⟩)).mpr future
    · rw [evaluation_eq_givenOriginal dimension positive T (-(T : ℝ))
        ⟨le_rfl, neg_le_self T.property⟩ p original zeroTime leftTime zeroClass]
      exact (mem_alexanderPastTailQuotientDomain_iff positive
        (original.alexanderOrdinaryConfigurationAt positive ⟨-(T : ℝ), leftTime⟩)).mpr past

/-- EVERY point of the same open scattering domain has a constructed
whole-real original through its actual incoming representative and both
geometric tails. The source interval is glued, not assumed globally extendible. -/
theorem exists_realTimeOriginal_of_mem_scatteringQuotientDomain
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε)
    {q : AlexanderCollisionQuotient d N ε positive}
    (member : q ∈ alexanderScatteringQuotientDomain dimension positive) :
    ∃ (Γ : ℝ → Boltzmann.Configuration d N),
      RealTimeOriginalHardSphereTrajectory ε Γ ∧
      ∃ z : AlexanderOrdinaryConfiguration d N ε,
        Γ 0 = z.1.1 ∧ alexanderCollisionQuotientMk positive z = q ∧
        ∃ n : ℕ, 0 < n ∧ Γ (n : ℝ) ∈ alexanderNondegenerateFreeTailDomain d N ε ∧
          reverseConfigurationVelocities (Γ (-(n : ℝ))) ∈
            alexanderNondegenerateFreeTailDomain d N ε := by
  obtain ⟨n, nonzero, window⟩ : ∃ n : ℕ, 0 < n ∧
      q ∈ alexanderScatteringWindowDomain dimension positive (n : ℝ≥0) := by
    simpa only [alexanderScatteringQuotientDomain, mem_iUnion, exists_prop] using member
  obtain ⟨Γ, a, b, left, right, original, z, initial, represents, future, past⟩ :=
    (mem_alexanderScatteringWindowDomain_iff dimension positive (n : ℝ≥0) q).mp window
  have positiveN : (0 : ℝ) < n := by exact_mod_cast nonzero
  have order : -(n : ℝ) < (n : ℝ) := by linarith
  have leftTime : -(n : ℝ) ∈ Ioo a b := ⟨left, order.trans right⟩
  have rightTime : (n : ℝ) ∈ Ioo a b := ⟨left.trans order, right⟩
  let completed := alexanderScatteringCompletion Γ (-(n : ℝ)) (n : ℝ)
  have agrees := alexanderScatteringCompletion_eqOn Γ (-(n : ℝ)) (n : ℝ)
  refine ⟨completed, original.original_scatteringCompletion positive order
    leftTime rightTime past future, z, ?_, represents, n, nonzero, ?_, ?_⟩
  · exact (agrees ⟨by linarith, positiveN.le⟩).trans initial
  · rw [show completed (n : ℝ) = Γ (n : ℝ) from agrees ⟨order.le, le_rfl⟩]
    exact future
  · rw [show completed (-(n : ℝ)) = Γ (-(n : ℝ)) from agrees ⟨le_rfl, order.le⟩]
    exact past

/-- Constructed whole-real originals put the SAME open scattering
domain inside the existing exact invariant quotient carrier. This is an
inclusion, not yet invariance of the smaller scattering domain. -/
theorem alexanderScatteringQuotientDomain_subset_invariantCarrier
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) :
    alexanderScatteringQuotientDomain (N := N) dimension positive ⊆
      alexanderOriginalInvariantQuotientCarrier d N positive := by
  intro q member
  obtain ⟨Γ, original, z, initial, represents, _tails⟩ :=
    exists_realTimeOriginal_of_mem_scatteringQuotientDomain dimension positive member
  let Z : alexanderOriginalInvariantCarrier d N ε :=
    ⟨Γ 0, original.mem_alexanderOriginalInvariantCarrier positive 0⟩
  refine ⟨Z, ?_⟩
  have same : (alexanderInvariantCoreIncomingConfiguration positive Z).1 = z := by
    apply Subtype.ext
    apply Subtype.ext
    exact initial
  change alexanderCollisionQuotientMk positive (alexanderInvariantCoreIncomingConfiguration positive Z).1 = q
  rw [same]
  exact represents

/-- A genuine original with the two actual integer tails belongs to
the SAME open quotient domain through its displayed initial representative. -/
theorem mem_scatteringQuotientDomain_of_realTimeOriginal
    {d N : ℕ} {ε : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (dimension : 2 ≤ d) (positive : 0 < ε)
    (original : RealTimeOriginalHardSphereTrajectory ε Γ)
    (z : AlexanderOrdinaryConfiguration d N ε) (initial : Γ 0 = z.1.1)
    (n : ℕ) (nonzero : 0 < n)
    (future : Γ (n : ℝ) ∈ alexanderNondegenerateFreeTailDomain d N ε)
    (past : reverseConfigurationVelocities (Γ (-(n : ℝ))) ∈
      alexanderNondegenerateFreeTailDomain d N ε) :
    alexanderCollisionQuotientMk positive z ∈ alexanderScatteringQuotientDomain dimension positive := by
  apply mem_iUnion.mpr
  refine ⟨n, mem_iUnion.mpr ⟨nonzero, ?_⟩⟩
  apply (mem_alexanderScatteringWindowDomain_iff dimension positive (n : ℝ≥0) _).mpr
  refine ⟨Γ, -(n : ℝ) - 1, (n : ℝ) + 1, by simp, by simp,
    original.on_openInterval (by have bound : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith),
    z, initial, rfl, future, past⟩

/-- The physical lift of the actual OPEN domain covers almost every
nonoverlapping initial phase. Ordinary membership and incoming realization
are constructed from the actual flow, not assumed for singular states. -/
theorem scatteringQuotientDomain_lift_ae
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) :
    ∀ᵐ Z : Boltzmann.Configuration d N ∂volume.restrict (Boltzmann.nonoverlapSet d N ε),
      ∃ z : AlexanderOrdinaryConfiguration d N ε,
        z.1.1 = Z ∧ alexanderCollisionQuotientMk positive z ∈
          alexanderScatteringQuotientDomain dimension positive := by
  filter_upwards [alexanderOriginalRealTimeFlow_original_ae (N := N) dimension positive,
    alexanderOriginalRealTimeFlow_scatteringTails_ae (N := N) dimension positive]
    with Z original tails
  obtain ⟨n, nonzero, _events, future, past⟩ := tails
  let localOriginal := original.on_openInterval (a := -1) (b := 1) (by norm_num)
  let z := localOriginal.alexanderOrdinaryConfigurationAt positive ⟨0, by constructor <;> norm_num⟩
  refine ⟨z, alexanderOriginalRealTimeFlow_zero positive Z, ?_⟩
  exact mem_scatteringQuotientDomain_of_realTimeOriginal dimension positive original z rfl
    n nonzero future past

end Boltzmann.HardSphere
