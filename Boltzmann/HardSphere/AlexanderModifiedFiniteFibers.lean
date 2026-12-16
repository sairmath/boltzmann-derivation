module

public import Boltzmann.HardSphere.AlexanderSignedTransfer

/-!
# Finite fibers for the constructed history-dependent modified flow

The physical backward decoder does not require a memoryless governing
rule. Applying the already proved BFK bound on the construction's regular
domain therefore gives finite actual fibers for EVERY modified governing
property, including an explicitly supplied truncation gate. No measurable
branch-selection premise is needed for this finite combinatorial result.

This does not validate a supplied truncation oracle, infer measurable flow
from an arbitrary gate, or assert a semigroup for history-dependent dynamics.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open scoped NNReal

/-- Actual free flight and the physical global collision bound place the
true initial phase in the explicit finite reverse-word image. -/
theorem initial_mem_alexanderBackwardCandidates_of_collisionBound
    {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N} (hε : 0 < ε)
    (flight : FreeFlightTrajectory ε γ) (bound : SatisfiesBFKCollisionBound ε γ)
    (T : ℝ≥0) : γ 0 ∈ alexanderBackwardCandidates ε T (γ T) := by
  classical
  have finite := bound.collisionTimesFinite.inter_of_left (Iio T)
  obtain ⟨word, actual, length⟩ := exists_actualBackwardCollisionWord_of_finite T finite
  have subset : finite.toFinset ⊆ bound.collisionTimesFinite.toFinset := by
    intro t inside
    exact bound.collisionTimesFinite.mem_toFinset.mpr (finite.mem_toFinset.mp inside).1
  have count : finite.toFinset.card ≤ (collisionTimes ε γ).ncard := by
    rw [Set.ncard_eq_toFinset_card _ bound.collisionTimesFinite]
    exact Finset.card_le_card subset
  have realCount : (word.length : ℝ) ≤ bFKCollisionBound N := by
    rw [length]
    have castCount : (finite.toFinset.card : ℝ) ≤ (collisionTimes ε γ).ncard := by
      exact_mod_cast count
    exact castCount.trans bound.collisionCount_le
  exact ⟨word, Nat.le_floor realCount, actual.decode_initial hε bound.admissible flight⟩

/-- Every actual modified certificate on the construction's regular
domain is decoded by a word whose length is bounded by the proved BFK
constant. No inverse or finite-word witness is a caller premise. -/
theorem ModifiedDynamicsCertificate.initial_mem_backwardCandidates_of_notMem_exceptional
    {d N : ℕ} {ε : ℝ} {Pro : ModifiedGoverningProperty d N ε}
    {Z : Boltzmann.Configuration d N} (certificate : ModifiedDynamicsCertificate ε Pro Z)
    (regular : Z ∉ alexanderDynamicalExceptionalSet d N ε) (T : ℝ≥0) :
    Z ∈ alexanderBackwardCandidates ε T (certificate.trajectory T) := by
  have decoded := initial_mem_alexanderBackwardCandidates_of_collisionBound certificate.diameter_positive
    certificate.freeFlightTrajectory
    (certificate.satisfiesBFKCollisionBound_of_notMem_exceptional regular) T
  simpa only [certificate.initial] using decoded

/-- Every target fiber of the constructed modified raw flow is finite,
even for history-dependent gates. Its stationary exceptional fallback
adds at most the target itself. No gate measurability is inferred. -/
theorem finite_fiber_alexanderModifiedFlow
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε)
    (Pro : ModifiedGoverningProperty d N ε) (T : ℝ≥0)
    (W : Boltzmann.Configuration d N) :
    {Z | (alexanderModifiedDynamicsRegularRealization hd hε Pro).flowMap T Z = W}.Finite := by
  let realization := alexanderModifiedDynamicsRegularRealization hd hε Pro
  apply ((Set.finite_singleton W).union (finite_alexanderBackwardCandidates ε T W)).subset
  intro Z endpoint
  by_cases exceptional : Z ∈ realization.exceptional
  · apply Or.inl
    change Z = W
    change realization.flowMap T Z = W at endpoint
    simpa only [ModifiedDynamicsRegularRealization.flowMap,
      ModifiedDynamicsRegularRealization.trajectory,
      ModifiedDynamicsRegularRealization.extendTrajectory, dite_eq_left exceptional] using endpoint
  · apply Or.inr
    let certificate := realization.certificate Z exceptional
    have hflow : realization.flowMap T Z = certificate.trajectory T := by
      change realization.extendTrajectory (fun initial _ => initial) Z T = _
      rw [realization.extendTrajectory_eq_certificate _ exceptional]
    have decoded := certificate.initial_mem_backwardCandidates_of_notMem_exceptional exceptional T
    rwa [← hflow, endpoint] at decoded

/-- The actual constructed modified-flow signed series is summable at
every target for every real function, without an integrability assumption.
This applies to any supplied history-dependent gate but does not prove
the independent source correctness of that gate's history semantics. -/
theorem summable_alexanderModifiedFlow_fiber
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε)
    (Pro : ModifiedGoverningProperty d N ε) (t : ℝ≥0)
    (f : Boltzmann.Configuration d N → ℝ) (W : Boltzmann.Configuration d N) :
    Summable (fun Z : {Z : Boltzmann.Configuration d N //
      (alexanderModifiedDynamicsRegularRealization hd hε Pro).flowMap t Z = W} => f Z.1) :=
  summable_phaseFiber_of_finite _ (finite_fiber_alexanderModifiedFlow hd hε Pro t) f W

end Boltzmann.HardSphere
