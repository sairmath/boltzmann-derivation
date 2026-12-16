module

public import Boltzmann.HardSphere.AlexanderOriginalRealTimeFlow
public import Boltzmann.HardSphere.AlexanderOriginalReverseVolume

/-!
# Whole-real-time volume transport on the actual original invariant carrier

The total representative below uses the actual real-time equivalence on
the proved conull physical carrier and a stationary, uncertified fallback
elsewhere. At positive times it equals the actual original forward map
almost everywhere. At negative times it equals the explicit reversed
endpoint almost everywhere, by genuine right inversion and core bijectivity.
The proved forward and reversed volume laws then apply to all real times.

The exact conclusion is AE measurability and equality of pushforward
nonoverlap volume. Borel measurability of a raw null-modified representative
is not asserted. Physical trajectory laws apply on the displayed invariant
carrier, not on the stationary complement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory Set
open scoped NNReal

/-- The actual all-real-time core flow, extended stationarily outside its
proved invariant carrier. The complement is not physically certified. -/
def alexanderOriginalRealTimeFlow
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (t : ℝ)
    (Z : Boltzmann.Configuration d N) : Boltzmann.Configuration d N := by
  classical
  exact if member : Z ∈ alexanderOriginalInvariantCarrier d N ε then
    (alexanderOriginalRealTimeEquiv hε t ⟨Z, member⟩ : Boltzmann.Configuration d N) else Z

/-- On the actual invariant source, the total representative is exactly
the certified real-time trajectory. -/
theorem alexanderOriginalRealTimeFlow_eq_trajectory
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (Z : alexanderOriginalInvariantCarrier d N ε) :
    (fun t => alexanderOriginalRealTimeFlow hε t Z) =
      alexanderOriginalRealTimeTrajectory hε Z := by
  funext t
  simp only [alexanderOriginalRealTimeFlow, dite_eq_left Z.property,
    alexanderOriginalRealTimeTrajectory]

/-- The raw representative has the exact initial identity, including its
explicitly stationary complement. -/
theorem alexanderOriginalRealTimeFlow_zero
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (Z : Boltzmann.Configuration d N) :
    alexanderOriginalRealTimeFlow hε 0 Z = Z := by
  classical
  by_cases member : Z ∈ alexanderOriginalInvariantCarrier d N ε
  · simp only [alexanderOriginalRealTimeFlow, dite_eq_left member,
      alexanderOriginalRealTimeEquiv_zero, Equiv.refl_apply]
  · simp only [alexanderOriginalRealTimeFlow, dite_eq_right member]

/-- The total representative inherits the real-time group composition
law on the core and has the identity action on its complement. -/
theorem alexanderOriginalRealTimeFlow_add
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (s t : ℝ) (Z : Boltzmann.Configuration d N) :
    alexanderOriginalRealTimeFlow hε (s + t) Z =
      alexanderOriginalRealTimeFlow hε t (alexanderOriginalRealTimeFlow hε s Z) := by
  classical
  by_cases member : Z ∈ alexanderOriginalInvariantCarrier d N ε
  · have imageMember := (alexanderOriginalRealTimeEquiv hε s ⟨Z, member⟩).property
    simp only [alexanderOriginalRealTimeFlow, dite_eq_left member, dite_eq_left imageMember,
      alexanderOriginalRealTimeEquiv_add, Equiv.trans_apply]
  · simp only [alexanderOriginalRealTimeFlow, dite_eq_right member]

/-- At every fixed nonnegative time the real-time representative agrees
almost everywhere with the actual original forward map. -/
theorem alexanderOriginalRealTimeFlow_coe_ae
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (T : ℝ≥0) :
    alexanderOriginalRealTimeFlow (d := d) (N := N) hε (T : ℝ) =ᵐ[
      volume.restrict (Boltzmann.nonoverlapSet d N ε)] alexanderOriginalFlow ε T := by
  filter_upwards [ae_mem_alexanderOriginalInvariantCarrier (N := N) hd hε] with Z member
  simp only [alexanderOriginalRealTimeFlow, dite_eq_left member,
    alexanderOriginalRealTimeEquiv_coe, alexanderOriginalInvariantEquiv_apply]

/-- At every fixed negative time the actual core inverse agrees almost
everywhere with the explicit reversed endpoint. This uses the proved
physical right inverse and actual core bijectivity, not an assumption
that naive reversal is correct at every incoming contact state. -/
theorem alexanderOriginalRealTimeFlow_neg_coe_ae
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (T : ℝ≥0) :
    alexanderOriginalRealTimeFlow (d := d) (N := N) hε (-(T : ℝ)) =ᵐ[
      volume.restrict (Boltzmann.nonoverlapSet d N ε)] alexanderOriginalReverseCandidate ε T := by
  filter_upwards [ae_mem_alexanderOriginalInvariantCarrier (N := N) hd hε,
    alexanderOriginalReverseCandidate_mem_invariantCarrier_ae (N := N) hd hε T,
    alexanderOriginalFlow_reverseCandidate_ae (N := N) hd hε T] with Y member past reaches
  have forward : alexanderOriginalInvariantEquiv hε T
      ⟨alexanderOriginalReverseCandidate ε T Y, past⟩ = ⟨Y, member⟩ :=
    Subtype.ext reaches
  have inverse : (alexanderOriginalInvariantEquiv hε T).symm ⟨Y, member⟩ =
      ⟨alexanderOriginalReverseCandidate ε T Y, past⟩ := by
    rw [← forward, Equiv.symm_apply_apply]
  simp only [alexanderOriginalRealTimeFlow, dite_eq_left member,
    alexanderOriginalRealTimeEquiv_neg, alexanderOriginalRealTimeEquiv_coe]
  exact congrArg Subtype.val inverse

/-- For every real time, the actual original representative is AE
measurable and preserves the literal nonoverlap-restricted configuration
volume. Only finite Euclidean dimension at least two and positive diameter
are assumed; no inverse, measurable selector or local Jacobian certificate
is an external premise. -/
theorem aemeasurable_map_alexanderOriginalRealTimeFlow
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (t : ℝ) :
    AEMeasurable (alexanderOriginalRealTimeFlow (d := d) (N := N) hε t)
        (volume.restrict (Boltzmann.nonoverlapSet d N ε)) ∧
      Measure.map (alexanderOriginalRealTimeFlow hε t)
        (volume.restrict (Boltzmann.nonoverlapSet d N ε)) =
        volume.restrict (Boltzmann.nonoverlapSet d N ε) := by
  by_cases nonnegative : 0 ≤ t
  · have same := alexanderOriginalRealTimeFlow_coe_ae (N := N) hd hε t.toNNReal
    rw [Real.coe_toNNReal _ nonnegative] at same
    obtain ⟨measurable, preserves⟩ := aemeasurable_map_alexanderOriginalFlow (N := N) hd hε t.toNNReal
    exact ⟨measurable.congr same.symm, (Measure.map_congr same).trans preserves⟩
  · have nonpositive : t ≤ 0 := le_of_not_ge nonnegative
    have clock : -((-t).toNNReal : ℝ) = t := by
      rw [Real.coe_toNNReal _ (neg_nonneg.mpr nonpositive), neg_neg]
    have same := alexanderOriginalRealTimeFlow_neg_coe_ae (N := N) hd hε (-t).toNNReal
    rw [clock] at same
    obtain ⟨measurable, preserves⟩ :=
      aemeasurable_map_alexanderOriginalReverseCandidate (N := N) hd hε (-t).toNNReal
    exact ⟨measurable.congr same.symm, (Measure.map_congr same).trans preserves⟩

/-- Almost every physical state follows a literal all-real-time original
trajectory under the same representative whose exact group and volume
laws are proved above. The stationary fallback is never silently certified. -/
theorem alexanderOriginalRealTimeFlow_original_ae
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) :
    ∀ᵐ Z : Boltzmann.Configuration d N ∂volume.restrict (Boltzmann.nonoverlapSet d N ε),
      RealTimeOriginalHardSphereTrajectory ε (fun t => alexanderOriginalRealTimeFlow hε t Z) := by
  filter_upwards [ae_mem_alexanderOriginalInvariantCarrier (N := N) hd hε] with Z member
  rw [alexanderOriginalRealTimeFlow_eq_trajectory hε ⟨Z, member⟩]
  exact alexanderOriginalRealTimeTrajectory_spec hε ⟨Z, member⟩

end Boltzmann.HardSphere
