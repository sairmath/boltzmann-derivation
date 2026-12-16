module

public import Boltzmann.HardSphere.AlexanderTruncatedHistoryGate
public import Boltzmann.HardSphere.AlexanderModifiedFiniteFibers

/-!
# Actual truncated histories: existence and the Alexander collision bound

This module applies the proved modified-dynamics construction to the concrete
history gate, not to a supplied C-molecule oracle. All actual finite collision
words satisfy the proved cluster induction. On the constructed regular domain
the BFK theorem supplies finiteness, after which the sharper Alexander bound
`N - 1 + Γ * N` follows for the literal global collision-time set.

The component graph has actual particles as vertices and actual collision
identities as edges. Equivalence to a source layered C-molecule, and the signed
integral theorem for this particular history-dependent flow, are not asserted
here. No no-overlap assumption is imposed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set MeasureTheory
open scoped NNReal

/-- Almost-everywhere existence and uniqueness for the computed physical
history gate on full Euclidean configuration space, with no reduction oracle. -/
theorem alexanderTruncatedHistoryDynamicsWellDefinedAE {d N : ℕ} {ε : ℝ}
    (hd : 2 ≤ d) (hε : 0 < ε) (Λ Γ : ℕ) :
    ModifiedDynamicsWellDefinedAE (d := d) (N := N) ε
      (alexanderTruncatedHistoryGoverningProperty Λ Γ) :=
  modifiedDynamicsWellDefinedAE_of_dimension_diameter hd hε _

/-- The actual regular representative of this particular history-dependent
flow, retaining the same fixed null exceptional set and stationary fallback. -/
def alexanderTruncatedHistoryRegularRealization {d N : ℕ} {ε : ℝ}
    (hd : 2 ≤ d) (hε : 0 < ε) (Λ Γ : ℕ) :
    ModifiedDynamicsRegularRealization (d := d) (N := N) ε
      (alexanderTruncatedHistoryGoverningProperty Λ Γ) :=
  alexanderModifiedDynamicsRegularRealization hd hε _

/-- Every actual finite prefix satisfies both component bounds, with its
literal event-position graph and incoming observation convention. -/
theorem ModifiedDynamicsCertificate.truncatedWord_cluster_bounds
    {d N Λ Γ : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate ε (alexanderTruncatedHistoryGoverningProperty Λ Γ) Z)
    (hΛ : 1 ≤ Λ) {T : ℝ≥0} {word : List (AlexanderBackwardPair N)}
    (actual : ActualBackwardCollisionWord ε certificate.trajectory T word) :
    AlexanderTruncatedGraphInvariant (alexanderCollisionWordGraph word) Λ Γ ∧
      word.length ≤ N - 1 + Γ * N :=
  ⟨(certificate.truncatedCollisionWord actual).invariant hΛ,
    (certificate.truncatedCollisionWord actual).length_le hΛ⟩

/-- The preliminary truncated estimate from `Alexander.tex` for the actual
global collision carrier. Finiteness is proved by BFK before `ncard` is used. -/
theorem ModifiedDynamicsCertificate.truncatedCollisionCount_le
    {d N Λ Γ : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate ε (alexanderTruncatedHistoryGoverningProperty Λ Γ) Z)
    (hΛ : 1 ≤ Λ) (regular : Z ∉ alexanderDynamicalExceptionalSet d N ε) :
    (collisionTimes ε certificate.trajectory).Finite ∧
      (collisionTimes ε certificate.trajectory).ncard ≤ N - 1 + Γ * N := by
  classical
  have finite := (certificate.satisfiesBFKCollisionBound_of_notMem_exceptional regular).collisionTimesFinite
  let times := finite.toFinset
  let T : ℝ≥0 := times.sup id + 1
  have before (t : ℝ≥0) (collision : t ∈ collisionTimes ε certificate.trajectory) : t < T := by
    have ht : t ∈ times := finite.mem_toFinset.mpr collision
    have le : t ≤ times.sup id := Finset.le_sup (f := id) ht
    exact lt_of_le_of_lt le (lt_add_of_pos_right _ zero_lt_one)
  have carrier : collisionTimes ε certificate.trajectory ∩ Iio T =
      collisionTimes ε certificate.trajectory := by
    ext t
    exact ⟨fun h => h.1, fun h => ⟨h, before t h⟩⟩
  have finitePrefix := finite.inter_of_left (Iio T)
  obtain ⟨word, actual, length⟩ := exists_actualBackwardCollisionWord_of_finite T finitePrefix
  have count : word.length = (collisionTimes ε certificate.trajectory).ncard := by
    rw [length, ← Set.ncard_eq_toFinset_card _ finitePrefix, carrier]
  refine ⟨finite, ?_⟩
  rw [← count]
  exact (certificate.truncatedCollisionWord actual).length_le hΛ

/-- The sharper collision bound holds almost everywhere for this SAME raw
representative; no arbitrary exceptional certificate is manufactured. -/
theorem ae_alexanderTruncatedHistory_collisionCount_le {d N Λ Γ : ℕ} {ε : ℝ}
    (hd : 2 ≤ d) (hε : 0 < ε) (hΛ : 1 ≤ Λ) :
    ∀ᵐ Z : Boltzmann.Configuration d N ∂volume,
      (collisionTimes ε ((alexanderTruncatedHistoryRegularRealization hd hε Λ Γ).trajectory Z)).Finite ∧
      (collisionTimes ε ((alexanderTruncatedHistoryRegularRealization hd hε Λ Γ).trajectory Z)).ncard ≤
        N - 1 + Γ * N := by
  let realization := alexanderTruncatedHistoryRegularRealization (N := N) hd hε Λ Γ
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp realization.exceptional_null] with Z hZ
  change (collisionTimes ε (realization.trajectory Z)).Finite ∧ _
  rw [ModifiedDynamicsRegularRealization.trajectory,
    realization.extendTrajectory_eq_certificate _ hZ]
  exact (realization.certificate Z hZ).truncatedCollisionCount_le hΛ hZ

end Boltzmann.HardSphere
