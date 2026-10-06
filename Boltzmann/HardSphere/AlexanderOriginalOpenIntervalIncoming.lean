module

public import Boltzmann.HardSphere.AlexanderOriginalOpenIntervalAffine

/-!
# Strict incoming contacts and matching from local original laws

At an interior actual collision, the already derived right affine germ
and the local nonoverlap law force its outgoing normal relative velocity
to be nonnegative. The genuine elastic pair limit negates this scalar,
so the incoming collision coefficient is nonpositive. Its independently
proved nonzero value makes the incoming inequality strict.

Two actual events sharing a first label prescribe the same genuine
outgoing velocity. Strictly negative coefficients and unit oriented
normals then identify their impulses, normals and partner positions.
Positive-diameter nonoverlap finally identifies the actual partner labels.
Thus the active contact graph is a matching, including at a simultaneous
collection of disjoint events. Its ordinary-locus property is derived
from the same literal local laws and their previously proved nongrazing
consequence.

No global extension, no-simultaneity, local-finiteness, dimension lower
bound, externally supplied affine germ or strict-incoming premise is
assumed. All statements retain the given incoming configuration and the
explicit membership of the observation time in the open real interval.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open Boltzmann.Kinetic
open scoped Topology InnerProductSpace

private theorem inner_nonneg_of_local_outgoing_nonoverlap {d : ℕ}
    (ω w : Boltzmann.Velocity d) {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L)
    (hω : ‖ω‖ = 1)
    (h : ∀ s : ℝ, 0 < s → s < L → ε ≤ ‖ε • ω + s • w‖) :
    0 ≤ ⟪w, ω⟫_ℝ := by
  by_contra hnot
  have hc : ⟪w, ω⟫_ℝ < 0 := lt_of_not_ge hnot
  let s : ℝ := min (L / 2) ((-ε * ⟪w, ω⟫_ℝ) / (‖w‖ ^ 2 + 1))
  have hden : 0 < ‖w‖ ^ 2 + 1 := by positivity
  have hs : 0 < s := lt_min (half_pos hL) (div_pos (by nlinarith) hden)
  have hsL : s < L := (min_le_left _ _).trans_lt (by linarith)
  have hsmall : s * (‖w‖ ^ 2 + 1) ≤ -ε * ⟪w, ω⟫_ℝ :=
    (le_div_iff₀ hden).mp (min_le_right _ _)
  have hsmall' := mul_le_mul_of_nonneg_left hsmall hs.le
  have hnorm := sq_le_sq₀ hε.le (norm_nonneg (ε • ω + s • w)) |>.mpr (h s hs hsL)
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, hω, real_inner_smul_left, real_inner_smul_right,
    ← real_inner_comm ω w] at hnorm
  have hneg : ε * s * ⟪w, ω⟫_ℝ < 0 := mul_neg_of_pos_of_neg (mul_pos hε hs) hc
  nlinarith

/-- An actual collision inside a literal local original trajectory is
strictly incoming. Nonoverlap on the derived actual right affine interval
proves the weak sign, and the genuine left/right discontinuity proves that
the coefficient is nonzero. No incoming-sign or free-germ premise occurs. -/
theorem OriginalHardSphereTrajectoryOnOpenInterval.collisionCoefficient_lt_zero
    {d N : ℕ} {ε a b t : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (hε : 0 < ε) (ht : t ∈ Ioo a b)
    {i j : Fin N} {ω : Boltzmann.Velocity d}
    (collision : RealTimeOriginalCollisionAtPair ε Γ t i j ω) :
    collisionCoefficient (Γ t i).2 (Γ t j).2 ω < 0 := by
  obtain ⟨c, V, htc, hcb, outgoing, affine⟩ :=
    original.exists_right_affine_interval hε ht
  have firstOutgoing : Tendsto (fun s => (Γ s i).2) (𝓝[>] t) (𝓝 (V i)) :=
    continuous_snd.continuousAt.tendsto.comp (outgoing.apply_nhds i)
  have secondOutgoing : Tendsto (fun s => (Γ s j).2) (𝓝[>] t) (𝓝 (V j)) :=
    continuous_snd.continuousAt.tendsto.comp (outgoing.apply_nhds j)
  have firstVelocity : V i = postVelocity (Γ t i).2 (Γ t j).2 ω :=
    tendsto_nhds_unique firstOutgoing collision.hasOutgoingVelocity_first
  have reflectedSecond : Tendsto (fun s => (Γ s j).2) (𝓝[>] t)
      (𝓝 (postPartnerVelocity (Γ t i).2 (Γ t j).2 ω)) := by
    have projected := (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp
      collision.outgoing
    simpa only [Function.comp_def, phaseCollisionMap, Boltzmann.velocity] using projected
  have secondVelocity : V j = postPartnerVelocity (Γ t i).2 (Γ t j).2 ω :=
    tendsto_nhds_unique secondOutgoing reflectedSecond
  have nonoverlapAfter : ∀ s : ℝ, 0 < s → s < c - t →
      ε ≤ ‖ε • ω + s • (V i - V j)‖ := by
    intro s hs hsL
    have after : t < t + s := by linarith
    have before : t + s < c := by linarith
    have positionDifference : (Γ (t + s) i).1 - (Γ (t + s) j).1 =
        ε • ω + s • (V i - V j) := by
      rw [affine (t + s) ⟨after, before.le⟩]
      change (Γ t i).1 + (t + s - t) • V i -
        ((Γ t j).1 + (t + s - t) • V j) = ε • ω + s • (V i - V j)
      rw [add_sub_cancel_left, ← collision.contact.1]
      module
    have separated := original.remainsNonoverlapping (t + s)
      ⟨ht.1.trans after, before.trans hcb⟩ i j collision.distinct
    rw [dist_eq_norm] at separated
    change ε ≤ ‖(Γ (t + s) i).1 - (Γ (t + s) j).1‖ at separated
    simpa only [positionDifference] using separated
  have sign := inner_nonneg_of_local_outgoing_nonoverlap ω (V i - V j) hε
    (sub_pos.mpr htc) collision.contact.2 nonoverlapAfter
  change 0 ≤ collisionCoefficient (V i) (V j) ω at sign
  rw [firstVelocity, secondVelocity, collisionCoefficient_post _ _ _ collision.contact.2] at sign
  exact lt_of_le_of_ne (by linarith) (original.collisionCoefficient_ne_zero ht collision)

/-- Two actual local events sharing the first label have the same partner
and oriented normal. The proof uses genuine unique outgoing velocity,
derived strict incoming coefficients, and local nonoverlap at that same
time. It does not assume an active matching or no simultaneous collisions. -/
theorem OriginalHardSphereTrajectoryOnOpenInterval.collisionPartner_and_normal_eq_of_shared_first
    {d N : ℕ} {ε a b t : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (hε : 0 < ε) (ht : t ∈ Ioo a b)
    {i j k : Fin N} {ω η : Boltzmann.Velocity d}
    (first : RealTimeOriginalCollisionAtPair ε Γ t i j ω)
    (second : RealTimeOriginalCollisionAtPair ε Γ t i k η) :
    j = k ∧ ω = η := by
  have firstNegative := original.collisionCoefficient_lt_zero hε ht first
  have secondNegative := original.collisionCoefficient_lt_zero hε ht second
  have sameOutgoing : postVelocity (Γ t i).2 (Γ t j).2 ω =
      postVelocity (Γ t i).2 (Γ t k).2 η :=
    tendsto_nhds_unique first.hasOutgoingVelocity_first second.hasOutgoingVelocity_first
  have impulse : collisionCoefficient (Γ t i).2 (Γ t j).2 ω • ω =
      collisionCoefficient (Γ t i).2 (Γ t k).2 η • η :=
    sub_right_inj.mp sameOutgoing
  have sameNorm := congrArg norm impulse
  simp only [norm_smul, Real.norm_eq_abs, first.contact.2, second.contact.2,
    mul_one, abs_of_neg firstNegative, abs_of_neg secondNegative] at sameNorm
  have sameCoefficient : collisionCoefficient (Γ t i).2 (Γ t j).2 ω =
      collisionCoefficient (Γ t i).2 (Γ t k).2 η := neg_injective sameNorm
  have sameNormal : ω = η := by
    apply smul_right_injective _ firstNegative.ne
    simpa only [← sameCoefficient] using impulse
  have samePosition : (Γ t j).1 = (Γ t k).1 := by
    apply sub_right_inj.mp
    calc
      (Γ t i).1 - (Γ t j).1 = ε • ω := first.contact.1
      _ = ε • η := by rw [sameNormal]
      _ = (Γ t i).1 - (Γ t k).1 := second.contact.1.symm
  refine ⟨?_, sameNormal⟩
  by_contra distinct
  have separated := original.remainsNonoverlapping t ht j k distinct
  change ε ≤ dist (Γ t j).1 (Γ t k).1 at separated
  have impossible : ε ≤ 0 := by
    simpa only [samePosition, dist_self] using separated
  exact (not_le_of_gt hε) impossible

/-- Actual active contacts at every interior time form a matching.
Shared-particle contacts are ruled out by the original local binary laws;
disjoint simultaneous contacts remain in the literal active carrier. -/
theorem OriginalHardSphereTrajectoryOnOpenInterval.activeContactsFormMatching_of_original
    {d N : ℕ} {ε a b t : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (hε : 0 < ε) (ht : t ∈ Ioo a b) :
    ActiveContactsFormMatching ε (Γ t) := by
  intro i j k firstContact secondContact
  obtain ⟨ω, first⟩ :=
    (original.exists_collisionAtPair_iff_dist_eq hε ht firstContact.1).mpr firstContact.2
  obtain ⟨η, second⟩ :=
    (original.exists_collisionAtPair_iff_dist_eq hε ht secondContact.1).mpr secondContact.2
  exact (original.collisionPartner_and_normal_eq_of_shared_first hε ht first second).1

/-- Every literal local original state at an interior time lies in the
existing ordinary collision locus. Both matching and nongrazing follow
from the source laws, rather than being extra realization assumptions. -/
theorem OriginalHardSphereTrajectoryOnOpenInterval.alexanderOrdinaryCollisionState_of_original
    {d N : ℕ} {ε a b t : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (hε : 0 < ε) (ht : t ∈ Ioo a b) :
    AlexanderOrdinaryCollisionState ε (Γ t) :=
  alexanderOrdinaryCollisionState_iff.mpr
    ⟨original.activeContactsFormMatching_of_original hε ht,
      original.hasNoGrazingContact hε ht⟩

end Boltzmann.HardSphere
