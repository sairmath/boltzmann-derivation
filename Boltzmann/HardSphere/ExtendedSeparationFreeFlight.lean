module

public import Boltzmann.HardSphere.ExtendedDynamics
public import Boltzmann.HardSphere.FreeFlightVirtualPhase

/-!
# Separation after an actual binary collision

Locked source: arXiv:2408.07818v3, equations (1.2)--(1.3), Definition 3.7
and Remark 4.2 (printed p. 35).

These are local prerequisites for the separation question. An actual
colliding pair remains separated throughout the following collision-free
interval, including both endpoints. This does not assert the same result
for a different pair that happens to be in contact at that collision time.
The latter distinction matters for the non-strict assertion in Remark 4.2.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Filter
open scoped NNReal InnerProductSpace

noncomputable section

/-- Free flight from a contact with nonnegative outgoing radial velocity
stays outside the original closed exclusion ball, including elapsed time zero. -/
theorem PostcollisionalAtNormal.freeTransport_separated
    {d : ℕ} {epsilon : ℝ} {z z' : Boltzmann.PhasePoint d}
    {omega : Boltzmann.Velocity d}
    (h : PostcollisionalAtNormal epsilon z z' omega)
    {r : ℝ} (hr : 0 ≤ r) :
    epsilon ≤ dist
      (Boltzmann.position (Boltzmann.Kinetic.freeTransport r z))
      (Boltzmann.position (Boltzmann.Kinetic.freeTransport r z')) := by
  have hunit : ⟪omega, omega⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, h.1.2]
    norm_num
  have hradial : 0 ≤ ⟪Boltzmann.velocity z - Boltzmann.velocity z', omega⟫_ℝ := h.2
  have hdiff :
      Boltzmann.position (Boltzmann.Kinetic.freeTransport r z) -
        Boltzmann.position (Boltzmann.Kinetic.freeTransport r z') =
      epsilon • omega + r • (Boltzmann.velocity z - Boltzmann.velocity z') := by
    change z.1 + r • z.2 - (z'.1 + r • z'.2) = _
    rw [smul_sub, ← h.1.1]
    change z.1 + r • z.2 - (z'.1 + r • z'.2) = z.1 - z'.1 + (r • z.2 - r • z'.2)
    abel
  rw [dist_eq_norm, hdiff]
  calc
    epsilon ≤ epsilon + r * ⟪Boltzmann.velocity z - Boltzmann.velocity z', omega⟫_ℝ :=
      le_add_of_nonneg_right (mul_nonneg hr hradial)
    _ = ⟪epsilon • omega + r • (Boltzmann.velocity z - Boltzmann.velocity z'), omega⟫_ℝ := by
      simp only [inner_add_left, real_inner_smul_left, hunit, mul_one]
    _ ≤ ‖epsilon • omega + r • (Boltzmann.velocity z - Boltzmann.velocity z')‖ * ‖omega‖ :=
      real_inner_le_norm _ _
    _ = ‖epsilon • omega + r • (Boltzmann.velocity z - Boltzmann.velocity z')‖ := by
      rw [h.1.2, mul_one]

/-- Equation (1.2) supplies the sign needed by the free-flight separation
inequality; it is derived from the actual incoming collision condition. -/
theorem CollisionAtPair.outgoing_freeTransport_separated
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    {a : ℝ≥0} {i j : Fin N} {omega : Boltzmann.Velocity d}
    (collision : CollisionAtPair epsilon gamma a i j omega)
    {r : ℝ} (hr : 0 ≤ r) :
    epsilon ≤ dist
      (Boltzmann.position (Boltzmann.Kinetic.freeTransport r
        (phaseCollisionMap (gamma a i) (gamma a j) omega).1))
      (Boltzmann.position (Boltzmann.Kinetic.freeTransport r
        (phaseCollisionMap (gamma a i) (gamma a j) omega).2)) :=
  (phaseCollisionMap_isPostcollisional collision.precollisional.2).freeTransport_separated hr

/-- A free-flight position formula extends to both closed endpoints by
actual position continuity. Its slope is the supplied outgoing right limit,
not the incoming velocity value at the left endpoint. -/
theorem ParticleFreeFlightOn.position_eq_from_outgoing
    {d N : ℕ} {gamma : RawTrajectory d N} {i : Fin N} {a b : ℝ≥0}
    (flight : ParticleFreeFlightOn gamma i (Set.Ioo a b))
    (hab : a < b) (continuous : Continuous (trajectoryPosition gamma i))
    {v : Boltzmann.Velocity d} (outgoing : HasOutgoingVelocityAt gamma i a v)
    {t : ℝ≥0} (ht : t ∈ Set.Icc a b) :
    trajectoryPosition gamma i t = trajectoryPosition gamma i a + ((t : ℝ) - a) • v := by
  obtain ⟨x, w, hx, hw⟩ := flight
  have hclosed : Set.EqOn (trajectoryPosition gamma i)
      (fun u : ℝ≥0 => x + (u : ℝ) • w) (Set.Icc a b) := by
    rw [← closure_Ioo hab.ne]
    exact hx.closure continuous (by fun_prop)
  have heventually : ∀ᶠ u in nhdsWithin a (Set.Ioi a), trajectoryVelocity gamma i u = w := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hab]
    exact Filter.eventually_of_mem self_mem_nhdsWithin hw
  have hlimit : Tendsto (trajectoryVelocity gamma i) (nhdsWithin a (Set.Ioi a)) (nhds w) :=
    tendsto_const_nhds.congr' (heventually.mono fun _ h => h.symm)
  have hwv : w = v := tendsto_nhds_unique hlimit outgoing
  rw [hclosed ht, hclosed ⟨le_rfl, hab.le⟩, ← hwv, sub_smul]
  module

/-- On the next collision-free open interval, the actual colliding pair
remains at distance at least the diameter, at every closed-endpoint query.
This theorem uses the certificate's derived free-flight equation. -/
theorem ExtendedDynamicsCertificate.separated_after_pairCollision
    {d N : ℕ} {epsilon : ℝ} {z0 : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon z0)
    {a b t : ℝ≥0} {i j : Fin N} {omega : Boltzmann.Velocity d}
    (collision : CollisionAtPair epsilon certificate.trajectory a i j omega)
    (interval : CollisionFreeInterval epsilon certificate.trajectory a b)
    (ht : t ∈ Set.Icc a b) :
    epsilon ≤ dist (Boltzmann.position (certificate.trajectory t i))
      (Boltzmann.position (certificate.trajectory t j)) := by
  have hfirst := (certificate.freeFlightTrajectory i (interval.particle i)).position_eq_from_outgoing
    interval.1 (certificate.admissible.positionContinuous i)
    collision.hasOutgoingVelocity_first ht
  have hsecondOutgoing : HasOutgoingVelocityAt certificate.trajectory j a
      (postPartnerVelocity (Boltzmann.velocity (certificate.trajectory a i))
        (Boltzmann.velocity (certificate.trajectory a j)) omega) := by
    simpa only [postVelocity_swap_neg] using collision.swap.hasOutgoingVelocity_first
  have hsecond := (certificate.freeFlightTrajectory j (interval.particle j)).position_eq_from_outgoing
    interval.1 (certificate.admissible.positionContinuous j) hsecondOutgoing ht
  have hsep := collision.outgoing_freeTransport_separated
    (sub_nonneg.mpr (show (a : ℝ) ≤ t from ht.1))
  change epsilon ≤ dist (trajectoryPosition certificate.trajectory i t)
    (trajectoryPosition certificate.trajectory j t)
  rw [hfirst, hsecond]
  exact hsep

end

end Boltzmann.HardSphere
