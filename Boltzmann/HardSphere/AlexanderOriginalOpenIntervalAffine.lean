module

public import Boltzmann.HardSphere.AlexanderOriginalOpenIntervalGap
public import Boltzmann.Kinetic.FreeTransport

/-!
# Genuine right affine germs from local original laws

The outgoing velocities below are obtained from the literal source laws:
an actual participating label has its reflected pair limit, while an
actual nonparticipating label has continuous velocity. In particular,
the incoming value at the starting time is not silently replaced by its
outgoing reflection.

The integration helper differentiates the actual real-time phase path
on an actual collision-free open interval. Its velocity is constant and
its position is affine there. Actual position continuity and incoming
left continuity retain the incoming right endpoint, even if that endpoint
is a collision. The final theorem supplies its own interval from the
proved local right contact-free gap; no free-flight certificate, global
extension, no-simultaneity, local-finiteness or strict-incoming premise is
an input. All clocks and intervals remain real, including negative times.

This is a right-germ theorem, not yet full local uniqueness or a global
extension theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open Boltzmann.Kinetic
open scoped Topology

/-- At an interior time, the literal local laws give genuine outgoing
velocities and the full-configuration strict-right limit. Every actual
ordered event fixes its first outgoing component by the real reflection;
every nonparticipating label retains its incoming velocity. Simultaneous
events are allowed, and there is no positive-diameter assumption. -/
theorem OriginalHardSphereTrajectoryOnOpenInterval.exists_outgoingVelocities
    {d N : ℕ} {ε a b t : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (ht : t ∈ Ioo a b) :
    ∃ V : Fin N → Boltzmann.Velocity d,
      Tendsto Γ (𝓝[>] t) (𝓝 (fun i => ((Γ t i).1, V i))) ∧
      (∀ (i j : Fin N) (ω : Boltzmann.Velocity d),
        RealTimeOriginalCollisionAtPair ε Γ t i j ω →
          V i = postVelocity (Γ t i).2 (Γ t j).2 ω) ∧
      (∀ i : Fin N, ¬ RealTimeOriginalParticleCollisionAt ε Γ i t →
        V i = (Γ t i).2) := by
  classical
  have particle (i : Fin N) : ∃ v : Boltzmann.Velocity d,
      Tendsto (fun s => (Γ s i).2) (𝓝[>] t) (𝓝 v) := by
    by_cases participates : RealTimeOriginalParticleCollisionAt ε Γ i t
    · obtain ⟨j, ω, collision⟩ := participates
      exact ⟨postVelocity (Γ t i).2 (Γ t j).2 ω,
        collision.hasOutgoingVelocity_first⟩
    · have continuous : ContinuousAt (fun s => (Γ s i).2) t := by
        by_contra discontinuous
        exact participates
          ((original.particleCollision_iff_velocityDiscontinuous i t ht).mpr discontinuous)
      exact ⟨(Γ t i).2, continuous.tendsto.mono_left nhdsWithin_le_nhds⟩
  choose V outgoing using particle
  refine ⟨V, ?_, ?_, ?_⟩
  · apply tendsto_pi_nhds.mpr
    intro i
    exact ((original.positionContinuous i t ht).tendsto.mono_left
      nhdsWithin_le_nhds).prodMk_nhds (outgoing i)
  · intro i j ω collision
    exact tendsto_nhds_unique (outgoing i) collision.hasOutgoingVelocity_first
  · intro i noCollision
    have continuous : ContinuousAt (fun s => (Γ s i).2) t := by
      by_contra discontinuous
      exact noCollision
        ((original.particleCollision_iff_velocityDiscontinuous i t ht).mpr discontinuous)
    exact tendsto_nhds_unique (outgoing i)
      (continuous.tendsto.mono_left nhdsWithin_le_nhds)

/-- Integrating the actual local free derivative on an open real interval
gives constant velocity and affine position for a selected label. The
no-event condition is the literal original particle-collision predicate
of this same path; no separately realized free candidate is supplied. -/
theorem OriginalHardSphereTrajectoryOnOpenInterval.intervalFreeFlight
    {d N : ℕ} {ε a b r s : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (inside : Ioo r s ⊆ Ioo a b) (i : Fin N)
    (noCollision : ∀ u ∈ Ioo r s,
      ¬ RealTimeOriginalParticleCollisionAt ε Γ i u) :
    ∃ x₀ : Boltzmann.Position d, ∃ v : Boltzmann.Velocity d,
      (∀ u ∈ Ioo r s, (Γ u i).1 = x₀ + u • v) ∧
      (∀ u ∈ Ioo r s, (Γ u i).2 = v) := by
  let q : ℝ → Boltzmann.Position d := fun u => (Γ u i).1
  let velocity : ℝ → Boltzmann.Velocity d := fun u => (Γ u i).2
  have phaseDerivative : ∀ u ∈ Ioo r s,
      HasDerivAt (fun x => Γ x i) (velocity u, 0) u := by
    intro u hu
    exact original.freeFlight i u (inside hu) (noCollision u hu)
  have velocityDerivative : ∀ u ∈ Ioo r s, HasDerivAt velocity 0 u := by
    intro u hu
    simpa [velocity] using (phaseDerivative u hu).hasFDerivAt.snd.hasDerivAt
  have velocityDifferentiable : DifferentiableOn ℝ velocity (Ioo r s) := by
    intro u hu
    exact (velocityDerivative u hu).differentiableAt.differentiableWithinAt
  have velocityDerivativeZero : EqOn (deriv velocity) 0 (Ioo r s) := by
    intro u hu
    simpa using (velocityDerivative u hu).deriv
  obtain ⟨v, constantVelocity⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    isPreconnected_Ioo velocityDifferentiable velocityDerivativeZero
  have positionDerivative : ∀ u ∈ Ioo r s, HasDerivAt q v u := by
    intro u hu
    have first : HasDerivAt q (velocity u) u := by
      simpa [q] using (phaseDerivative u hu).hasFDerivAt.fst.hasDerivAt
    simpa [constantVelocity u hu] using first
  have positionDifferentiable : DifferentiableOn ℝ q (Ioo r s) := by
    intro u hu
    exact (positionDerivative u hu).differentiableAt.differentiableWithinAt
  let linear : ℝ → Boltzmann.Position d := fun u => u • v
  have linearDerivative (u : ℝ) : HasDerivAt linear v u := by
    simpa [linear] using (hasDerivAt_id u).smul_const v
  have linearDifferentiable : DifferentiableOn ℝ linear (Ioo r s) := by
    intro u _hu
    exact (linearDerivative u).differentiableAt.differentiableWithinAt
  have sameDerivative : EqOn (deriv q) (deriv linear) (Ioo r s) := by
    intro u hu
    rw [(positionDerivative u hu).deriv, (linearDerivative u).deriv]
  obtain ⟨x₀, affinePosition⟩ := isOpen_Ioo.exists_eq_add_of_deriv_eq
    isPreconnected_Ioo positionDifferentiable linearDifferentiable sameDerivative
  refine ⟨x₀, v, ?_, ?_⟩
  · intro u hu
    simpa only [q, linear, add_comm] using affinePosition hu
  · intro u hu
    exact constantVelocity u hu

/-- An actual local collision-free open interval integrates through its
incoming right endpoint. Its left endpoint contributes the actual outgoing
velocity, and positions remain the incoming positions. The right endpoint
may itself be a collision; only incoming left continuity is used there. -/
theorem OriginalHardSphereTrajectoryOnOpenInterval.affine_on_Ioc_of_collisionFree
    {d N : ℕ} {ε a b r s : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (hrs : r < s) (leftInside : r ∈ Ioo a b) (rightInside : s ∈ Ioo a b)
    (i : Fin N)
    (noCollision : ∀ u ∈ Ioo r s,
      ¬ RealTimeOriginalParticleCollisionAt ε Γ i u)
    (v : Boltzmann.Velocity d)
    (outgoing : Tendsto (fun u => (Γ u i).2) (𝓝[>] r) (𝓝 v)) :
    ∀ u ∈ Ioc r s,
      Γ u i = freeTransport (u - r) ((Γ r i).1, v) := by
  have inside : Ioo r s ⊆ Ioo a b := by
    intro u hu
    exact ⟨leftInside.1.trans hu.1, hu.2.trans rightInside.2⟩
  obtain ⟨x₀, w, positions, velocities⟩ :=
    original.intervalFreeFlight inside i noCollision
  have intervalOutgoing : Tendsto (fun u => (Γ u i).2) (𝓝[>] r) (𝓝 w) := by
    have agreement : (fun u => (Γ u i).2) =ᶠ[𝓝[Ioo r s] r] fun _ => w :=
      Filter.eventually_of_mem self_mem_nhdsWithin velocities
    have limit : Tendsto (fun u => (Γ u i).2) (𝓝[Ioo r s] r) (𝓝 w) :=
      tendsto_const_nhds.congr' agreement.symm
    simpa only [nhdsWithin_Ioo_eq_nhdsGT hrs] using limit
  have sameVelocity : w = v := tendsto_nhds_unique intervalOutgoing outgoing
  subst w
  have positionsEq : EqOn (fun u => (Γ u i).1) (fun u => x₀ + u • v) (Ioo r s) :=
    fun u hu => positions u hu
  have positionsClosedEq : EqOn (fun u => (Γ u i).1) (fun u => x₀ + u • v)
      (Icc r s) := by
    apply positionsEq.of_subset_closure
    · intro u hu
      exact (original.positionContinuous i u
        ⟨leftInside.1.trans_le hu.1, hu.2.trans_lt rightInside.2⟩).continuousWithinAt
    · exact (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    · exact Ioo_subset_Icc_self
    · rw [closure_Ioo hrs.ne]
  have positionsClosed : ∀ u ∈ Icc r s, (Γ u i).1 = x₀ + u • v := by
    intro u hu
    exact positionsClosedEq hu
  have incomingAtRight : (Γ s i).2 = v := by
    have agreement : (fun u => (Γ u i).2) =ᶠ[𝓝[Ioo r s] s] fun _ => v :=
      Filter.eventually_of_mem self_mem_nhdsWithin velocities
    have affineLimit : Tendsto (fun u => (Γ u i).2) (𝓝[<] s) (𝓝 v) := by
      have limit : Tendsto (fun u => (Γ u i).2) (𝓝[Ioo r s] s) (𝓝 v) :=
        tendsto_const_nhds.congr' agreement.symm
      simpa only [nhdsWithin_Ioo_eq_nhdsLT hrs] using limit
    have actualLimit : Tendsto (fun u => (Γ u i).2) (𝓝[<] s) (𝓝 (Γ s i).2) :=
      (original.velocityLeftContinuous i s rightInside).mono_left
        (nhdsWithin_mono _ Iio_subset_Iic_self)
    exact tendsto_nhds_unique actualLimit affineLimit
  intro u hu
  apply Prod.ext
  · change (Γ u i).1 = (Γ r i).1 + (u - r) • v
    rw [positionsClosed u ⟨hu.1.le, hu.2⟩,
      positionsClosed r ⟨le_rfl, hrs.le⟩]
    module
  · change (Γ u i).2 = v
    rcases lt_or_eq_of_le hu.2 with before | rfl
    · exact velocities u ⟨hu.1, before⟩
    · exact incomingAtRight

/-- Every interior time has a genuine right affine interval, determined
by its actual outgoing configuration. Both the interval and its affine
formula are consequences of the local original laws. Incoming positions,
the real elapsed clock and a right endpoint strictly inside the source
interval are retained. No candidate or gap premise occurs here. -/
theorem OriginalHardSphereTrajectoryOnOpenInterval.exists_right_affine_interval
    {d N : ℕ} {ε a b t : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (hε : 0 < ε) (ht : t ∈ Ioo a b) :
    ∃ c : ℝ, ∃ V : Fin N → Boltzmann.Velocity d,
      t < c ∧ c < b ∧
      Tendsto Γ (𝓝[>] t) (𝓝 (fun i => ((Γ t i).1, V i))) ∧
      ∀ u ∈ Ioc t c, Γ u = configurationFreeTransport (u - t)
        (fun i => ((Γ t i).1, V i)) := by
  obtain ⟨c, htc, hcb, noContact⟩ :=
    original.exists_contactFree_right_interval hε ht
  obtain ⟨V, outgoing, _collisionVelocities, _freeVelocities⟩ :=
    original.exists_outgoingVelocities ht
  refine ⟨c, V, htc, hcb, outgoing, ?_⟩
  intro u hu
  funext i
  have noCollision : ∀ s ∈ Ioo t c,
      ¬ RealTimeOriginalParticleCollisionAt ε Γ i s := by
    rintro s hs ⟨j, ω, collision⟩
    exact noContact s ⟨hs.1, hs.2.le⟩ i j
      (contactAtNormal_dist hε.le collision.contact)
  have particleOutgoing : Tendsto (fun s => (Γ s i).2) (𝓝[>] t) (𝓝 (V i)) :=
    continuous_snd.continuousAt.tendsto.comp (outgoing.apply_nhds i)
  exact original.affine_on_Ioc_of_collisionFree htc ht ⟨ht.1.trans htc, hcb⟩
    i noCollision (V i) particleOutgoing u hu

end Boltzmann.HardSphere
