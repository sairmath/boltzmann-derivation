module

public import Boltzmann.HardSphere.CollisionQuotient
public import Boltzmann.HardSphere.OriginalFlow

/-!
# Original trajectories on Alexander's ordinary collision locus

This file connects the paper-facing path predicate from Definition 1.1 and
the no-simultaneous-collision conclusion of Proposition 1.2 to the ordinary
collision locus used in Alexander's quotient construction.

At every time, active contacts form a matching because Definition 1.1 turns
every contact into a collision and Proposition 1.2 excludes two collision
pairs sharing a particle.  Active contacts are also non-grazing: a zero
normal relative velocity would make equation (1.2) leave both velocities
unchanged, so the outgoing right limit and the prescribed left continuity
would make the velocity continuous, contradicting the collision predicate.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Filter
open scoped InnerProductSpace NNReal

noncomputable section

/-- Along an original hard-sphere trajectory with no simultaneous
collisions, the active contacts at every time form a matching. -/
theorem OriginalHardSphereTrajectory.activeContactsFormMatching
    {d N : ℕ} {ε : ℝ} {z₀ : Boltzmann.Configuration d N}
    {γ : RawTrajectory d N} (hγ : OriginalHardSphereTrajectory ε z₀ γ)
    (hε : 0 < ε) (hNoSimultaneous : NoSimultaneousCollisions ε γ)
    (t : ℝ≥0) : ActiveContactsFormMatching ε (γ t) := by
  intro i j k hij hik
  obtain ⟨ω, hcollision⟩ :=
    (hγ.exists_originalCollisionAtPair_iff_dist_eq hε).2 hij
  obtain ⟨ω', hcollision'⟩ :=
    (hγ.exists_originalCollisionAtPair_iff_dist_eq hε).2 hik
  rcases hNoSimultaneous hcollision hcollision' with hsame | hswap
  · exact hsame.2
  · exact False.elim (hij.1 hswap.2.symm)

/-- The outgoing right limit of the first velocity at an original collision
is the first velocity prescribed by equation (1.2). -/
theorem OriginalCollisionAtPair.hasOutgoingVelocity_first
    {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N} {t : ℝ≥0}
    {i j : Fin N} {ω : Boltzmann.Velocity d}
    (h : OriginalCollisionAtPair ε γ t i j ω) :
    HasOutgoingVelocityAt γ i t
      (postVelocity (Boltzmann.velocity (γ t i))
        (Boltzmann.velocity (γ t j)) ω) := by
  have hproject :=
    (continuous_snd.comp continuous_fst).continuousAt.tendsto.comp h.outgoing
  unfold HasOutgoingVelocityAt trajectoryVelocity
  simpa [Boltzmann.velocity, Function.comp_def, phaseCollisionMap,
    postVelocity] using hproject

/-- A zero collision coefficient would make the first velocity continuous,
contradicting the velocity discontinuity required by a Definition 1.1
collision.  Hence every realized collision coefficient is nonzero. -/
theorem OriginalHardSphereTrajectory.collisionCoefficient_ne_zero
    {d N : ℕ} {ε : ℝ} {z₀ : Boltzmann.Configuration d N}
    {γ : RawTrajectory d N} (hγ : OriginalHardSphereTrajectory ε z₀ γ)
    {t : ℝ≥0} {i j : Fin N} {ω : Boltzmann.Velocity d}
    (hcollision : OriginalCollisionAtPair ε γ t i j ω) :
    collisionCoefficient (Boltzmann.velocity (γ t i))
      (Boltzmann.velocity (γ t j)) ω ≠ 0 := by
  intro hzero
  have hright : ContinuousWithinAt (trajectoryVelocity γ i) (Set.Ioi t) t := by
    have hout := hcollision.hasOutgoingVelocity_first
    change Tendsto (trajectoryVelocity γ i) (nhdsWithin t (Set.Ioi t))
      (nhds (trajectoryVelocity γ i t))
    simpa [HasOutgoingVelocityAt, postVelocity, hzero, trajectoryVelocity]
      using hout
  have hcontinuous : VelocityContinuousAt γ i t := by
    exact continuousAt_iff_continuous_left_right.2
      ⟨hγ.velocityLeftContinuous i t,
        continuousWithinAt_Ioi_iff_Ici.1 hright⟩
  exact hcollision.firstDiscontinuous hcontinuous

/-- Every active contact along a Definition 1.1 trajectory has nonzero
normal relative velocity. -/
theorem OriginalHardSphereTrajectory.hasNoGrazingContact
    {d N : ℕ} {ε : ℝ} {z₀ : Boltzmann.Configuration d N}
    {γ : RawTrajectory d N} (hγ : OriginalHardSphereTrajectory ε z₀ γ)
    (hε : 0 < ε) (t : ℝ≥0) : HasNoGrazingContact ε (γ t) := by
  intro i j hactive hzero
  obtain ⟨ω, hcollision⟩ :=
    (hγ.exists_originalCollisionAtPair_iff_dist_eq hε).2 hactive
  have hcoefficient := hγ.collisionCoefficient_ne_zero hcollision
  exact hcoefficient
    ((contactNormalVelocityScalar_eq_zero_iff_collisionCoefficient_eq_zero
      hε (γ t) i j ω hcollision.contact).1 hzero)

/-- Proposition 1.2's no-simultaneity conclusion keeps every state of the
original trajectory in Alexander's ordinary collision locus. -/
theorem OriginalHardSphereTrajectory.alexanderOrdinaryCollisionState
    {d N : ℕ} {ε : ℝ} {z₀ : Boltzmann.Configuration d N}
    {γ : RawTrajectory d N} (hγ : OriginalHardSphereTrajectory ε z₀ γ)
    (hε : 0 < ε) (hNoSimultaneous : NoSimultaneousCollisions ε γ)
    (t : ℝ≥0) : AlexanderOrdinaryCollisionState ε (γ t) := by
  exact alexanderOrdinaryCollisionState_iff.2
    ⟨hγ.activeContactsFormMatching hε hNoSimultaneous t,
      hγ.hasNoGrazingContact hε t⟩

/-- The canonical lift of an original trajectory to Alexander's ordinary
non-overlap carrier.  No exceptional-state removal is hidden in this map: its
two subtype proofs are exactly non-overlap from Definition 1.1 and the
ordinary-locus theorem above. -/
def OriginalHardSphereTrajectory.alexanderOrdinaryConfigurationAt
    {d N : ℕ} {ε : ℝ} {z₀ : Boltzmann.Configuration d N}
    {γ : RawTrajectory d N} (hγ : OriginalHardSphereTrajectory ε z₀ γ)
    (hε : 0 < ε) (hNoSimultaneous : NoSimultaneousCollisions ε γ)
    (t : ℝ≥0) : AlexanderOrdinaryConfiguration d N ε :=
  ⟨⟨γ t, hγ.remainsNonoverlapping t⟩,
    hγ.alexanderOrdinaryCollisionState hε hNoSimultaneous t⟩

@[simp]
theorem OriginalHardSphereTrajectory.coe_alexanderOrdinaryConfigurationAt
    {d N : ℕ} {ε : ℝ} {z₀ : Boltzmann.Configuration d N}
    {γ : RawTrajectory d N} (hγ : OriginalHardSphereTrajectory ε z₀ γ)
    (hε : 0 < ε) (hNoSimultaneous : NoSimultaneousCollisions ε γ)
    (t : ℝ≥0) :
    (((hγ.alexanderOrdinaryConfigurationAt hε hNoSimultaneous t).1 :
      NonoverlapConfiguration d N ε) : Boltzmann.Configuration d N) = γ t :=
  rfl

/-- The set-level original trajectory after projecting the ordinary
representative to Alexander's collision-glued quotient.  Smoothness and
continuity require the later quotient-atlas construction and are not asserted
by this definition. -/
def OriginalHardSphereTrajectory.alexanderCollisionQuotientTrajectory
    {d N : ℕ} {ε : ℝ} {z₀ : Boltzmann.Configuration d N}
    {γ : RawTrajectory d N} (hγ : OriginalHardSphereTrajectory ε z₀ γ)
    (hε : 0 < ε) (hNoSimultaneous : NoSimultaneousCollisions ε γ) :
    ℝ≥0 → AlexanderCollisionQuotient d N ε hε :=
  fun t => alexanderCollisionQuotientMk hε
    (hγ.alexanderOrdinaryConfigurationAt hε hNoSimultaneous t)

/-- Every representative selected by an original-flow certificate stays in
Alexander's ordinary locus for all nonnegative times. -/
theorem OriginalHardSphereFlowCertificate.trajectory_alexanderOrdinaryCollisionState
    {d N : ℕ} {ε B : ℝ} (h : OriginalHardSphereFlowCertificate d N ε B)
    (z₀ : OriginalRegularConfiguration d N ε h.exceptional) (t : ℝ≥0) :
    AlexanderOrdinaryCollisionState ε (h.trajectory z₀ t) := by
  exact (h.trajectory_is_original z₀).alexanderOrdinaryCollisionState
    h.diameter_positive (h.noSimultaneousCollisions z₀) t

/-- Every initial state in the literal regular domain of a flow certificate
already lies in Alexander's ordinary locus.  This is the time-zero case of
the trajectory theorem, not an additional exceptional-set assumption. -/
theorem OriginalHardSphereFlowCertificate.regularConfiguration_ordinary
    {d N : ℕ} {ε B : ℝ} (h : OriginalHardSphereFlowCertificate d N ε B)
    (z₀ : OriginalRegularConfiguration d N ε h.exceptional) :
    AlexanderOrdinaryCollisionState ε
      (z₀ : Boltzmann.Configuration d N) := by
  have hordinary := h.trajectory_alexanderOrdinaryCollisionState z₀ 0
  rw [h.trajectory_zero z₀] at hordinary
  exact hordinary

/-- Canonical inclusion of the flow certificate's regular domain into
Alexander's ordinary non-overlap carrier. -/
def OriginalHardSphereFlowCertificate.toAlexanderOrdinaryConfiguration
    {d N : ℕ} {ε B : ℝ} (h : OriginalHardSphereFlowCertificate d N ε B)
    (z₀ : OriginalRegularConfiguration d N ε h.exceptional) :
    AlexanderOrdinaryConfiguration d N ε :=
  ⟨⟨z₀, z₀.property.1⟩, h.regularConfiguration_ordinary z₀⟩

@[simp]
theorem OriginalHardSphereFlowCertificate.coe_toAlexanderOrdinaryConfiguration
    {d N : ℕ} {ε B : ℝ} (h : OriginalHardSphereFlowCertificate d N ε B)
    (z₀ : OriginalRegularConfiguration d N ε h.exceptional) :
    (((h.toAlexanderOrdinaryConfiguration z₀).1 :
      NonoverlapConfiguration d N ε) : Boltzmann.Configuration d N) = z₀ :=
  rfl

end

end Boltzmann.HardSphere
