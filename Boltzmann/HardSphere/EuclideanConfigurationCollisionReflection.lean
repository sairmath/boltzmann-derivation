module

public import Boltzmann.HardSphere.ActualCollisionFullOutgoingState
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The actual full configuration collision in Euclidean coordinates

Locked source: arXiv:2408.07818v3, equations (1.2), (1.14), and the
COMPLETE Appendix A proof of Proposition 4.5(6), printed pages 187--188.
The kinetic metric is the sum of the squared particle velocity norms.
The original function space has its ordinary product topology and sup
norm; its explicit coordinate equivalence with `PiLp 2` is NOT asserted
to be an isometry. Position and velocity readers retain every particle.

The original configuration collision update becomes the Euclidean
specular reflection with unnormalized pair normal having blocks
`normal`, `-normal`, and zero on all other particles. For distinct
labels and a unit physical normal its squared norm is exactly two.
The formula uses the ORIGINAL configuration update, including unchanged
positions and all spectator velocities. Distinctness is explicit; no
nonempty particle carrier is added to the statements.
For an actual admissible collision, the same reflected full Euclidean
velocity is the genuine outgoing right limit, by the existing complete
configuration right-limit theorem and continuity of the coordinate chart.

This is a deterministic algebraic bridge. No billiard trajectory record,
selected-constraint collision bound, BFK input, profile bound or G0
conclusion is assumed or constructed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Filter Set
open scoped InnerProductSpace NNReal Topology

noncomputable section

/-- The actual coordinate equivalence from a labeled particle-vector
family to the Euclidean kinetic metric, not a sup-norm isometry. -/
def particleVectorL2Equiv (d N : ℕ) :
    (Fin N → Velocity d) ≃L[ℝ] PiLp 2 (fun _ : Fin N => Velocity d) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N => Velocity d)).symm

@[simp]
theorem particleVectorL2Equiv_apply (d N : ℕ)
    (vectors : Fin N → Velocity d) (particle : Fin N) :
    particleVectorL2Equiv d N vectors particle = vectors particle := rfl

@[simp]
theorem particleVectorL2Equiv_symm_apply (d N : ℕ)
    (vectors : PiLp 2 (fun _ : Fin N => Velocity d)) (particle : Fin N) :
    (particleVectorL2Equiv d N).symm vectors particle = vectors particle := rfl

/-- Every original particle velocity, with the Euclidean kinetic metric. -/
def configurationEuclideanVelocity {d N : ℕ} (state : Configuration d N) :
    PiLp 2 (fun _ : Fin N => Velocity d) :=
  particleVectorL2Equiv d N (fun particle => velocity (state particle))

/-- Every original particle position in the corresponding configuration
space. Positions and velocities use the same literal Euclidean blocks. -/
def configurationEuclideanPosition {d N : ℕ} (state : Configuration d N) :
    PiLp 2 (fun _ : Fin N => Position d) :=
  particleVectorL2Equiv d N (fun particle => position (state particle))

@[simp]
theorem configurationEuclideanVelocity_apply {d N : ℕ}
    (state : Configuration d N) (particle : Fin N) :
    configurationEuclideanVelocity state particle = velocity (state particle) := rfl

@[simp]
theorem configurationEuclideanPosition_apply {d N : ℕ}
    (state : Configuration d N) (particle : Fin N) :
    configurationEuclideanPosition state particle = position (state particle) := rfl

/-- The unnormalized full Euclidean pair normal. Its two entries are
opposite, and every spectator coordinate is zero. -/
def configurationPairNormal {d N : ℕ}
    (first second : Fin N) (normal : Velocity d) :
    PiLp 2 (fun _ : Fin N => Velocity d) :=
  PiLp.single 2 first normal - PiLp.single 2 second normal

/-- A literal coordinate reader, including all spectator particles. -/
theorem configurationPairNormal_apply {d N : ℕ}
    (first second particle : Fin N) (normal : Velocity d) :
    configurationPairNormal first second normal particle =
      (if particle = first then normal else 0) -
        (if particle = second then normal else 0) := by
  simp only [configurationPairNormal, PiLp.sub_apply, PiLp.single_apply]

/-- The full Euclidean inner product is exactly the original relative
normal velocity coefficient. This identity needs no unit-normal premise. -/
theorem inner_configurationPairNormal {d N : ℕ}
    (vectors : PiLp 2 (fun _ : Fin N => Velocity d))
    (first second : Fin N) (normal : Velocity d) :
    ⟪vectors, configurationPairNormal first second normal⟫_ℝ =
      collisionCoefficient (vectors first) (vectors second) normal := by
  have singleInner (particle : Fin N) :
      ⟪vectors, PiLp.single 2 particle normal⟫_ℝ =
        ⟪vectors particle, normal⟫_ℝ := by
    simp [PiLp.inner_apply, PiLp.single_apply, apply_ite]
  rw [configurationPairNormal, inner_sub_right, singleInner, singleInner]
  exact (inner_sub_left (vectors first) (vectors second) normal).symm

/-- For the ORIGINAL unit physical normal, the two nonzero blocks
give squared norm two rather than one. -/
theorem norm_sq_configurationPairNormal {d N : ℕ}
    (first second : Fin N) (normal : Velocity d)
    (distinct : first ≠ second) (unit : ‖normal‖ = 1) :
    ‖configurationPairNormal first second normal‖ ^ 2 = 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_configurationPairNormal]
  norm_num [configurationPairNormal, distinct, distinct.symm, collisionCoefficient,
    inner_add_left, unit]

/-- The full existing update is subtraction of the relative normal
coefficient times the full pair normal, with every spectator retained. -/
theorem configurationEuclideanVelocity_collisionUpdate_sub {d N : ℕ}
    (state : Configuration d N) (first second : Fin N) (normal : Velocity d)
    (distinct : first ≠ second) :
    configurationEuclideanVelocity (configurationCollisionUpdate state first second normal) =
      configurationEuclideanVelocity state -
        collisionCoefficient (velocity (state first)) (velocity (state second)) normal •
          configurationPairNormal first second normal := by
  apply PiLp.ext
  intro particle
  simp only [PiLp.sub_apply, PiLp.smul_apply, configurationEuclideanVelocity_apply]
  by_cases isFirst : particle = first
  · subst particle
    rw [configurationCollisionUpdate_apply_first _ _ _ _ distinct,
      phaseCollisionMap_first_velocity]
    simp [postVelocity, configurationPairNormal, distinct]
  · by_cases isSecond : particle = second
    · subst particle
      rw [configurationCollisionUpdate_apply_second, phaseCollisionMap_second_velocity]
      simp [postPartnerVelocity, configurationPairNormal, distinct.symm]
    · rw [configurationCollisionUpdate_apply_other _ _ _ _ _ isFirst isSecond]
      simp [configurationPairNormal, isFirst, isSecond]

/-- The ORIGINAL configuration collision is precisely unnormalized
Euclidean specular reflection: `V - (2 * inner V n / norm n ^ 2) • n`.
Only the true off-diagonal pair and physical unit normal are required. -/
theorem configurationEuclideanVelocity_collisionUpdate_specular {d N : ℕ}
    (state : Configuration d N) (first second : Fin N) (normal : Velocity d)
    (distinct : first ≠ second) (unit : ‖normal‖ = 1) :
    configurationEuclideanVelocity (configurationCollisionUpdate state first second normal) =
      configurationEuclideanVelocity state -
        (2 * ⟪configurationEuclideanVelocity state,
          configurationPairNormal first second normal⟫_ℝ /
            ‖configurationPairNormal first second normal‖ ^ 2) •
          configurationPairNormal first second normal := by
  rw [norm_sq_configurationPairNormal first second normal distinct unit,
    inner_configurationPairNormal]
  simp only [configurationEuclideanVelocity_apply]
  have factor : 2 * collisionCoefficient (velocity (state first))
      (velocity (state second)) normal / 2 =
      collisionCoefficient (velocity (state first)) (velocity (state second)) normal := by ring
  rw [factor]
  exact configurationEuclideanVelocity_collisionUpdate_sub state first second normal distinct

/-- The same genuine collision leaves the ENTIRE Euclidean position
chart unchanged, not just the two contacting positions. -/
theorem configurationEuclideanPosition_collisionUpdate {d N : ℕ}
    (state : Configuration d N) (first second : Fin N) (normal : Velocity d)
    (distinct : first ≠ second) :
    configurationEuclideanPosition (configurationCollisionUpdate state first second normal) =
      configurationEuclideanPosition state := by
  apply PiLp.ext
  intro particle
  exact position_configurationCollisionUpdate state first second particle normal distinct

/-- The Euclidean velocity coordinate map is continuous for the original
configuration topology. No assertion about its source sup norm is needed. -/
theorem continuous_configurationEuclideanVelocity {d N : ℕ} :
    Continuous (configurationEuclideanVelocity (d := d) (N := N)) := by
  unfold configurationEuclideanVelocity
  exact (particleVectorL2Equiv d N).continuous.comp
    (continuous_pi fun particle => (continuous_apply particle).snd)

/-- At an ACTUAL collision, the full Euclidean specular reflection of the
incoming velocity is the genuine outgoing right limit. Every spectator
comes from the existing full configuration theorem, not a two-line proxy.
The original incoming path value, including at time zero, is unchanged. -/
theorem AdmissibleTrajectory.tendsto_configurationEuclideanVelocity_specular_of_collisionAtPair
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (admissible : AdmissibleTrajectory epsilon gamma)
    {time : ℝ≥0} {first second : Fin N} {normal : Velocity d}
    (collision : CollisionAtPair epsilon gamma time first second normal) :
    Tendsto (fun query => configurationEuclideanVelocity (gamma query))
      (𝓝[Ioi time] time)
      (𝓝 (configurationEuclideanVelocity (gamma time) -
        (2 * ⟪configurationEuclideanVelocity (gamma time),
          configurationPairNormal first second normal⟫_ℝ /
            ‖configurationPairNormal first second normal‖ ^ 2) •
          configurationPairNormal first second normal)) := by
  have outgoing := continuous_configurationEuclideanVelocity.continuousAt.tendsto.comp
    (admissible.tendsto_configurationCollisionUpdate_of_collisionAtPair collision)
  rw [configurationEuclideanVelocity_collisionUpdate_specular (gamma time)
    first second normal collision.discontinuities.distinct collision.precollisional.2.1.2]
    at outgoing
  exact outgoing

end

end Boltzmann.HardSphere
