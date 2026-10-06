module

public import Boltzmann.HardSphere.OriginalFlow
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Genuine real-time original hard-sphere trajectories

This module uses an actual phase path on the real time axis, for finitely
many labeled equal-mass, equal-diameter spheres in Euclidean space.
Incoming values, left-continuous velocities, actual right limits, the
geometric contact trigger, nonoverlap and the pointwise free-flight equation
are stated on that real path. Restricting to a translated nonnegative-time
suffix is proved to satisfy the existing original trajectory laws, even
when its new zero is a collision. No suffix certificate, local-finiteness,
collision-count bound, or synthetic clock is an input.

This is a trajectory restriction bridge, not an all-real-time existence,
measurable-flow, or full external-theorem closure claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open scoped NNReal Topology

/-- The actual ordered binary collision law on a real-time phase path.
The value at the contact time is incoming; the reflected phase pair is
its genuine strict-right limit. -/
structure RealTimeOriginalCollisionAtPair {d N : ℕ} (ε : ℝ)
    (Γ : ℝ → Boltzmann.Configuration d N) (t : ℝ) (i j : Fin N)
    (ω : Boltzmann.Velocity d) : Prop where
  distinct : i ≠ j
  contact : ContactAtNormal ε (Γ t i).1 (Γ t j).1 ω
  firstDiscontinuous : ¬ ContinuousAt (fun s => (Γ s i).2) t
  secondDiscontinuous : ¬ ContinuousAt (fun s => (Γ s j).2) t
  outgoing : Tendsto (fun s => (Γ s i, Γ s j)) (𝓝[>] t)
    (𝓝 (phaseCollisionMap (Γ t i) (Γ t j) ω))

/-- An actual real-time collision involving the displayed first particle. -/
def RealTimeOriginalParticleCollisionAt {d N : ℕ} (ε : ℝ)
    (Γ : ℝ → Boltzmann.Configuration d N) (i : Fin N) (t : ℝ) : Prop :=
  ∃ (j : Fin N) (ω : Boltzmann.Velocity d),
    RealTimeOriginalCollisionAtPair ε Γ t i j ω

/-- Literal original hard-sphere laws on an actual all-real-time path.
There is no distinguished initial time and no count or local-finiteness
field. Pair uniqueness is retained separately when a counting theorem
requires exclusion of simultaneous collisions. -/
structure RealTimeOriginalHardSphereTrajectory {d N : ℕ} (ε : ℝ)
    (Γ : ℝ → Boltzmann.Configuration d N) : Prop where
  remainsNonoverlapping : ∀ t, Boltzmann.Nonoverlap ε (Γ t)
  positionContinuous : ∀ i, Continuous (fun t => (Γ t i).1)
  velocityLeftContinuous : ∀ i t,
    ContinuousWithinAt (fun s => (Γ s i).2) (Iic t) t
  contact_is_collision : ∀ ⦃t : ℝ⦄ ⦃i j : Fin N⦄
      ⦃ω : Boltzmann.Velocity d⦄,
    i ≠ j → ContactAtNormal ε (Γ t i).1 (Γ t j).1 ω →
      RealTimeOriginalCollisionAtPair ε Γ t i j ω
  particleCollision_iff_velocityDiscontinuous : ∀ i t,
    RealTimeOriginalParticleCollisionAt ε Γ i t ↔
      ¬ ContinuousAt (fun s => (Γ s i).2) t
  freeFlight : ∀ i t, ¬ RealTimeOriginalParticleCollisionAt ε Γ i t →
    HasDerivAt (fun s => Γ s i) ((Γ t i).2, 0) t

/-- Actual time translation followed by restriction to a suffix. -/
def realTimeTrajectoryRestrictFrom {d N : ℕ}
    (Γ : ℝ → Boltzmann.Configuration d N) (a : ℝ) : RawTrajectory d N :=
  fun t => Γ (a + (t : ℝ))

/-- Left continuity makes velocity discontinuities survive restriction,
including at the new zero endpoint. -/
theorem continuousAt_realTimeRestrictFrom_iff
    {Y : Type*} [TopologicalSpace Y] {f : ℝ → Y} (a : ℝ) (t : ℝ≥0)
    (left : ContinuousWithinAt f (Iic (a + (t : ℝ))) (a + (t : ℝ))) :
    ContinuousAt (fun u : ℝ≥0 => f (a + (u : ℝ))) t ↔
      ContinuousAt f (a + (t : ℝ)) := by
  constructor
  · intro restricted
    have inverse : ContinuousAt (fun x : ℝ => (x - a).toNNReal) (a + (t : ℝ)) := by
      fun_prop
    have he : (a + (t : ℝ) - a).toNNReal = t := by simp
    have restricted' : ContinuousAt (fun u : ℝ≥0 => f (a + (u : ℝ)))
        (a + (t : ℝ) - a).toNNReal := by
      simpa only [he] using restricted
    have composed : ContinuousWithinAt
        (fun x : ℝ => f (a + ((x - a).toNNReal : ℝ)))
        (Ici (a + (t : ℝ))) (a + (t : ℝ)) :=
      (restricted'.comp (f := fun x : ℝ => (x - a).toNNReal) inverse).continuousWithinAt
    have right : ContinuousWithinAt f (Ici (a + (t : ℝ)))
        (a + (t : ℝ)) := by
      apply composed.congr_of_mem _ (mem_Ici.mpr le_rfl)
      intro x hx
      have hxt : a + (t : ℝ) ≤ x := hx
      have hxa : 0 ≤ x - a := by linarith only [hxt, t.property]
      rw [Real.coe_toNNReal _ hxa]
      congr 1
      ring
    exact continuousAt_iff_continuous_left_right.mpr ⟨left, right⟩
  · intro continuous
    exact continuous.comp (f := fun u : ℝ≥0 => a + (u : ℝ)) (by fun_prop)

private theorem real_add_coe_tendsto_right (a : ℝ) (t : ℝ≥0) :
    Tendsto (fun u : ℝ≥0 => a + (u : ℝ)) (𝓝[>] t) (𝓝[>] (a + (t : ℝ))) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · exact (show ContinuousAt (fun u : ℝ≥0 => a + (u : ℝ)) t by fun_prop).tendsto.mono_left
      nhdsWithin_le_nhds
  · apply Filter.eventually_of_mem self_mem_nhdsWithin
    intro u hu
    have hut : (t : ℝ) < u := hu
    change a + (t : ℝ) < a + (u : ℝ)
    linarith only [hut]

/-- Restriction preserves the actual labels, oriented normal, incoming
values, discontinuities and outgoing right limit of a collision. -/
theorem RealTimeOriginalCollisionAtPair.restrictFrom
    {d N : ℕ} {ε : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (a : ℝ) (t : ℝ≥0) {i j : Fin N} {ω : Boltzmann.Velocity d}
    (left : ∀ k, ContinuousWithinAt (fun s => (Γ s k).2)
      (Iic (a + (t : ℝ))) (a + (t : ℝ)))
    (collision : RealTimeOriginalCollisionAtPair ε Γ (a + (t : ℝ)) i j ω) :
    OriginalCollisionAtPair ε (realTimeTrajectoryRestrictFrom Γ a) t i j ω where
  distinct := collision.distinct
  contact := collision.contact
  firstDiscontinuous := fun continuous => collision.firstDiscontinuous
    ((continuousAt_realTimeRestrictFrom_iff a t (left i)).mp continuous)
  secondDiscontinuous := fun continuous => collision.secondDiscontinuous
    ((continuousAt_realTimeRestrictFrom_iff a t (left j)).mp continuous)
  outgoing := collision.outgoing.comp (real_add_coe_tendsto_right a t)

/-- Every actual real-time original trajectory restricts to a genuine
existing original certificate at every real starting time, without
discarding a possible collision at that starting time. -/
theorem RealTimeOriginalHardSphereTrajectory.restrictFrom
    {d N : ℕ} {ε : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : RealTimeOriginalHardSphereTrajectory ε Γ) (a : ℝ) :
    OriginalHardSphereTrajectory ε (Γ a) (realTimeTrajectoryRestrictFrom Γ a) where
  initial := by simp [realTimeTrajectoryRestrictFrom]
  remainsNonoverlapping t := original.remainsNonoverlapping (a + (t : ℝ))
  positionContinuous i := (original.positionContinuous i).comp (by fun_prop)
  velocityLeftContinuous i t :=
    (original.velocityLeftContinuous i (a + (t : ℝ))).comp
      (f := fun u : ℝ≥0 => a + (u : ℝ))
      (show ContinuousWithinAt (fun u : ℝ≥0 => a + (u : ℝ)) (Iic t) t by fun_prop)
      (by
        intro u hu
        have hut : (u : ℝ) ≤ t := hu
        change a + (u : ℝ) ≤ a + (t : ℝ)
        linarith only [hut])
  contact_is_collision := by
    intro t i j ω distinct contact
    exact (original.contact_is_collision distinct contact).restrictFrom a t
      (fun k => original.velocityLeftContinuous k (a + (t : ℝ)))
  particleCollision_iff_velocityDiscontinuous := by
    intro i t
    constructor
    · rintro ⟨j, ω, collision⟩
      exact collision.firstDiscontinuous
    · intro discontinuous
      have sourceDiscontinuous : ¬ ContinuousAt (fun s => (Γ s i).2) (a + (t : ℝ)) := by
        intro continuous
        exact discontinuous ((continuousAt_realTimeRestrictFrom_iff a t
          (original.velocityLeftContinuous i (a + (t : ℝ)))).mpr continuous)
      obtain ⟨j, ω, collision⟩ :=
        (original.particleCollision_iff_velocityDiscontinuous i (a + (t : ℝ))).mpr
          sourceDiscontinuous
      exact ⟨j, ω, collision.restrictFrom a t
        (fun k => original.velocityLeftContinuous k (a + (t : ℝ)))⟩
  freeFlight := by
    intro i t noCollision
    have sourceNoCollision : ¬ RealTimeOriginalParticleCollisionAt ε Γ i (a + (t : ℝ)) := by
      rintro ⟨j, ω, collision⟩
      exact noCollision ⟨j, ω, collision.restrictFrom a t
        (fun k => original.velocityLeftContinuous k (a + (t : ℝ)))⟩
    have flight := original.freeFlight i (a + (t : ℝ)) sourceNoCollision
    have derivative : HasDerivAt (fun u : ℝ => a + u) 1 (t : ℝ) := by
      simpa using (hasDerivAt_id (t : ℝ)).const_add a
    have composed := (flight.scomp (t : ℝ) derivative).hasDerivWithinAt (s := Ici 0)
    simp only [one_smul] at composed
    apply composed.congr_of_mem _ t.property
    intro u hu
    change Γ (a + (u.toNNReal : ℝ)) i = Γ (a + u) i
    rw [Real.coe_toNNReal u hu]

end Boltzmann.HardSphere
