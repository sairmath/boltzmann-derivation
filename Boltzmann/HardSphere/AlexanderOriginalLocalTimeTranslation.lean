module

public import Boltzmann.HardSphere.AlexanderOriginalLocalInterval

/-!
# Exact real-time translation of the local original laws

Translation preserves both actual velocity discontinuities and the strict
right collision limit. It neither reverses time nor changes an incoming
contact value. Local source intervals translate with the physical clock;
no global extension or trajectory-realization premise is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open scoped Topology

private theorem continuousAt_add_time_iff
    {Y : Type*} [TopologicalSpace Y] {f : ℝ → Y} (c t : ℝ) :
    ContinuousAt (fun s => f (c + s)) t ↔ ContinuousAt f (c + t) := by
  constructor
  · intro continuous
    have inverse : ContinuousAt (fun s : ℝ => s - c) (c + t) := by fun_prop
    have continuous' : ContinuousAt (fun s => f (c + s)) (c + t - c) := by
      simpa only [add_sub_cancel_left] using continuous
    have composed := continuous'.comp (f := fun s : ℝ => s - c) inverse
    have identity : (fun s : ℝ => f (c + (s - c))) = f := by
      funext s
      congr 1
      ring
    change ContinuousAt (fun s : ℝ => f (c + (s - c))) (c + t) at composed
    rw [identity] at composed
    exact composed
  · intro continuous
    exact continuous.comp (f := fun s : ℝ => c + s) (by fun_prop)

private theorem tendsto_add_time_right (c t : ℝ) :
    Tendsto (fun s : ℝ => c + s) (𝓝[>] t) (𝓝[>] (c + t)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · exact (show ContinuousAt (fun s : ℝ => c + s) t by fun_prop).tendsto.mono_left
      nhdsWithin_le_nhds
  · apply Filter.eventually_of_mem self_mem_nhdsWithin
    intro s hs
    have ordered : t < s := hs
    change c + t < c + s
    linarith only [ordered]

/-- Actual ordered collisions translate with their physical time, labels,
oriented normal, incoming value and reflected strict-right limit intact. -/
theorem RealTimeOriginalCollisionAtPair.translateTime
    {d N : ℕ} {ε : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (c t : ℝ) {i j : Fin N} {ω : Boltzmann.Velocity d}
    (collision : RealTimeOriginalCollisionAtPair ε Γ (c + t) i j ω) :
    RealTimeOriginalCollisionAtPair ε (fun s => Γ (c + s)) t i j ω where
  distinct := collision.distinct
  contact := collision.contact
  firstDiscontinuous := fun continuous => collision.firstDiscontinuous
    ((continuousAt_add_time_iff c t).mp continuous)
  secondDiscontinuous := fun continuous => collision.secondDiscontinuous
    ((continuousAt_add_time_iff c t).mp continuous)
  outgoing := collision.outgoing.comp (tendsto_add_time_right c t)

/-- Time translation identifies the actual ordered collision predicates,
not merely their event counts or an abstract collision certificate. -/
theorem realTimeOriginalCollisionAtPair_translateTime_iff
    {d N : ℕ} {ε : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (c t : ℝ) {i j : Fin N} {ω : Boltzmann.Velocity d} :
    RealTimeOriginalCollisionAtPair ε (fun s => Γ (c + s)) t i j ω ↔
      RealTimeOriginalCollisionAtPair ε Γ (c + t) i j ω := by
  constructor
  · intro collision
    have collision' : RealTimeOriginalCollisionAtPair ε
        (fun s => Γ (c + s)) (-c + (c + t)) i j ω := by
      simpa only [neg_add_cancel_left] using collision
    simpa only [add_neg_cancel_left] using collision'.translateTime (-c) (c + t)
  · exact fun collision => collision.translateTime c t

/-- The actual particle-event predicate is invariant under physical real
time translation, retaining its existential ordered pair and normal. -/
theorem realTimeOriginalParticleCollisionAt_translateTime_iff
    {d N : ℕ} {ε : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (c t : ℝ) (i : Fin N) :
    RealTimeOriginalParticleCollisionAt ε (fun s => Γ (c + s)) i t ↔
      RealTimeOriginalParticleCollisionAt ε Γ i (c + t) := by
  simp only [RealTimeOriginalParticleCollisionAt,
    realTimeOriginalCollisionAtPair_translateTime_iff]

/-- Literal local original trajectories translate to the exact translated
open interval. All primitive laws are transported through the actual
orientation-preserving real clock; no global existence is required. -/
theorem OriginalHardSphereTrajectoryOnOpenInterval.translateTime
    {d N : ℕ} {ε a b : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b) (c : ℝ) :
    OriginalHardSphereTrajectoryOnOpenInterval ε
      (fun t => Γ (c + t)) (a - c) (b - c) where
  intervalNonempty := sub_lt_sub_right original.intervalNonempty c
  remainsNonoverlapping := by
    intro t ht
    apply original.remainsNonoverlapping
    constructor <;> linarith only [ht.1, ht.2]
  positionContinuous := by
    intro i t ht
    apply (continuousAt_add_time_iff (f := fun s : ℝ => (Γ s i).1) c t).mpr
    apply original.positionContinuous
    constructor <;> linarith only [ht.1, ht.2]
  velocityLeftContinuous := by
    intro i t ht
    have member : c + t ∈ Ioo a b := by constructor <;> linarith only [ht.1, ht.2]
    exact (original.velocityLeftContinuous i (c + t) member).comp
      (f := fun s : ℝ => c + s)
      (show ContinuousWithinAt (fun s : ℝ => c + s) (Iic t) t by fun_prop)
      (by
        intro s hs
        have ordered : s ≤ t := hs
        change c + s ≤ c + t
        linarith only [ordered])
  contact_is_collision := by
    intro t ht i j ω distinct contact
    have member : c + t ∈ Ioo a b := by constructor <;> linarith only [ht.1, ht.2]
    exact (original.contact_is_collision member distinct contact).translateTime c t
  particleCollision_iff_velocityDiscontinuous := by
    intro i t ht
    have member : c + t ∈ Ioo a b := by constructor <;> linarith only [ht.1, ht.2]
    rw [realTimeOriginalParticleCollisionAt_translateTime_iff,
      original.particleCollision_iff_velocityDiscontinuous i (c + t) member,
      continuousAt_add_time_iff (f := fun s : ℝ => (Γ s i).2) c t]
  freeFlight := by
    intro i t ht noCollision
    have member : c + t ∈ Ioo a b := by constructor <;> linarith only [ht.1, ht.2]
    have sourceNoCollision : ¬ RealTimeOriginalParticleCollisionAt ε Γ i (c + t) := by
      exact fun collision => noCollision
        ((realTimeOriginalParticleCollisionAt_translateTime_iff c t i).mpr collision)
    have derivative : HasDerivAt (fun s : ℝ => c + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add c
    simpa only [one_smul, Function.comp_def] using
      (original.freeFlight i (c + t) member sourceNoCollision).scomp t derivative

end Boltzmann.HardSphere
