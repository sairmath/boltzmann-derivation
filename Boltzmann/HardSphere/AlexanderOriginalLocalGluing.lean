module

public import Boltzmann.HardSphere.AlexanderOriginalLocalInterval

/-!
# Germ transport and actual local original-law gluing

The real-time collision predicate is transported only through genuine
neighborhood equality, including equality at the observation time. Thus
the incoming value, both discontinuities, the oriented contact normal and
the reflected strict-right limit all remain literal source assertions.

Primitive laws are local: real paths that are locally equal to actual
interval solutions satisfy the laws on the target interval. This proves
the laws of the displayed candidate, not a regularity field supplied for
that candidate. Overlap gluing uses literal equality throughout the open
overlap, so even an incoming collision at the chosen join time is retained.
There is no no-simultaneity, collision-count or positivity premise in this
pure transport plumbing. Physical existence and chronology are separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open scoped Topology

/-- Transport a genuine real-time collision through actual neighborhood
equality. The same labels, normal and observation time are retained. -/
theorem RealTimeOriginalCollisionAtPair.congr_of_eventuallyEq
    {d N : ℕ} {ε t : ℝ} {Γ Δ : ℝ → Boltzmann.Configuration d N}
    {i j : Fin N} {ω : Boltzmann.Velocity d}
    (collision : RealTimeOriginalCollisionAtPair ε Γ t i j ω)
    (same : Δ =ᶠ[𝓝 t] Γ) : RealTimeOriginalCollisionAtPair ε Δ t i j ω := by
  have value : Δ t = Γ t := same.eq_of_nhds
  have sameVelocity (k : Fin N) :
      (fun s => (Δ s k).2) =ᶠ[𝓝 t] (fun s => (Γ s k).2) := by
    filter_upwards [same] with s hs
    exact congrArg (fun W => (W k).2) hs
  refine
    { distinct := collision.distinct
      contact := ?_
      firstDiscontinuous := ?_
      secondDiscontinuous := ?_
      outgoing := ?_ }
  · simpa only [value] using collision.contact
  · intro continuous
    exact collision.firstDiscontinuous
      (continuous.congr_of_eventuallyEq (sameVelocity i).symm)
  · intro continuous
    exact collision.secondDiscontinuous
      (continuous.congr_of_eventuallyEq (sameVelocity j).symm)
  · have pairs : (fun s => (Δ s i, Δ s j)) =ᶠ[𝓝[>] t]
        (fun s => (Γ s i, Γ s j)) := by
      filter_upwards [same.filter_mono nhdsWithin_le_nhds] with s hs
      exact congrArg (fun W => (W i, W j)) hs
    have outgoing := (tendsto_congr' pairs).mpr collision.outgoing
    simpa only [value] using outgoing

/-- Local equality of real paths preserves the actual particle-collision
predicate in both directions, with its genuine oriented event witness. -/
theorem realTimeOriginalParticleCollisionAt_iff_of_eventuallyEq
    {d N : ℕ} {ε t : ℝ} {Γ Δ : ℝ → Boltzmann.Configuration d N}
    (same : Δ =ᶠ[𝓝 t] Γ) (i : Fin N) :
    RealTimeOriginalParticleCollisionAt ε Δ i t ↔
      RealTimeOriginalParticleCollisionAt ε Γ i t := by
  constructor
  · rintro ⟨j, ω, collision⟩
    exact ⟨j, ω, collision.congr_of_eventuallyEq same.symm⟩
  · rintro ⟨j, ω, collision⟩
    exact ⟨j, ω, collision.congr_of_eventuallyEq same⟩

private theorem localInterval_laws_of_eventuallyEq
    {d N : ℕ} {ε a b t : ℝ} {Γ Δ : ℝ → Boltzmann.Configuration d N}
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (ht : t ∈ Ioo a b) (same : Δ =ᶠ[𝓝 t] Γ) :
    Boltzmann.Nonoverlap ε (Δ t) ∧
    (∀ i, ContinuousAt (fun s => (Δ s i).1) t) ∧
    (∀ i, ContinuousWithinAt (fun s => (Δ s i).2) (Iic t) t) ∧
    (∀ i j ω, i ≠ j → ContactAtNormal ε (Δ t i).1 (Δ t j).1 ω →
      RealTimeOriginalCollisionAtPair ε Δ t i j ω) ∧
    (∀ i, RealTimeOriginalParticleCollisionAt ε Δ i t ↔
      ¬ ContinuousAt (fun s => (Δ s i).2) t) ∧
    (∀ i, ¬ RealTimeOriginalParticleCollisionAt ε Δ i t →
      HasDerivAt (fun s => Δ s i) ((Δ t i).2, 0) t) := by
  have value : Δ t = Γ t := same.eq_of_nhds
  have samePhase (i : Fin N) : (fun s => Δ s i) =ᶠ[𝓝 t] (fun s => Γ s i) := by
    filter_upwards [same] with s hs
    exact congrFun hs i
  have samePosition (i : Fin N) :
      (fun s => (Δ s i).1) =ᶠ[𝓝 t] (fun s => (Γ s i).1) := by
    filter_upwards [samePhase i] with s hs
    exact congrArg Prod.fst hs
  have sameVelocity (i : Fin N) :
      (fun s => (Δ s i).2) =ᶠ[𝓝 t] (fun s => (Γ s i).2) := by
    filter_upwards [samePhase i] with s hs
    exact congrArg Prod.snd hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [value] using original.remainsNonoverlapping t ht
  · intro i
    exact (original.positionContinuous i t ht).congr_of_eventuallyEq (samePosition i)
  · intro i
    exact (original.velocityLeftContinuous i t ht).congr_of_eventuallyEq
      ((sameVelocity i).filter_mono nhdsWithin_le_nhds)
      (congrArg (fun W => (W i).2) value)
  · intro i j ω distinct contact
    have source : ContactAtNormal ε (Γ t i).1 (Γ t j).1 ω := by
      simpa only [value] using contact
    exact (original.contact_is_collision ht distinct source).congr_of_eventuallyEq same
  · intro i
    constructor
    · rintro ⟨j, ω, collision⟩
      exact collision.firstDiscontinuous
    · intro discontinuous
      have sourceDiscontinuous : ¬ ContinuousAt (fun s => (Γ s i).2) t := by
        intro continuous
        exact discontinuous (continuous.congr_of_eventuallyEq (sameVelocity i))
      obtain ⟨j, ω, collision⟩ :=
        (original.particleCollision_iff_velocityDiscontinuous i t ht).mpr sourceDiscontinuous
      exact ⟨j, ω, collision.congr_of_eventuallyEq same⟩
  · intro i noCollision
    have sourceNoCollision : ¬ RealTimeOriginalParticleCollisionAt ε Γ i t := by
      intro collision
      exact noCollision ((realTimeOriginalParticleCollisionAt_iff_of_eventuallyEq same i).mpr
        collision)
    have derivative := (original.freeFlight i t ht sourceNoCollision).congr_of_eventuallyEq
      (samePhase i)
    simpa only [value] using derivative

/-- Genuine neighborhood realization by actual interval paths gives the
literal laws of the target path on its whole displayed open interval.
The source interval may depend on the observation time. -/
theorem originalOnOpenInterval_of_local_realizations
    {d N : ℕ} {ε a b : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (hab : a < b)
    (realizations : ∀ t ∈ Ioo a b,
      ∃ (u v : ℝ) (Δ : ℝ → Boltzmann.Configuration d N),
        t ∈ Ioo u v ∧ OriginalHardSphereTrajectoryOnOpenInterval ε Δ u v ∧
          Γ =ᶠ[𝓝 t] Δ) :
    OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b := by
  have laws (t : ℝ) (ht : t ∈ Ioo a b) :
      Boltzmann.Nonoverlap ε (Γ t) ∧
      (∀ i, ContinuousAt (fun s => (Γ s i).1) t) ∧
      (∀ i, ContinuousWithinAt (fun s => (Γ s i).2) (Iic t) t) ∧
      (∀ i j ω, i ≠ j → ContactAtNormal ε (Γ t i).1 (Γ t j).1 ω →
        RealTimeOriginalCollisionAtPair ε Γ t i j ω) ∧
      (∀ i, RealTimeOriginalParticleCollisionAt ε Γ i t ↔
        ¬ ContinuousAt (fun s => (Γ s i).2) t) ∧
      (∀ i, ¬ RealTimeOriginalParticleCollisionAt ε Γ i t →
        HasDerivAt (fun s => Γ s i) ((Γ t i).2, 0) t) := by
    obtain ⟨u, v, Δ, member, original, same⟩ := realizations t ht
    exact localInterval_laws_of_eventuallyEq original member same
  exact
    { intervalNonempty := hab
      remainsNonoverlapping := fun t ht => (laws t ht).1
      positionContinuous := fun i t ht => (laws t ht).2.1 i
      velocityLeftContinuous := fun i t ht => (laws t ht).2.2.1 i
      contact_is_collision := fun t ht i j ω distinct contact =>
        (laws t ht).2.2.2.1 i j ω distinct contact
      particleCollision_iff_velocityDiscontinuous := fun i t ht => (laws t ht).2.2.2.2.1 i
      freeFlight := fun i t ht noCollision => (laws t ht).2.2.2.2.2 i noCollision }

/-- If a real path is genuinely locally equal to interval solutions at
every real time, it satisfies the global real-time primitive source laws.
No whole-line original certificate for the target is assumed. -/
theorem realTimeOriginal_of_local_openInterval_realizations
    {d N : ℕ} {ε : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (realizations : ∀ t : ℝ,
      ∃ (u v : ℝ) (Δ : ℝ → Boltzmann.Configuration d N),
        t ∈ Ioo u v ∧ OriginalHardSphereTrajectoryOnOpenInterval ε Δ u v ∧
          Γ =ᶠ[𝓝 t] Δ) :
    RealTimeOriginalHardSphereTrajectory ε Γ := by
  have laws (t : ℝ) :
      Boltzmann.Nonoverlap ε (Γ t) ∧
      (∀ i, ContinuousAt (fun s => (Γ s i).1) t) ∧
      (∀ i, ContinuousWithinAt (fun s => (Γ s i).2) (Iic t) t) ∧
      (∀ i j ω, i ≠ j → ContactAtNormal ε (Γ t i).1 (Γ t j).1 ω →
        RealTimeOriginalCollisionAtPair ε Γ t i j ω) ∧
      (∀ i, RealTimeOriginalParticleCollisionAt ε Γ i t ↔
        ¬ ContinuousAt (fun s => (Γ s i).2) t) ∧
      (∀ i, ¬ RealTimeOriginalParticleCollisionAt ε Γ i t →
        HasDerivAt (fun s => Γ s i) ((Γ t i).2, 0) t) := by
    obtain ⟨u, v, Δ, member, original, same⟩ := realizations t
    exact localInterval_laws_of_eventuallyEq original member same
  exact
    { remainsNonoverlapping := fun t => (laws t).1
      positionContinuous := fun i => continuous_iff_continuousAt.mpr (fun t => (laws t).2.1 i)
      velocityLeftContinuous := fun i t => (laws t).2.2.1 i
      contact_is_collision := fun t i j ω distinct contact =>
        (laws t).2.2.2.1 i j ω distinct contact
      particleCollision_iff_velocityDiscontinuous := fun i t => (laws t).2.2.2.2.1 i
      freeFlight := fun i t noCollision => (laws t).2.2.2.2.2 i noCollision }

/-- Changing an interval solution outside its open source interval, while
agreeing literally everywhere inside, preserves every primitive law there. -/
theorem OriginalHardSphereTrajectoryOnOpenInterval.congr
    {d N : ℕ} {ε a b : ℝ} {Γ Δ : ℝ → Boltzmann.Configuration d N}
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (agree : Set.EqOn Δ Γ (Ioo a b)) :
    OriginalHardSphereTrajectoryOnOpenInterval ε Δ a b := by
  apply originalOnOpenInterval_of_local_realizations original.intervalNonempty
  intro t ht
  refine ⟨a, b, Γ, ht, original, ?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact agree hs

/-- A literal real-time piecewise candidate: its join value is taken from
the first path. Agreement on an open overlap will identify that value
with the second path without replacing an incoming collision by its limit. -/
def originalRealPathGlue {d N : ℕ}
    (Γ Δ : ℝ → Boltzmann.Configuration d N) (cut : ℝ)
    (t : ℝ) : Boltzmann.Configuration d N :=
  if t ≤ cut then Γ t else Δ t

/-- Two actual interval solutions that agree throughout their open
overlap glue to an actual interval solution. Both source intervals contain
the cut strictly. No source law, continuity, or trajectory certificate of
the displayed piecewise candidate is assumed. -/
theorem originalOnOpenInterval_glue_of_overlap
    {d N : ℕ} {ε a b c e cut : ℝ} {Γ Δ : ℝ → Boltzmann.Configuration d N}
    (first : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (second : OriginalHardSphereTrajectoryOnOpenInterval ε Δ c e)
    (firstCut : cut ∈ Ioo a b) (secondCut : cut ∈ Ioo c e)
    (agree : Set.EqOn Γ Δ (Ioo a b ∩ Ioo c e)) :
    OriginalHardSphereTrajectoryOnOpenInterval ε (originalRealPathGlue Γ Δ cut) a e := by
  apply originalOnOpenInterval_of_local_realizations (firstCut.1.trans secondCut.2)
  intro t ht
  rcases lt_trichotomy t cut with before | rfl | after
  · refine ⟨a, b, Γ, ⟨ht.1, before.trans firstCut.2⟩, first, ?_⟩
    filter_upwards [Iio_mem_nhds before] with s hs
    exact ite_eq_left hs.le
  · refine ⟨a, b, Γ, firstCut, first, ?_⟩
    have near := inter_mem (isOpen_Ioo.mem_nhds firstCut) (isOpen_Ioo.mem_nhds secondCut)
    filter_upwards [near] with s hs
    unfold originalRealPathGlue
    split_ifs
    · rfl
    · exact (agree hs).symm
  · refine ⟨c, e, Δ, ⟨secondCut.1.trans after, ht.2⟩, second, ?_⟩
    filter_upwards [Ioi_mem_nhds after] with s hs
    exact ite_eq_right (not_le.mpr hs)

end Boltzmann.HardSphere
