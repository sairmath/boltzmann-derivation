module

public import Boltzmann.HardSphere.BFKRealTimeOriginalTrajectory
public import Boltzmann.HardSphere.AlexanderExceptionalSet

/-!
# Literal original laws on an open real-time interval

This is a local existence interface, not a global-realization certificate.
The path is a real-time function, but its primitive source laws are required
only at times in the displayed nonempty open interval. All continuity,
derivative and strict-right-limit assertions are genuine germ assertions
there. Openness ensures that changing the path outside the interval cannot
affect those local assertions. The endpoints are deliberately not assigned
one-sided substitute collision laws.

The zero-collision construction below uses the actual path
`t ↦ configurationFreeTransport t Z`. Its geometric domain tests strict
separation at every time in the entire compact real interval `[a,b]`,
including both endpoints and negative times when present. The domain is
proved open by compact projection. Membership constructs the local laws
directly; neither global original existence, future regularity, a selected
branch realization, nor a collision-free certificate is an input.

These local laws and this single primitive do not yet prove a finite-word
realization, a cover of ordinary collision states, or Alexander's full
finite-window open-domain theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open Boltzmann.Kinetic
open scoped Topology

/-- The literal real-time original laws, restricted to a nonempty open
interval. The collision predicate is the pre-existing actual ordered
collision predicate, with two actual velocity discontinuities, oriented
geometric contact and the genuine reflected strict-right pair limit.
No existence, uniqueness, collision count or local-finiteness field occurs. -/
structure OriginalHardSphereTrajectoryOnOpenInterval {d N : ℕ} (ε : ℝ)
    (Γ : ℝ → Boltzmann.Configuration d N) (a b : ℝ) : Prop where
  intervalNonempty : a < b
  remainsNonoverlapping : ∀ t ∈ Ioo a b, Boltzmann.Nonoverlap ε (Γ t)
  positionContinuous : ∀ i t, t ∈ Ioo a b →
    ContinuousAt (fun s => (Γ s i).1) t
  velocityLeftContinuous : ∀ i t, t ∈ Ioo a b →
    ContinuousWithinAt (fun s => (Γ s i).2) (Iic t) t
  contact_is_collision : ∀ ⦃t : ℝ⦄, t ∈ Ioo a b →
    ∀ ⦃i j : Fin N⦄ ⦃ω : Boltzmann.Velocity d⦄,
      i ≠ j → ContactAtNormal ε (Γ t i).1 (Γ t j).1 ω →
        RealTimeOriginalCollisionAtPair ε Γ t i j ω
  particleCollision_iff_velocityDiscontinuous : ∀ i t, t ∈ Ioo a b →
    (RealTimeOriginalParticleCollisionAt ε Γ i t ↔
      ¬ ContinuousAt (fun s => (Γ s i).2) t)
  freeFlight : ∀ i t, t ∈ Ioo a b →
    ¬ RealTimeOriginalParticleCollisionAt ε Γ i t →
      HasDerivAt (fun s => Γ s i) ((Γ t i).2, 0) t

/-- The time carrier of the local laws is genuinely open in the real line. -/
theorem OriginalHardSphereTrajectoryOnOpenInterval.isOpen_timeDomain
    {d N : ℕ} {ε a b : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (_original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b) :
    IsOpen (Ioo a b) := isOpen_Ioo

/-- Restricting a genuine complete original trajectory gives these exact
local laws. The local interface does not require this global input. -/
theorem RealTimeOriginalHardSphereTrajectory.on_openInterval
    {d N : ℕ} {ε a b : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : RealTimeOriginalHardSphereTrajectory ε Γ) (hab : a < b) :
    OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b where
  intervalNonempty := hab
  remainsNonoverlapping t _ht := original.remainsNonoverlapping t
  positionContinuous i t _ht := (original.positionContinuous i).continuousAt
  velocityLeftContinuous i t _ht := original.velocityLeftContinuous i t
  contact_is_collision := by
    intro t _ht i j ω distinct contact
    exact original.contact_is_collision distinct contact
  particleCollision_iff_velocityDiscontinuous i t _ht :=
    original.particleCollision_iff_velocityDiscontinuous i t
  freeFlight i t _ht noCollision := original.freeFlight i t noCollision

/-- Literal local laws restrict to any smaller nonempty open interval. -/
theorem OriginalHardSphereTrajectoryOnOpenInterval.mono
    {d N : ℕ} {ε a b c e : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (hce : c < e) (subset : Ioo c e ⊆ Ioo a b) :
    OriginalHardSphereTrajectoryOnOpenInterval ε Γ c e where
  intervalNonempty := hce
  remainsNonoverlapping t ht := original.remainsNonoverlapping t (subset ht)
  positionContinuous i t ht := original.positionContinuous i t (subset ht)
  velocityLeftContinuous i t ht := original.velocityLeftContinuous i t (subset ht)
  contact_is_collision := by
    intro t ht i j ω distinct contact
    exact original.contact_is_collision (subset ht) distinct contact
  particleCollision_iff_velocityDiscontinuous i t ht :=
    original.particleCollision_iff_velocityDiscontinuous i t (subset ht)
  freeFlight i t ht noCollision := original.freeFlight i t (subset ht) noCollision

/-- At an interior time, actual collision witnesses are exactly geometric
contact for the displayed distinct ordered pair. The reverse direction
constructs the true oriented normal, not an abstract event label. -/
theorem OriginalHardSphereTrajectoryOnOpenInterval.exists_collisionAtPair_iff_dist_eq
    {d N : ℕ} {ε a b t : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (hε : 0 < ε) (ht : t ∈ Ioo a b) {i j : Fin N} (distinct : i ≠ j) :
    (∃ ω : Boltzmann.Velocity d, RealTimeOriginalCollisionAtPair ε Γ t i j ω) ↔
      dist (Γ t i).1 (Γ t j).1 = ε := by
  constructor
  · rintro ⟨ω, collision⟩
    exact contactAtNormal_dist hε.le collision.contact
  · intro contact
    obtain ⟨ω, normal⟩ :=
      (exists_contactAtNormal_iff_dist_eq hε (Γ t i).1 (Γ t j).1).mpr contact
    exact ⟨ω, original.contact_is_collision ht distinct normal⟩

/-- Interior velocity discontinuity is equivalent to an actual geometric
contact involving the selected particle. Both source directions remain
visible; a collision predicate alone is not used as a replacement premise. -/
theorem OriginalHardSphereTrajectoryOnOpenInterval.velocityDiscontinuous_iff_contact
    {d N : ℕ} {ε a b t : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (hε : 0 < ε) (ht : t ∈ Ioo a b) (i : Fin N) :
    (¬ ContinuousAt (fun s => (Γ s i).2) t) ↔
      ∃ j : Fin N, i ≠ j ∧ dist (Γ t i).1 (Γ t j).1 = ε := by
  constructor
  · intro discontinuous
    obtain ⟨j, ω, collision⟩ :=
      (original.particleCollision_iff_velocityDiscontinuous i t ht).mpr discontinuous
    exact ⟨j, collision.distinct, contactAtNormal_dist hε.le collision.contact⟩
  · rintro ⟨j, distinct, contact⟩
    obtain ⟨ω, collision⟩ :=
      (original.exists_collisionAtPair_iff_dist_eq hε ht distinct).mpr contact
    exact (original.particleCollision_iff_velocityDiscontinuous i t ht).mp
      ⟨j, ω, collision⟩

/-- The literal compact real-window zero-collision domain. Both orders of
every distinct particle pair are tested, with no sampled-time replacement. -/
def originalZeroCollisionRealWindowDomain (d N : ℕ) (ε a b : ℝ) :
    Set (Boltzmann.Configuration d N) :=
  {Z | ∀ t ∈ Icc a b, ∀ i j : Fin N, i ≠ j →
    ε < dist (configurationFreeTransport t Z i).1
      (configurationFreeTransport t Z j).1}

/-- Whole-compact-window strict separation is open in the actual finite
Euclidean initial configuration space. This includes negative-time windows. -/
theorem isOpen_originalZeroCollisionRealWindowDomain
    (d N : ℕ) (ε a b : ℝ) :
    IsOpen (originalZeroCollisionRealWindowDomain d N ε a b) := by
  let bad : Fin N → Fin N → Set (Boltzmann.Configuration d N) := fun i j =>
    {Z | ∃ t : Icc a b,
      dist (configurationFreeTransport (t : ℝ) Z i).1
        (configurationFreeTransport (t : ℝ) Z j).1 ≤ ε}
  have closed (i j : Fin N) : IsClosed (bad i j) := by
    let relation : Set (Boltzmann.Configuration d N × Icc a b) :=
      {p | dist (configurationFreeTransport (p.2 : ℝ) p.1 i).1
        (configurationFreeTransport (p.2 : ℝ) p.1 j).1 ≤ ε}
    have relationClosed : IsClosed relation := by
      apply isClosed_le _ continuous_const
      unfold configurationFreeTransport freeTransport
      fun_prop
    have image : bad i j = Prod.fst '' relation := by
      ext Z
      constructor
      · rintro ⟨t, ht⟩
        exact ⟨(Z, t), ht, rfl⟩
      · rintro ⟨⟨Z, t⟩, ht, rfl⟩
        exact ⟨t, ht⟩
    rw [image]
    exact isClosedMap_fst_of_compactSpace relation relationClosed
  have carrier : originalZeroCollisionRealWindowDomain d N ε a b =
      ⋂ i : Fin N, ⋂ j : Fin N, ⋂ (_distinct : i ≠ j), (bad i j)ᶜ := by
    ext Z
    simp only [originalZeroCollisionRealWindowDomain, Set.mem_ofPred_eq,
      Set.mem_iInter, Set.mem_compl_iff, bad, not_exists, not_le]
    constructor
    · intro separated i j distinct t
      exact separated t t.property i j distinct
    · intro separated t ht i j distinct
      exact separated i j distinct ⟨t, ht⟩
  rw [carrier]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  apply isOpen_iInter_of_finite
  intro _distinct
  exact (closed i j).isOpen_compl

/-- The actual free-flight candidate has no actual original particle
collision: each velocity is constant and therefore continuous. This fact
alone does not assert nonoverlap or the geometric contact-trigger law. -/
theorem not_realTimeOriginalParticleCollisionAt_configurationFreeTransport
    {d N : ℕ} (ε : ℝ) (Z : Boltzmann.Configuration d N) (i : Fin N) (t : ℝ) :
    ¬ RealTimeOriginalParticleCollisionAt ε
      (fun s => configurationFreeTransport s Z) i t := by
  rintro ⟨j, ω, collision⟩
  apply collision.firstDiscontinuous
  change ContinuousAt (fun _s : ℝ => (Z i).2) t
  exact continuousAt_const

/-- Differentiating the genuine time-parametrized free path gives the
literal source phase derivative `(v_i,0)`, at every real time. -/
theorem hasDerivAt_configurationFreeTransport_time_apply
    {d N : ℕ} (Z : Boltzmann.Configuration d N) (i : Fin N) (t : ℝ) :
    HasDerivAt (fun s : ℝ => configurationFreeTransport s Z i)
      ((configurationFreeTransport t Z i).2, 0) t := by
  have positionDerivative : HasDerivAt
      (fun s : ℝ => (Z i).1 + s • (Z i).2) (Z i).2 t := by
    simpa using ((hasDerivAt_id t).smul_const (Z i).2).const_add (Z i).1
  have velocityDerivative : HasDerivAt (fun _s : ℝ => (Z i).2) 0 t :=
    hasDerivAt_const t (Z i).2
  simpa only [configurationFreeTransport, freeTransport] using
    positionDerivative.prodMk velocityDerivative

/-- Membership in the actual whole-window geometric domain constructs
literal original laws on its open interior for the explicit free candidate.
No globally original extension or future regularity is assumed. Positive
diameter is explicit; the construction itself works for every finite `d,N`. -/
theorem originalOnOpenInterval_configurationFreeTransport_of_realWindow
    {d N : ℕ} {ε a b : ℝ} {Z : Boltzmann.Configuration d N}
    (hε : 0 < ε) (hab : a < b)
    (separated : Z ∈ originalZeroCollisionRealWindowDomain d N ε a b) :
    OriginalHardSphereTrajectoryOnOpenInterval ε
      (fun t => configurationFreeTransport t Z) a b where
  intervalNonempty := hab
  remainsNonoverlapping := by
    intro t ht i j distinct
    exact (separated t ⟨ht.1.le, ht.2.le⟩ i j distinct).le
  positionContinuous := by
    intro i t _ht
    unfold configurationFreeTransport freeTransport
    fun_prop
  velocityLeftContinuous := by
    intro i t _ht
    change ContinuousWithinAt (fun _s : ℝ => (Z i).2) (Iic t) t
    exact continuousWithinAt_const
  contact_is_collision := by
    intro t ht i j ω distinct contact
    have strict := separated t ⟨ht.1.le, ht.2.le⟩ i j distinct
    exact ((ne_of_gt strict) (contactAtNormal_dist hε.le contact)).elim
  particleCollision_iff_velocityDiscontinuous := by
    intro i t _ht
    constructor
    · rintro ⟨j, ω, collision⟩
      exact collision.firstDiscontinuous
    · intro discontinuous
      apply False.elim
      apply discontinuous
      change ContinuousAt (fun _s : ℝ => (Z i).2) t
      exact continuousAt_const
  freeFlight := by
    intro i t _ht _noCollision
    exact hasDerivAt_configurationFreeTransport_time_apply Z i t

/-- A real window containing zero has an explicitly constructed local
original path with the prescribed initial value. This finite-window
existence statement does not extend the path's laws outside `(a,b)`. -/
theorem exists_originalOnOpenInterval_of_zeroRealWindow
    {d N : ℕ} {ε a b : ℝ} {Z : Boltzmann.Configuration d N}
    (hε : 0 < ε) (ha : a < 0) (hb : 0 < b)
    (separated : Z ∈ originalZeroCollisionRealWindowDomain d N ε a b) :
    ∃ Γ : ℝ → Boltzmann.Configuration d N,
      Γ 0 = Z ∧ OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b := by
  refine ⟨fun t => configurationFreeTransport t Z, ?_,
    originalOnOpenInterval_configurationFreeTransport_of_realWindow hε
      (lt_trans ha hb) separated⟩
  funext i
  exact freeTransport_zero (Z i)

end Boltzmann.HardSphere
