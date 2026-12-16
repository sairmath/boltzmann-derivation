module

public import Boltzmann.HardSphere.AlexanderRelativeFreeFlight
public import Boltzmann.HardSphere.AlexanderHistoryCollisionWord

/-!
# Literal free continuation of a complete incoming history

Continue the actual phase at a collision-free earlier cut by the Euclidean
free shear. A genuinely event-free half-open window identifies this path
with the original THROUGH the incoming terminal value. The original path
may collide at that terminal time; the continuation does not perform its
outgoing reflection. Ordered labels, normals and the event at time zero
are preserved strictly before the positive terminal time.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set Boltzmann.Kinetic
open scoped NNReal Topology

/-- Preserve the actual prefix through `U`, then follow its literal free
shear. This raw definition does not assert the original future governing rule. -/
def alexanderIncomingFreeContinuation {d N : ℕ} (γ : RawTrajectory d N)
    (U : ℝ≥0) : RawTrajectory d N :=
  fun t => if t ≤ U then γ t else configurationFreeTransport ((t : ℝ) - (U : ℝ)) (γ U)

/-- The original prefix, including its cut value, is unchanged. -/
theorem alexanderIncomingFreeContinuation_eq_of_le
    {d N : ℕ} (γ : RawTrajectory d N) {U t : ℝ≥0} (before : t ≤ U) :
    alexanderIncomingFreeContinuation γ U t = γ t := by
  simp only [alexanderIncomingFreeContinuation, ite_eq_left before]

/-- The free tail includes the cut itself with zero elapsed time. -/
theorem alexanderIncomingFreeContinuation_eq_free_of_le
    {d N : ℕ} (γ : RawTrajectory d N) {U t : ℝ≥0} (after : U ≤ t) :
    alexanderIncomingFreeContinuation γ U t =
      configurationFreeTransport ((t : ℝ) - (U : ℝ)) (γ U) := by
  rcases eq_or_lt_of_le after with rfl | strict
  · funext i
    simp [alexanderIncomingFreeContinuation, configurationFreeTransport]
  · exact ite_eq_right (not_le_of_gt strict)

/-- The actual event-free incoming window supplies equality of the WHOLE
closed history, even if the original trajectory reflects just after `T`. -/
theorem alexanderIncomingFreeContinuation_prefixEquivalent
    {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N}
    (admissible : AdmissibleTrajectory ε γ) (flight : FreeFlightTrajectory ε γ)
    {U T : ℝ≥0} (none : ∀ t, U ≤ t → t < T → ¬ CollisionAt ε γ t) :
    TrajectoryPrefixEquivalent T (alexanderIncomingFreeContinuation γ U) γ := by
  apply trajectoryPrefixEquivalent_iff.mpr
  intro t bound
  by_cases before : t ≤ U
  · exact alexanderIncomingFreeContinuation_eq_of_le γ before
  · have after : U ≤ t := (lt_of_not_ge before).le
    rw [alexanderIncomingFreeContinuation_eq_free_of_le γ after]
    exact (forwardFreeTransport_eq_of_noCollisionWindow admissible flight after
      (fun s left right => none s left (right.trans_le bound))).symm

/-- Strictly after the earlier cut the entire phase germ is free, including
the original incoming terminal point when `U < T`. -/
theorem alexanderIncomingFreeContinuation_eventuallyEq_free
    {d N : ℕ} (γ : RawTrajectory d N) {U t : ℝ≥0} (after : U < t) :
    alexanderIncomingFreeContinuation γ U =ᶠ[𝓝 t]
      (fun s => configurationFreeTransport ((s : ℝ) - (U : ℝ)) (γ U)) := by
  filter_upwards [Ioi_mem_nhds after] with s hs
  exact alexanderIncomingFreeContinuation_eq_free_of_le γ hs.le

/-- Every particle velocity is continuous in the free tail; this includes
an original terminal collision once the continuation cut is earlier. -/
theorem alexanderIncomingFreeContinuation_velocityContinuous
    {d N : ℕ} (γ : RawTrajectory d N) {U t : ℝ≥0} (after : U < t) (i : Fin N) :
    VelocityContinuousAt (alexanderIncomingFreeContinuation γ U) i t := by
  apply (continuousAt_const (y := (γ U i).2)).congr_of_eventuallyEq
  filter_upwards [alexanderIncomingFreeContinuation_eventuallyEq_free γ after] with s hs
  change (alexanderIncomingFreeContinuation γ U s i).2 = _
  rw [hs]
  rfl

/-- No genuine collision occurs in the freely continued tail. This does
not prohibit geometric overlaps in modified dynamics. -/
theorem alexanderIncomingFreeContinuation_noCollision
    {d N : ℕ} {ε : ℝ} (γ : RawTrajectory d N) {U t : ℝ≥0} (after : U < t) :
    ¬ CollisionAt ε (alexanderIncomingFreeContinuation γ U) t := by
  rintro ⟨i, j, ω, collision⟩
  exact collision.discontinuities.first
    (alexanderIncomingFreeContinuation_velocityContinuous γ after i)

/-- All past oriented collision witnesses are retained; neither pair order
nor the physical normal is reconstructed from event cardinalities. -/
theorem alexanderIncomingFreeContinuation_collisionAtPair_iff
    {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N}
    (admissible : AdmissibleTrajectory ε γ) (flight : FreeFlightTrajectory ε γ)
    {U T t : ℝ≥0} (none : ∀ s, U ≤ s → s < T → ¬ CollisionAt ε γ s)
    (before : t < T) (i j : Fin N) (ω : Boltzmann.Velocity d) :
    CollisionAtPair ε (alexanderIncomingFreeContinuation γ U) t i j ω ↔
      CollisionAtPair ε γ t i j ω := by
  have same := (alexanderIncomingFreeContinuation_prefixEquivalent admissible flight none).eventuallyEq_of_lt before
  exact ⟨fun event => event.congr_of_eventuallyEq same.symm,
    fun event => event.congr_of_eventuallyEq same⟩

/-- The full collision carrier of the continuation is exactly the original
STRICT incoming carrier. A terminal event is excluded; a zero event remains. -/
theorem alexanderIncomingFreeContinuation_collisionTimes
    {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N}
    (admissible : AdmissibleTrajectory ε γ) (flight : FreeFlightTrajectory ε γ)
    {U T : ℝ≥0} (order : U < T)
    (none : ∀ s, U ≤ s → s < T → ¬ CollisionAt ε γ s) :
    collisionTimes ε (alexanderIncomingFreeContinuation γ U) = collisionTimes ε γ ∩ Iio T := by
  ext t
  constructor
  · intro event
    have before : t < T := by
      by_contra notBefore
      exact alexanderIncomingFreeContinuation_noCollision γ
        (order.trans_le (le_of_not_gt notBefore)) event
    obtain ⟨i, j, ω, collision⟩ := event
    exact ⟨⟨i, j, ω, (alexanderIncomingFreeContinuation_collisionAtPair_iff
      admissible flight none before i j ω).mp collision⟩, before⟩
  · rintro ⟨⟨i, j, ω, collision⟩, before⟩
    exact ⟨i, j, ω, (alexanderIncomingFreeContinuation_collisionAtPair_iff
      admissible flight none before i j ω).mpr collision⟩

end Boltzmann.HardSphere
