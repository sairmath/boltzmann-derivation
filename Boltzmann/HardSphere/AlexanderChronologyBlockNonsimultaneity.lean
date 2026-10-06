module

public import Boltzmann.HardSphere.AlexanderOriginalChronologyBlockRealization
public import Boltzmann.HardSphere.AlexanderOriginalOpenIntervalCenteredComparison
public import Boltzmann.HardSphere.BFKRealTimeCollisionBound

/-!
# Actual unordered collision uniqueness in primitive chronology blocks

Every nonparticipant in the literal one-collision candidate has constant
velocity. Thus any genuine colliding pair is the selected unordered pair,
without assuming physical admissibility or counting its events. Geometric
block membership then constructs a local original with that property.
Incoming local uniqueness transports it to ANY original on the same closed
block window, retaining zero durations and both endpoint observations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open Boltzmann.Kinetic
open scoped NNReal Topology

/-- An actual collision of the explicit one-collision candidate can
only involve its selected unordered pair. This conclusion needs no assumed
original laws, event finiteness, contact regularity or chronology membership. -/
theorem oneCollisionRealCandidate_colliding_pair
    {d N : ℕ} {ε t : ℝ} {i j k l : Fin N} {ω : Boltzmann.Velocity d}
    {Z : Boltzmann.Configuration d N}
    (collision : RealTimeOriginalCollisionAtPair ε (oneCollisionRealCandidate ε i j Z) t k l ω) :
    (k = i ∧ l = j) ∨ (k = j ∧ l = i) := by
  have participant (p : Fin N)
      (discontinuous : ¬ ContinuousAt (fun s => (oneCollisionRealCandidate ε i j Z s p).2) t) :
      p = i ∨ p = j := by
    by_contra neither
    have first : p ≠ i := fun equal => neither (Or.inl equal)
    have second : p ≠ j := fun equal => neither (Or.inr equal)
    have velocity : (fun s : ℝ => (oneCollisionRealCandidate ε i j Z s p).2) =
        (fun _ : ℝ => (Z p).2) := by
      funext s
      rw [oneCollisionRealCandidate_apply_other ε i j Z p first second s]
      rfl
    apply discontinuous
    rw [velocity]
    exact continuousAt_const
  rcases participant k collision.firstDiscontinuous with first | first <;>
    rcases participant l collision.secondDiscontinuous with second | second
  · exact False.elim (collision.distinct (first.trans second.symm))
  · exact Or.inl ⟨first, second⟩
  · exact Or.inr ⟨first, second⟩
  · exact False.elim (collision.distinct (first.trans second.symm))

/-- The explicit single-jump candidate has no two distinct unordered
colliding pairs at any real time. This does not assert that arbitrary
parameters make it physically original. -/
theorem oneCollisionRealCandidate_noSimultaneousCollisions
    {d N : ℕ} (ε : ℝ) (i j : Fin N) (Z : Boltzmann.Configuration d N) :
    RealTimeNoSimultaneousCollisions ε (oneCollisionRealCandidate ε i j Z) := by
  intro t k l m n ω ω' first second
  have firstPair := oneCollisionRealCandidate_colliding_pair first
  have secondPair := oneCollisionRealCandidate_colliding_pair second
  rcases firstPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases secondPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- Genuine geometric block membership constructs a locally original
path with exact endpoint states and globally unique unordered collision
pairs. Global nonsimultaneity here does not assert global original laws. -/
theorem OriginalChronologyBlock.exists_nonsimultaneous_localRealization
    {d N : ℕ} {ε : ℝ} (positive : 0 < ε) (block : OriginalChronologyBlock N)
    {Z : Boltzmann.Configuration d N} (member : Z ∈ block.domain ε) :
    ∃ (Γ : ℝ → Boltzmann.Configuration d N) (a b : ℝ),
      a < 0 ∧ (block.duration : ℝ) < b ∧
      OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b ∧
      Γ 0 = Z ∧ Γ (block.duration : ℝ) = block.endpoint ε Z ∧
      RealTimeNoSimultaneousCollisions ε Γ := by
  cases block with
  | freeFlight T =>
      obtain ⟨r₀, r₁, p₀, p₁, extended⟩ :=
        exists_extendedZeroCollisionRealWindow_of_zeroChronology member
      refine ⟨fun s => configurationFreeTransport s Z, -r₀, (T : ℝ) + r₁,
        neg_neg_of_pos p₀, lt_add_of_pos_right (T : ℝ) p₁,
        originalOnOpenInterval_configurationFreeTransport_of_realWindow positive
          (by linarith [T.property]) extended, ?_, rfl, ?_⟩
      · funext k
        exact freeTransport_zero (Z k)
      · intro t i j k l ω ω' collision _other
        exact False.elim (collision.firstDiscontinuous (show ContinuousAt
          (fun _ : ℝ => (Z i).2) t from continuousAt_const))
  | oneCollision T i j =>
      obtain ⟨a, b, before, after, _contains, original⟩ :=
        oneCollisionRealCandidate_original_neighborhood_closedHorizon member
      exact ⟨oneCollisionRealCandidate ε i j Z, a, b, before, after, original,
        oneCollisionRealCandidate_initial member, oneCollisionRealCandidate_terminal member,
        oneCollisionRealCandidate_noSimultaneousCollisions ε i j Z⟩

/-- Any actual local original in a geometric block has its literal
endpoint and no simultaneous distinct unordered pairs on the entire CLOSED
window. This follows from incoming uniqueness and genuine event-germ
transport, not a finite count or an assumed block realization. -/
theorem OriginalChronologyBlock.endpoint_and_noSimultaneous_on_window
    {d N : ℕ} {ε a b : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (positive : 0 < ε) (block : OriginalChronologyBlock N)
    (before : a < 0) (after : (block.duration : ℝ) < b)
    (member : Γ 0 ∈ block.domain ε) :
    block.endpoint ε (Γ 0) = Γ (block.duration : ℝ) ∧
      ∀ t ∈ Icc (0 : ℝ) (block.duration : ℝ),
        ∀ (i j k l : Fin N) (ω ω' : Boltzmann.Velocity d),
          RealTimeOriginalCollisionAtPair ε Γ t i j ω →
          RealTimeOriginalCollisionAtPair ε Γ t k l ω' →
            (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  obtain ⟨Δ, c, e, left, right, reference, initial, terminal, unique⟩ :=
    block.exists_nonsimultaneous_localRealization positive member
  have durationNonnegative := block.duration.property
  have inBoth (t : ℝ) (time : t ∈ Icc (0 : ℝ) (block.duration : ℝ)) :
      t ∈ Ioo a b ∩ Ioo c e :=
    ⟨⟨before.trans_le time.1, time.2.trans_lt after⟩,
      ⟨left.trans_le time.1, time.2.trans_lt right⟩⟩
  have same := original.eqOn_inter_of_eq_at reference positive
    ⟨before, durationNonnegative.trans_lt after⟩
    ⟨left, durationNonnegative.trans_lt right⟩ initial.symm
  refine ⟨terminal.symm.trans (same (inBoth _ ⟨durationNonnegative, le_rfl⟩)).symm, ?_⟩
  intro t time i j k l ω ω' first second
  have germ : Γ =ᶠ[𝓝 t] Δ := by
    filter_upwards [(isOpen_Ioo.inter isOpen_Ioo).mem_nhds (inBoth t time)] with s hs
    exact same hs
  exact unique (first.congr_of_eventuallyEq germ.symm) (second.congr_of_eventuallyEq germ.symm)

end Boltzmann.HardSphere
