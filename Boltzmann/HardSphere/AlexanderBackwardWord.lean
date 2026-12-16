module

public import Boltzmann.HardSphere.AlexanderBackwardCollision

/-!
# Actual backward collision words and physical initial-state decoding

The finite word contains canonical representatives of unordered particle
pairs, in reverse chronological order. Its realization predicate retains
the actual collision times, oriented normals and open free-flight gaps.
Only collisions STRICTLY BEFORE the incoming observation are reflected.
A collision at time zero is retained whenever the observation is later.

The decoder itself reads only the word, the actual observation clock and
the endpoint phase. Correctness is proved from literal trajectory laws,
not assumed through an inverse certificate or inferred from cardinalities.
Existence of these words from finite physical collision carriers is a
separate constructive lemma, not an extra final-flow hypothesis.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open scoped NNReal Topology

/-- One canonical representative for each distinct unordered particle
pair. The smaller label fixes the normal orientation used by the decoder. -/
abbrev AlexanderBackwardPair (N : ℕ) :=
  {p : Fin N × Fin N // p.1 < p.2}

/-- The actual one-event reverse calculation, keeping a real observation
clock. Values on nonphysical inputs are not asserted to be trajectories. -/
def alexanderBackwardCollisionStep {d N : ℕ} (ε : ℝ)
    (p : AlexanderBackwardPair N)
    (state : ℝ × Boltzmann.Configuration d N) :
    ℝ × Boltzmann.Configuration d N :=
  let R := reverseConfigurationVelocities state.2
  let τ := oneCollisionTime ε p.1.1 p.1.2 R
  (state.1 - τ,
    configurationCollisionUpdate (configurationFreeTransport (-τ) state.2)
      p.1.1 p.1.2 (oneCollisionNormal ε p.1.1 p.1.2 R))

/-- Decode all genuine reverse-ordered events, then undo the initial free
flight. There is no search over real times or chosen initial states. -/
def alexanderBackwardWordInitial {d N : ℕ} (ε : ℝ)
    (word : List (AlexanderBackwardPair N))
    (state : ℝ × Boltzmann.Configuration d N) : Boltzmann.Configuration d N :=
  let final := word.foldl (fun current p => alexanderBackwardCollisionStep ε p current) state
  configurationFreeTransport (-final.1) final.2

/-- A word records exactly the actual collisions strictly before the
incoming observation. Event-free gaps and their real endpoints are explicit. -/
inductive ActualBackwardCollisionWord {d N : ℕ} (ε : ℝ) (γ : RawTrajectory d N) :
    ℝ≥0 → List (AlexanderBackwardPair N) → Prop
  | nil {T : ℝ≥0} (none : ∀ t < T, ¬ CollisionAt ε γ t) :
      ActualBackwardCollisionWord ε γ T []
  | cons {T a : ℝ≥0} {word : List (AlexanderBackwardPair N)}
      (p : AlexanderBackwardPair N) (ω : Boltzmann.Velocity d)
      (gap : CollisionFreeInterval ε γ a T)
      (collision : CollisionAtPair ε γ a p.1.1 p.1.2 ω)
      (earlier : ActualBackwardCollisionWord ε γ a word) :
      ActualBackwardCollisionWord ε γ T (p :: word)

/-- The raw decoder recovers the genuine previous clock and incoming
phase, including when that collision clock is zero. -/
theorem alexanderBackwardCollisionStep_eq_actual
    {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N}
    (hε : 0 < ε) (admissible : AdmissibleTrajectory ε γ)
    (flight : FreeFlightTrajectory ε γ)
    {a T : ℝ≥0} (gap : CollisionFreeInterval ε γ a T)
    (p : AlexanderBackwardPair N) {ω : Boltzmann.Velocity d}
    (collision : CollisionAtPair ε γ a p.1.1 p.1.2 ω) :
    alexanderBackwardCollisionStep ε p ((T : ℝ), γ T) = ((a : ℝ), γ a) := by
  obtain ⟨time, normal, phase⟩ := collisionAtPair_backward_data hε admissible flight gap collision
  apply Prod.ext
  · change (T : ℝ) - oneCollisionTime ε p.1.1 p.1.2
        (reverseConfigurationVelocities (γ T)) = (a : ℝ)
    rw [time]
    ring
  · change configurationCollisionUpdate
        (configurationFreeTransport (-oneCollisionTime ε p.1.1 p.1.2
          (reverseConfigurationVelocities (γ T))) (γ T)) p.1.1 p.1.2
        (oneCollisionNormal ε p.1.1 p.1.2 (reverseConfigurationVelocities (γ T))) = γ a
    rw [normal]
    exact phase

/-- An initial interval without actual collisions is recovered by one
backward free flight. A possible collision AT the observation is incoming
and hence does not change this identity. -/
theorem backwardFreeTransport_eq_initial_of_noCollision
    {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N}
    (admissible : AdmissibleTrajectory ε γ) (flight : FreeFlightTrajectory ε γ)
    (T : ℝ≥0) (none : ∀ t < T, ¬ CollisionAt ε γ t) :
    configurationFreeTransport (-(T : ℝ)) (γ T) = γ 0 := by
  by_cases zero : T = 0
  · subst T
    simp only [NNReal.coe_zero, neg_zero]
    funext i
    exact Boltzmann.Kinetic.freeTransport_zero (γ 0 i)
  have positive : 0 < T := pos_iff_ne_zero.mpr zero
  have gap : CollisionFreeInterval ε γ 0 T := by
    refine ⟨positive, Set.disjoint_left.mpr ?_⟩
    intro t inside collision
    exact none t inside.2 collision
  have positions := BFK.rawPositionVector_gap_flight admissible flight gap
  funext i
  have continuity : VelocityContinuousAt γ i 0 := by
    by_contra discontinuous
    exact none 0 positive (admissible.collisionLaw ⟨i, discontinuous⟩)
  have velocity := tendsto_nhds_unique
    (BFK.hasOutgoingVelocityAt_next_gap admissible flight gap i)
    continuity.continuousWithinAt
  have position := congrArg (fun x : BFK.Configuration N d => x i) positions
  change (γ T i).1 = (γ 0 i).1 + ((T : ℝ) - (0 : ℝ)) • (γ T i).2 at position
  change (γ T i).2 = (γ 0 i).2 at velocity
  apply Prod.ext
  · change (γ T i).1 + (-(T : ℝ)) • (γ T i).2 = (γ 0 i).1
    rw [position]
    module
  · exact velocity

/-- The exact actual word and endpoint recover the initial configuration.
No exceptional-set membership, nonoverlap or governing-rule premise occurs. -/
theorem ActualBackwardCollisionWord.decode_initial
    {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N}
    (hε : 0 < ε) (admissible : AdmissibleTrajectory ε γ)
    (flight : FreeFlightTrajectory ε γ)
    {T : ℝ≥0} {word : List (AlexanderBackwardPair N)}
    (actual : ActualBackwardCollisionWord ε γ T word) :
    alexanderBackwardWordInitial ε word ((T : ℝ), γ T) = γ 0 := by
  induction actual with
  | nil none =>
      exact backwardFreeTransport_eq_initial_of_noCollision admissible flight _ none
  | cons p ω gap collision _earlier ih =>
      change alexanderBackwardWordInitial ε _
        (alexanderBackwardCollisionStep ε p (_, _)) = _
      rw [alexanderBackwardCollisionStep_eq_actual hε admissible flight gap p collision]
      exact ih

end Boltzmann.HardSphere
