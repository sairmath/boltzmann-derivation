module

public import Boltzmann.HardSphere.AlexanderTruncatedCollisionWord
public import Boltzmann.HardSphere.AlexanderPrefixZeroLayerObstruction

/-!
# Collision words are determined by the actual incoming history

Equal closed histories have equal collision germs strictly before their
terminal time. The terminal collision is not counted: its outgoing germ is
not part of the incoming history. Events at zero are retained when the
observation time is positive. Ordered normals and real event times are
preserved under transport; pair orientation is canonical only in the word.

The equivalence below maps literal word positions to actual collision times
and preserves their physical unordered pair. It is constructed event by
event, not inferred from an equality of cardinalities.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Classical

namespace Boltzmann.HardSphere

open Filter Set
open scoped NNReal Topology

/-- A genuine collision, including its oriented normal and outgoing law,
is invariant under equality of the full trajectory germ. -/
theorem CollisionAtPair.congr_of_eventuallyEq {d N : ℕ} {ε : ℝ}
    {γ δ : RawTrajectory d N} {t : ℝ≥0} {i j : Fin N} {ω : Boltzmann.Velocity d}
    (collision : CollisionAtPair ε γ t i j ω) (same : δ =ᶠ[𝓝 t] γ) :
    CollisionAtPair ε δ t i j ω := by
  have value := same.eq_of_nhds
  have continuity (k : Fin N) : VelocityContinuousAt δ k t ↔ VelocityContinuousAt γ k t := by
    have velocities : trajectoryVelocity δ k =ᶠ[𝓝 t] trajectoryVelocity γ k := by
      filter_upwards [same] with s hs
      exact congrArg (fun Z : Boltzmann.Configuration d N => Boltzmann.velocity (Z k)) hs
    exact ⟨fun h => h.congr_of_eventuallyEq velocities.symm,
      fun h => h.congr_of_eventuallyEq velocities⟩
  refine ⟨?_, ⟨collision.discontinuities.distinct, ?_, ?_, ?_⟩, ?_⟩
  · simpa only [PrecollisionalAt, value] using collision.precollisional
  · exact fun h => collision.discontinuities.first ((continuity i).mp h)
  · exact fun h => collision.discontinuities.second ((continuity j).mp h)
  · intro k
    exact (not_congr (continuity k)).trans (collision.discontinuities.only k)
  · have pairs : (fun s => (δ s i, δ s j)) =ᶠ[𝓝[>] t] (fun s => (γ s i, γ s j)) := by
      filter_upwards [same.filter_mono nhdsWithin_le_nhds] with s hs
      exact congrArg (fun Z : Boltzmann.Configuration d N => (Z i, Z j)) hs
    have outgoing := (tendsto_congr' pairs).mpr collision.outgoing
    simpa only [HasOutgoingPhasePairAt, value] using outgoing

/-- The word's strict-prefix events and oriented physical witnesses depend
only on the supplied incoming history, not on a chosen future extension. -/
theorem ActualBackwardCollisionWord.of_prefixEquivalent
    {d N : ℕ} {ε : ℝ} {γ δ : RawTrajectory d N} {T : ℝ≥0}
    {word : List (AlexanderBackwardPair N)} (actual : ActualBackwardCollisionWord ε γ T word)
    (same : TrajectoryPrefixEquivalent T γ δ) : ActualBackwardCollisionWord ε δ T word := by
  induction actual with
  | nil none =>
      apply ActualBackwardCollisionWord.nil
      intro t before event
      obtain ⟨i, j, ω, collision⟩ := event
      exact none t before ⟨i, j, ω, collision.congr_of_eventuallyEq (same.eventuallyEq_of_lt before)⟩
  | @cons T a word p ω gap collision earlier ih =>
      have smaller : TrajectoryPrefixEquivalent a γ δ := by
        apply trajectoryPrefixEquivalent_iff.mpr
        intro s hs
        exact trajectoryPrefixEquivalent_iff.mp same s (hs.trans gap.1.le)
      refine .cons p ω ⟨gap.1, ?_⟩
        (collision.congr_of_eventuallyEq (same.eventuallyEq_of_lt gap.1).symm) (ih smaller)
      apply Set.disjoint_left.mpr
      intro s inside event
      obtain ⟨i, j, η, collision⟩ := event
      exact Set.disjoint_left.mp gap.2 inside
        ⟨i, j, η, collision.congr_of_eventuallyEq (same.eventuallyEq_of_lt inside.2)⟩

/-- Canonical chronological words are unique for the actual trajectory.
The proof compares real latest event times and the actual discontinuous pair. -/
theorem ActualBackwardCollisionWord.unique {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N}
    {T : ℝ≥0} {word other : List (AlexanderBackwardPair N)}
    (actual : ActualBackwardCollisionWord ε γ T word)
    (second : ActualBackwardCollisionWord ε γ T other) : word = other := by
  induction actual generalizing other with
  | nil none =>
      cases second with
      | nil => rfl
      | @cons T a word p ω gap collision earlier =>
          exact (none a gap.1 ⟨_, _, _, collision⟩).elim
  | @cons T a word p ω gap collision earlier ih =>
      cases second with
      | nil none => exact (none a gap.1 ⟨_, _, _, collision⟩).elim
      | @cons T b tail q η gap' collision' earlier' =>
          have equalTime : a = b := by
            apply le_antisymm
            · by_contra h
              exact Set.disjoint_left.mp gap'.2 ⟨lt_of_not_ge h, gap.1⟩ ⟨_, _, _, collision⟩
            · by_contra h
              exact Set.disjoint_left.mp gap.2 ⟨lt_of_not_ge h, gap'.1⟩ ⟨_, _, _, collision'⟩
          subst b
          have equalPair : p = q := by
            apply Subtype.ext
            rcases collision.eq_or_swap collision' with direct | reversed
            · exact Prod.ext direct.1 direct.2
            · have hp := p.2
              have hq := q.2
              rw [reversed.1, reversed.2] at hp
              exact (lt_asymm hp hq).elim
          rw [equalPair, ih earlier']

/-- Every event position is genuinely equivalent to one actual collision
strictly before the observation, with the same unordered physical pair. -/
theorem ActualBackwardCollisionWord.exists_eventEquiv {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} {T : ℝ≥0} {word : List (AlexanderBackwardPair N)}
    (actual : ActualBackwardCollisionWord ε γ T word) :
    ∃ e : AlexanderCollisionWordEdge word ≃ {t : ℝ≥0 // CollisionAt ε γ t ∧ t < T},
      ∀ k, ∃ (i j : Fin N) (ω : Boltzmann.Velocity d),
        (alexanderCollisionWordGraph word).endpoints k = s(i, j) ∧
          CollisionAtPair ε γ (e k).1 i j ω := by
  induction actual with
  | nil none =>
      have empty : IsEmpty {t : ℝ≥0 // CollisionAt ε γ t ∧ t < _} :=
        ⟨fun t => none t.1 t.2.2 t.2.1⟩
      letI := empty
      letI : IsEmpty (AlexanderCollisionWordEdge (N := N) []) := inferInstanceAs (IsEmpty Empty)
      exact ⟨Equiv.equivOfIsEmpty _ _, fun k => Empty.elim k⟩
  | @cons T a word p ω gap collision earlier ih =>
      obtain ⟨old, physical⟩ := ih
      let f : Option (AlexanderCollisionWordEdge word) →
          {t : ℝ≥0 // CollisionAt ε γ t ∧ t < T}
        | none => ⟨a, ⟨_, _, _, collision⟩, gap.1⟩
        | some k => ⟨(old k).1, (old k).2.1, (old k).2.2.trans gap.1⟩
      have injective : Function.Injective f := by
        intro x y eq
        have time := congrArg Subtype.val eq
        cases x with
        | none =>
            cases y with
            | none => rfl
            | some k => exact ((old k).2.2.ne time.symm).elim
        | some k =>
            cases y with
            | none => exact ((old k).2.2.ne time).elim
            | some l => exact congrArg some (old.injective (Subtype.ext time))
      have surjective : Function.Surjective f := by
        intro t
        by_cases equalTime : t.1 = a
        · exact ⟨none, Subtype.ext equalTime.symm⟩
        · have before : t.1 < a := by
            apply lt_of_le_of_ne _ equalTime
            by_contra h
            exact Set.disjoint_left.mp gap.2 ⟨lt_of_not_ge h, t.2.2⟩ t.2.1
          let prior : {t : ℝ≥0 // CollisionAt ε γ t ∧ t < a} := ⟨t.1, t.2.1, before⟩
          refine ⟨some (old.symm prior), Subtype.ext ?_⟩
          change (old (old.symm prior)).1 = t.1
          exact congrArg Subtype.val (old.apply_symm_apply prior)
      refine ⟨Equiv.ofBijective f ⟨injective, surjective⟩, ?_⟩
      intro k
      cases k with
      | none => exact ⟨p.1.1, p.1.2, ω, rfl, collision⟩
      | some k => exact physical k

end Boltzmann.HardSphere
