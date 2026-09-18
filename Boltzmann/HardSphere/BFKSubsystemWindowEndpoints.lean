import Boltzmann.HardSphere.BFKSubsystemWindow
import Boltzmann.HardSphere.BFKSubsystemWindowRealization

/-!
# Endpoint accounting and the regular-parent window consumer

Every endpoint convention counts its literal event carrier. Degenerate
closed windows retain their single time, while the other three are empty.
The regular-parent version permits optional collisions and overlap events;
only the parent, never the restriction, is assumed regular on a horizon.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open scoped NNReal

/-- Empty and singleton particle subsets have an actually EMPTY event
type, not just a vanishing natural cardinality. -/
theorem subsystemWindowEvent_isEmpty_of_card_le_one {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} (S : Finset (Fin N)) (W : Set ℝ≥0) (small : S.card ≤ 1) :
    IsEmpty (SubsystemWindowEvent ε γ S W) := by
  refine ⟨fun event => ?_⟩
  have member := ((subsystemEventTimeEquiv ε γ S W) event).2
  change event.1.1 ∈ subsystemCollisionTimes ε γ S W at member
  rw [subsystemCollisionTimes_eq_empty_of_card_le_one S W small] at member
  exact member

/-- For an admissible parent, the exact internal carrier can also be read
using the original signless collision predicate. Both physical labels are
kept; equality of cardinalities does not identify the carriers. -/
theorem subsystemCollisionTimes_original_iff {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} (admissible : AdmissibleTrajectory ε γ)
    (S : Finset (Fin N)) (W : Set ℝ≥0) (t : ℝ≥0) :
    t ∈ subsystemCollisionTimes ε γ S W ↔ t ∈ W ∧
      ∃ (i j : Fin S.card) (ω : Boltzmann.Velocity d),
        OriginalCollisionAtPair ε γ t (subsystemLabel S i) (subsystemLabel S j) ω := by
  constructor
  · rintro ⟨inside, i, j, ω, collision⟩
    exact ⟨inside, i, j, ω, collision.precollisional.1, collision.precollisional.2.1,
      collision.discontinuities.first, collision.discontinuities.second, collision.outgoing⟩
  · rintro ⟨inside, i, j, ω, original⟩
    obtain ⟨a, b, normal, collision⟩ :=
      admissible.collisionLaw ⟨subsystemLabel S i, original.firstDiscontinuous⟩
    have first := (collision.discontinuities.only (subsystemLabel S i)).mp original.firstDiscontinuous
    have second := (collision.discontinuities.only (subsystemLabel S j)).mp original.secondDiscontinuous
    rcases first with first | first <;> rcases second with second | second
    · exact False.elim (original.distinct (first.trans second.symm))
    · exact ⟨inside, i, j, normal, by simpa only [first, second] using collision⟩
    · exact ⟨inside, j, i, normal, by simpa only [first, second] using collision⟩
    · exact False.elim (original.distinct (first.trans second.symm))

/-- A zero-length closed window retains its endpoint, including time zero.
All other endpoint conventions give the empty window. -/
theorem bfkWindow_equal_endpoints (kind : BFKWindowKind) (a : ℝ≥0) :
    bfkWindow kind a a = match kind with
      | .closed => {a}
      | _ => ∅ := by
  cases kind <;> simp [bfkWindow]

/-- Removing time endpoints removes precisely those real internal events. -/
theorem subsystemCollisionTimes_diff {d N : ℕ} (ε : ℝ) (γ : RawTrajectory d N)
    (S : Finset (Fin N)) (W A : Set ℝ≥0) :
    subsystemCollisionTimes ε γ S (W \ A) = subsystemCollisionTimes ε γ S W \ A := by
  ext t
  simp only [subsystemCollisionTimes, Set.mem_setOf_eq, Set.mem_sdiff]
  tauto

/-- A half-open window excludes exactly its upper endpoint collision. -/
theorem subsystemCollisionTimes_Ico {d N : ℕ} (ε : ℝ) (γ : RawTrajectory d N)
    (S : Finset (Fin N)) (a b : ℝ≥0) :
    subsystemCollisionTimes ε γ S (Ico a b) = subsystemCollisionTimes ε γ S (Icc a b) \ {b} := by
  have windows : Ico a b = Icc a b \ {b} := by
    ext t
    simp only [Set.mem_Ico, Set.mem_sdiff, Set.mem_Icc, Set.mem_singleton_iff]
    constructor
    · intro h
      exact ⟨⟨h.1, h.2.le⟩, ne_of_lt h.2⟩
    · intro h
      exact ⟨h.1.1, lt_of_le_of_ne h.1.2 h.2⟩
  rw [windows, subsystemCollisionTimes_diff]

/-- A half-open window excludes exactly its lower endpoint collision. -/
theorem subsystemCollisionTimes_Ioc {d N : ℕ} (ε : ℝ) (γ : RawTrajectory d N)
    (S : Finset (Fin N)) (a b : ℝ≥0) :
    subsystemCollisionTimes ε γ S (Ioc a b) = subsystemCollisionTimes ε γ S (Icc a b) \ {a} := by
  have windows : Ioc a b = Icc a b \ {a} := by
    ext t
    simp only [Set.mem_Ioc, Set.mem_sdiff, Set.mem_Icc, Set.mem_singleton_iff]
    constructor
    · intro h
      exact ⟨⟨h.1.le, h.2⟩, ne_of_gt h.1⟩
    · intro h
      exact ⟨lt_of_le_of_ne h.1.1 (Ne.symm h.2), h.1.2⟩
  rw [windows, subsystemCollisionTimes_diff]

/-- An open window excludes exactly BOTH endpoint collisions, without
changing or renaming any interior event. -/
theorem subsystemCollisionTimes_Ioo {d N : ℕ} (ε : ℝ) (γ : RawTrajectory d N)
    (S : Finset (Fin N)) (a b : ℝ≥0) :
    subsystemCollisionTimes ε γ S (Ioo a b) = subsystemCollisionTimes ε γ S (Icc a b) \ {a, b} := by
  have windows : Ioo a b = Icc a b \ {a, b} := by
    ext t
    simp only [Set.mem_Ioo, Set.mem_sdiff, Set.mem_Icc, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or]
    constructor
    · intro h
      exact ⟨⟨h.1.le, h.2.le⟩, ne_of_gt h.1, ne_of_lt h.2⟩
    · intro h
      exact ⟨lt_of_le_of_ne h.1.1 (Ne.symm h.2.1), lt_of_le_of_ne h.1.2 h.2.2⟩
  rw [windows, subsystemCollisionTimes_diff]

/-- Regular-parent consumer, also applicable to physical modified dynamics
with optional reflections. Parent regularity is explicit; a restricted
certificate, restricted admissibility and the desired bound are all absent
from the hypotheses. Endpoint isolation is only within the chosen window. -/
theorem RegularTrajectoryOn.subsystemWindow_bfk {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} {T : ℝ≥0} (regular : RegularTrajectoryOn ε γ T)
    (_dimension : 2 ≤ d) (positive : 0 < ε) (free : FreeFlightTrajectory ε γ)
    (S : Finset (Fin N)) (W : Set ℝ≥0) (connected : OrdConnected W)
    (bounded : W ⊆ Iic T) (isolated : NoCrossBoundaryCollisions ε γ S W) :
    (subsystemCollisionTimes ε γ S W).Finite ∧
      ((subsystemCollisionTimes ε γ S W).ncard : ℝ) ≤ bFKCollisionBound S.card ∧
      Finite (SubsystemWindowEvent ε γ S W) ∧
      (Nat.card (SubsystemWindowEvent ε γ S W) : ℝ) ≤ bFKCollisionBound S.card := by
  have finite : (subsystemCollisionTimes ε γ S W).Finite :=
    regular.collisionTimesFinite.subset (by
      rintro t ⟨inside, i, j, ω, collision⟩
      exact ⟨⟨subsystemLabel S i, subsystemLabel S j, ω, collision⟩, bounded inside⟩)
  exact ⟨finite, subsystemCollisionCount_le_bFKCollisionBound positive regular.admissible free
    S W connected isolated finite, subsystemWindowEvent_finite_and_card_le positive
    regular.admissible free S W connected isolated finite⟩

end Boltzmann.HardSphere
