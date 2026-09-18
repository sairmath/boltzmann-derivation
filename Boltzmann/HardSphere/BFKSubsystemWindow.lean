import Boltzmann.HardSphere.BFKSubsystemWindowExtraction
import Boltzmann.HardSphere.BFKOriginalLocalFiniteness

/-!
# The genuine BFK bound for an isolated particle subset in a time window

The finite-carrier kernel constructs its restricted physical path and
applies BFK with the ACTUAL subset cardinality. The original-trajectory
consumer derives local finiteness from physical laws. Neither a restricted
certificate nor a collision-count estimate is a premise. No Section 15
particle grouping, molecule counting or Proposition 15.2 is proved here.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open scoped NNReal

/-- The finite-carrier kernel counts real internal collisions, using a
constructed subsystem path rather than the parent's larger BFK constant.
Empty event sets, including empty and singleton particle subsets, need no
inhabitant of the finite-path certificate's auxiliary label fields. -/
theorem subsystemCollisionCount_le_bFKCollisionBound {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} (positive : 0 < ε)
    (admissible : AdmissibleTrajectory ε γ) (free : FreeFlightTrajectory ε γ)
    (S : Finset (Fin N)) (W : Set ℝ≥0) (connected : OrdConnected W)
    (isolated : NoCrossBoundaryCollisions ε γ S W)
    (finite : (subsystemCollisionTimes ε γ S W).Finite) :
    ((subsystemCollisionTimes ε γ S W).ncard : ℝ) ≤ bFKCollisionBound S.card := by
  by_cases nonempty : (subsystemCollisionTimes ε γ S W).Nonempty
  · obtain ⟨p, count, _realization⟩ :=
      exists_subsystemPhysicalPath admissible free S W connected isolated finite nonempty
    rw [← count]
    exact p.collisionCount_le_bFKCollisionBound positive
  · have empty := Set.not_nonempty_iff_eq_empty.mp nonempty
    rw [empty, Set.ncard_empty, Nat.cast_zero]
    exact bFKCollisionBound_nonneg S.card

/-- Counting the actual unordered time/pair carrier gives exactly the same
bound. Finiteness precedes `Nat.card`; an infinite carrier is not hidden by
the convention that its natural cardinality is zero. -/
theorem subsystemWindowEvent_finite_and_card_le {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} (positive : 0 < ε)
    (admissible : AdmissibleTrajectory ε γ) (free : FreeFlightTrajectory ε γ)
    (S : Finset (Fin N)) (W : Set ℝ≥0) (connected : OrdConnected W)
    (isolated : NoCrossBoundaryCollisions ε γ S W)
    (finite : (subsystemCollisionTimes ε γ S W).Finite) :
    Finite (SubsystemWindowEvent ε γ S W) ∧
      (Nat.card (SubsystemWindowEvent ε γ S W) : ℝ) ≤ bFKCollisionBound S.card := by
  letI := finite.to_subtype
  refine ⟨Finite.of_equiv _ (subsystemEventTimeEquiv ε γ S W).symm, ?_⟩
  rw [Nat.card_congr (subsystemEventTimeEquiv ε γ S W), Nat.card_coe_set_eq]
  exact subsystemCollisionCount_le_bFKCollisionBound positive admissible free S W
    connected isolated finite

/-- No boundary-crossing ORIGINAL collision in the selected window. This
uses the actual signless Definition 1.1 event predicate, not a count bound. -/
def OriginalNoCrossBoundaryCollisions {d N : ℕ} (ε : ℝ) (γ : RawTrajectory d N)
    (S : Finset (Fin N)) (W : Set ℝ≥0) : Prop :=
  ∀ t ∈ W, ∀ i j ω, OriginalCollisionAtPair ε γ t i j ω → (i ∈ S ↔ j ∈ S)

/-- Actual original physical trajectories give the subsystem BFK bound on
any bounded order-connected window. Local finiteness and admissibility of
the parent are derived. Dimension, diameter, unordered nonsimultaneity and
the EXACT window-isolation hypothesis remain explicit. -/
theorem OriginalHardSphereTrajectory.subsystemWindow_bfk {d N : ℕ} {ε : ℝ}
    {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (_dimension : 2 ≤ d)
    (positive : 0 < ε) (noSimultaneous : NoSimultaneousCollisions ε γ)
    (S : Finset (Fin N)) (W : Set ℝ≥0) (connected : OrdConnected W)
    (T : ℝ≥0) (bounded : W ⊆ Iic T)
    (isolated : OriginalNoCrossBoundaryCollisions ε γ S W) :
    (subsystemCollisionTimes ε γ S W).Finite ∧
      ((subsystemCollisionTimes ε γ S W).ncard : ℝ) ≤ bFKCollisionBound S.card ∧
      Finite (SubsystemWindowEvent ε γ S W) ∧
      (Nat.card (SubsystemWindowEvent ε γ S W) : ℝ) ≤ bFKCollisionBound S.card := by
  have admissible := original.admissible_of_noSimultaneous positive noSimultaneous
  have free : FreeFlightTrajectory ε γ := by
    intro i a b gap
    apply original.intervalFreeFlight i
    refine ⟨gap.1, gap.2.mono_right ?_⟩
    intro t collision
    exact (admissible.particleCollisionAt_iff_originalParticleCollisionAt i t).2 collision
  have forget {t : ℝ≥0} {i j : Fin N} {ω : Boltzmann.Velocity d}
      (collision : CollisionAtPair ε γ t i j ω) : OriginalCollisionAtPair ε γ t i j ω :=
    ⟨collision.precollisional.1, collision.precollisional.2.1,
      collision.discontinuities.first, collision.discontinuities.second, collision.outgoing⟩
  have finite : (subsystemCollisionTimes ε γ S W).Finite :=
    (original.finite_originalCollisionTimes_inter_Iic positive T).subset (by
      rintro t ⟨inside, i, j, ω, collision⟩
      exact ⟨⟨subsystemLabel S i, subsystemLabel S j, ω, forget collision⟩, bounded inside⟩)
  have noCross : NoCrossBoundaryCollisions ε γ S W :=
    fun t inside i j ω collision => isolated t inside i j ω (forget collision)
  exact ⟨finite, subsystemCollisionCount_le_bFKCollisionBound positive admissible free S W
    connected noCross finite, subsystemWindowEvent_finite_and_card_le positive admissible free S W
    connected noCross finite⟩

/-- All four endpoint conventions, without suppressing boundary events. -/
inductive BFKWindowKind
  | closed
  | open
  | closedOpen
  | openClosed

/-- The exact absolute-time window for a chosen endpoint convention. -/
def bfkWindow (kind : BFKWindowKind) (a b : ℝ≥0) : Set ℝ≥0 :=
  match kind with
  | .closed => Icc a b
  | .open => Ioo a b
  | .closedOpen => Ico a b
  | .openClosed => Ioc a b

/-- Each window is order connected, including degenerate or reversed bounds. -/
theorem bfkWindow_ordConnected (kind : BFKWindowKind) (a b : ℝ≥0) :
    OrdConnected (bfkWindow kind a b) := by
  cases kind <;> dsimp [bfkWindow] <;> infer_instance

/-- The upper endpoint bounds the exact selected window. -/
theorem bfkWindow_subset_Iic (kind : BFKWindowKind) (a b : ℝ≥0) :
    bfkWindow kind a b ⊆ Iic b := by
  cases kind <;> intro t member
  · exact member.2
  · exact member.2.le
  · exact member.2.le
  · exact member.2

/-- Uniform original-trajectory capstone for closed, open and both half-open
windows. The isolation premise has precisely the SAME endpoint convention;
no additional collision-free boundary neighborhood is required. -/
theorem OriginalHardSphereTrajectory.subsystemInterval_bfk {d N : ℕ} {ε : ℝ}
    {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (dimension : 2 ≤ d)
    (positive : 0 < ε) (noSimultaneous : NoSimultaneousCollisions ε γ)
    (S : Finset (Fin N)) (kind : BFKWindowKind) (a b : ℝ≥0)
    (isolated : OriginalNoCrossBoundaryCollisions ε γ S (bfkWindow kind a b)) :
    (subsystemCollisionTimes ε γ S (bfkWindow kind a b)).Finite ∧
      ((subsystemCollisionTimes ε γ S (bfkWindow kind a b)).ncard : ℝ) ≤ bFKCollisionBound S.card ∧
      Finite (SubsystemWindowEvent ε γ S (bfkWindow kind a b)) ∧
      (Nat.card (SubsystemWindowEvent ε γ S (bfkWindow kind a b)) : ℝ) ≤ bFKCollisionBound S.card :=
  original.subsystemWindow_bfk dimension positive noSimultaneous S _
    (bfkWindow_ordConnected kind a b) b (bfkWindow_subset_Iic kind a b) isolated

end Boltzmann.HardSphere
