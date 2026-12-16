module

public import Boltzmann.HardSphere.AlexanderOriginalLocalIntervalTransition
public import Mathlib.Topology.UnitInterval

/-!
# Finite continuation along an actual compact original interval

Every time in the displayed compact interval has a constructed physical
matching transition. A finite monotone subdivision of its genuine open
time cover gives a finite composition of actual partial homeomorphisms.
The local original witnesses are glued by derived incoming uniqueness.
The resulting open source contains the actual initial quotient value and
the map takes that value to the actual terminal quotient value.

The proof uses a nonempty finite prefix, including repeated subdivision
times when needed. It does not postulate a globally realized identity
map, exclude an initial collision, or extend the given path beyond its
own open source interval. No local transition certificate is an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set Topology

/-- On any actual compact interior interval, literal original laws
construct an open partial homeomorphism with physical witnesses at every
nearby source point and the exact given orbit as its base value. -/
theorem OriginalHardSphereTrajectoryOnOpenInterval.exists_finite_interval_transition
    {d N : ℕ} {ε a b A B : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (hε : 0 < ε) (hA : A ∈ Ioo a b) (hB : B ∈ Ioo a b) (ordered : A ≤ B) :
    ∃ e : OpenPartialHomeomorph (AlexanderCollisionQuotient d N ε hε)
      (AlexanderCollisionQuotient d N ε hε),
      OriginalIntervalTransition hε A B e ∧
      AlexanderSmoothPartialTransition hε e ∧
      original.alexanderCollisionQuotientTrajectory hε ⟨A, hA⟩ ∈ e.source ∧
      e (original.alexanderCollisionQuotientTrajectory hε ⟨A, hA⟩) =
        original.alexanderCollisionQuotientTrajectory hε ⟨B, hB⟩ := by
  classical
  let lift : Icc A B → Ioo a b :=
    fun t => ⟨t.1, hA.1.trans_le t.property.1, t.property.2.trans_lt hB.2⟩
  have localData (c : Icc A B) := original.exists_local_interval_transition hε (lift c)
  choose ρ positive blocks using localData
  let cover : Icc A B → Set (Icc A B) :=
    fun c => {t | t.1 - c.1 ∈ Ioo (-ρ c) (ρ c)}
  have openCover (c : Icc A B) : IsOpen (cover c) :=
    isOpen_Ioo.preimage (continuous_subtype_val.sub continuous_const)
  have covers : univ ⊆ ⋃ c, cover c := by
    intro c _member
    apply mem_iUnion.mpr
    refine ⟨c, ?_⟩
    change c.1 - c.1 ∈ Ioo (-ρ c) (ρ c)
    rw [sub_self]
    exact ⟨neg_neg_of_pos (positive c), positive c⟩
  obtain ⟨times, starts, monotone, ⟨m, terminal⟩, subordinate⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc ordered openCover covers
  have step (n : ℕ) :
      ∃ e : OpenPartialHomeomorph (AlexanderCollisionQuotient d N ε hε)
        (AlexanderCollisionQuotient d N ε hε),
        OriginalIntervalTransition hε (times n).1 (times (n + 1)).1 e ∧
        AlexanderSmoothPartialTransition hε e ∧
        original.alexanderCollisionQuotientTrajectory hε (lift (times n)) ∈ e.source ∧
        e (original.alexanderCollisionQuotientTrajectory hε (lift (times n))) =
          original.alexanderCollisionQuotientTrajectory hε (lift (times (n + 1))) := by
    obtain ⟨c, contained⟩ := subordinate n
    have order := monotone (Nat.le_succ n)
    exact blocks c (lift (times n)) (lift (times (n + 1)))
      (contained ⟨le_rfl, order⟩) (contained ⟨order, le_rfl⟩)
  choose maps physical smooth sources values using step
  have startLift : lift (times 0) = ⟨A, hA⟩ := Subtype.ext starts
  have finitePrefix (n : ℕ) :
      ∃ e : OpenPartialHomeomorph (AlexanderCollisionQuotient d N ε hε)
        (AlexanderCollisionQuotient d N ε hε),
        OriginalIntervalTransition hε A (times (n + 1)).1 e ∧
        AlexanderSmoothPartialTransition hε e ∧
        original.alexanderCollisionQuotientTrajectory hε ⟨A, hA⟩ ∈ e.source ∧
        e (original.alexanderCollisionQuotientTrajectory hε ⟨A, hA⟩) =
          original.alexanderCollisionQuotientTrajectory hε (lift (times (n + 1))) := by
    induction n with
    | zero =>
      refine ⟨maps 0, ?_, smooth 0, ?_, ?_⟩
      · simpa only [starts] using physical 0
      · simpa only [startLift] using sources 0
      · simpa only [startLift] using values 0
    | succ n ih =>
      obtain ⟨e, originalWitness, smoothWitness, source, value⟩ := ih
      refine ⟨e.trans (maps (n + 1)),
        originalWitness.trans (physical (n + 1)) (times (n + 1)).property.1
          (monotone (Nat.le_succ (n + 1))),
        smoothWitness.trans (smooth (n + 1)), ?_, ?_⟩
      · change original.alexanderCollisionQuotientTrajectory hε ⟨A, hA⟩ ∈ e.source ∧
          e (original.alexanderCollisionQuotientTrajectory hε ⟨A, hA⟩) ∈ (maps (n + 1)).source
        refine ⟨source, ?_⟩
        rw [value]
        exact sources (n + 1)
      · change maps (n + 1) (e (original.alexanderCollisionQuotientTrajectory hε ⟨A, hA⟩)) = _
        rw [value]
        exact values (n + 1)
  obtain ⟨e, witness, smoothWitness, source, value⟩ := finitePrefix m
  have endTime : (times (m + 1)).1 = B := terminal (m + 1) (Nat.le_succ m)
  have endLift : lift (times (m + 1)) = ⟨B, hB⟩ := Subtype.ext endTime
  refine ⟨e, ?_, smoothWitness, source, ?_⟩
  · simpa only [endTime] using witness
  · simpa only [endLift] using value

end Boltzmann.HardSphere
