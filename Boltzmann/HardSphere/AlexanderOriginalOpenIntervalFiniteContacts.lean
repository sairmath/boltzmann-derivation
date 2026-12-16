module

public import Boltzmann.HardSphere.AlexanderOriginalOpenIntervalLeftAffine
public import Boltzmann.HardSphere.BFKRealTimeCollisionBound

/-!
# Finite actual contacts in a closed local original window

On a closed real window contained in the local source interval, the
literal geometric contact-time carrier is exactly the existing actual
original collision-time carrier. Both orientations of every distinct
physical pair are retained, and a simultaneous collection of disjoint
contacts remains an actual event time.

The geometric carrier is closed: it is a finite union over the actual
labels of contact equalities along the true positions, continuous on this
same closed window. It is therefore compact. The already derived genuine
left and right contact-free gaps isolate every one of its members, so
compactness gives finiteness.

No globally original extension, no-simultaneity, finite collision count,
discreteness certificate or caller-supplied free gap is used. The imports
provide the existing real-time event carrier; the global BFK or suffix
finiteness theorems are not used. Closed endpoints are retained, and no
ordering of the window endpoints is required for an empty window.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open scoped Topology

/-- On the actual closed window, source contact laws identify precisely
the existing original collision carrier with geometric contact of some
distinct pair. No pair-uniqueness or event-count surrogate is introduced. -/
theorem OriginalHardSphereTrajectoryOnOpenInterval.realTimeOriginalCollisionTimes_inter_Icc_eq_contactTimes
    {d N : ℕ} {ε a b l r : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (hε : 0 < ε) (window : Icc l r ⊆ Ioo a b) :
    realTimeOriginalCollisionTimes ε Γ ∩ Icc l r =
      {s : ℝ | s ∈ Icc l r ∧ ∃ i j : Fin N,
        i ≠ j ∧ dist (Γ s i).1 (Γ s j).1 = ε} := by
  ext s
  constructor
  · rintro ⟨⟨i, j, ω, collision⟩, hs⟩
    exact ⟨hs, i, j, collision.distinct, contactAtNormal_dist hε.le collision.contact⟩
  · rintro ⟨hs, i, j, distinct, contact⟩
    obtain ⟨ω, collision⟩ :=
      (original.exists_collisionAtPair_iff_dist_eq hε (window hs) distinct).mpr contact
    exact ⟨⟨i, j, ω, collision⟩, hs⟩

/-- A closed window strictly inside the local source interval has only
finitely many actual geometric contact times. Local original laws supply
both one-sided gaps and the necessary position continuity. Distinct
pairs and all closed-window endpoints are explicit in the carrier. -/
theorem OriginalHardSphereTrajectoryOnOpenInterval.finite_geometricContactTimes_on_Icc
    {d N : ℕ} {ε a b l r : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (hε : 0 < ε) (window : Icc l r ⊆ Ioo a b) :
    {s : ℝ | s ∈ Icc l r ∧ ∃ i j : Fin N,
      i ≠ j ∧ dist (Γ s i).1 (Γ s j).1 = ε}.Finite := by
  let S : Set ℝ := {s | s ∈ Icc l r ∧ ∃ i j : Fin N,
    i ≠ j ∧ dist (Γ s i).1 (Γ s j).1 = ε}
  have pairClosed (i j : Fin N) :
      IsClosed {s : ℝ | s ∈ Icc l r ∧ dist (Γ s i).1 (Γ s j).1 = ε} := by
    apply isClosed_Icc.isClosed_eq
    · intro s hs
      have continuous : ContinuousAt (fun u : ℝ => dist (Γ u i).1 (Γ u j).1) s :=
        (original.positionContinuous i s (window hs)).dist
          (original.positionContinuous j s (window hs))
      exact continuous.continuousWithinAt
    · exact continuousOn_const
  have closed : IsClosed S := by
    have carrier : S = ⋃ i : Fin N, ⋃ j : Fin N, ⋃ (_distinct : i ≠ j),
        {s : ℝ | s ∈ Icc l r ∧ dist (Γ s i).1 (Γ s j).1 = ε} := by
      ext s
      simp only [S, mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ⟨hs, i, j, distinct, contact⟩
        exact ⟨i, j, distinct, hs, contact⟩
      · rintro ⟨i, j, distinct, hs, contact⟩
        exact ⟨hs, i, j, distinct, contact⟩
    rw [carrier]
    apply isClosed_iUnion_of_finite
    intro i
    apply isClosed_iUnion_of_finite
    intro j
    apply isClosed_iUnion_of_finite
    intro _distinct
    exact pairClosed i j
  have compact : IsCompact S :=
    (isCompact_Icc : IsCompact (Icc l r)).of_isClosed_subset closed
      (fun _ hs => hs.1)
  have discrete : IsDiscrete S := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro t ht
    have interior : t ∈ Ioo a b := window ht.1
    obtain ⟨left, _leftInside, leftBefore, leftGap⟩ :=
      original.exists_contactFree_left_interval hε interior
    obtain ⟨right, rightAfter, _rightInside, rightGap⟩ :=
      original.exists_contactFree_right_interval hε interior
    refine ⟨Ioo left right, isOpen_Ioo, ?_⟩
    ext s
    constructor
    · rintro ⟨hs, contactTime⟩
      apply mem_singleton_iff.mpr
      rcases lt_trichotomy s t with earlier | equal | later
      · obtain ⟨_inWindow, i, j, _distinct, contact⟩ := contactTime
        exact False.elim (leftGap s ⟨hs.1.le, earlier⟩ i j contact)
      · exact equal
      · obtain ⟨_inWindow, i, j, _distinct, contact⟩ := contactTime
        exact False.elim (rightGap s ⟨later, hs.2.le⟩ i j contact)
    · intro same
      have equal : s = t := mem_singleton_iff.mp same
      subst s
      exact ⟨⟨leftBefore, rightAfter⟩, ht⟩
  exact compact.finite discrete

/-- The existing actual original collision-time carrier is finite on
the same closed window. This is a source theorem without an additional
regularity, no-simultaneity or global-extension premise. -/
theorem OriginalHardSphereTrajectoryOnOpenInterval.finite_realTimeOriginalCollisionTimes_inter_Icc
    {d N : ℕ} {ε a b l r : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (hε : 0 < ε) (window : Icc l r ⊆ Ioo a b) :
    (realTimeOriginalCollisionTimes ε Γ ∩ Icc l r).Finite := by
  rw [original.realTimeOriginalCollisionTimes_inter_Icc_eq_contactTimes hε window]
  exact original.finite_geometricContactTimes_on_Icc hε window

end Boltzmann.HardSphere
