module

public import Boltzmann.HardSphere.AlexanderMatchingOpenEmbedding
public import Boltzmann.HardSphere.AlexanderOriginalOpenIntervalCenteredComparison

/-!
# Actual matching comparison across two center charts

Equality in the genuine collision quotient first recovers the literal
incoming center phases. The independently constructed free endcaps put
both complete matching windows inside actual local original intervals.
After translating their physical clocks to the same center, local
two-sided uniqueness compares every common observation time.

For unequal radii, the smaller window's initial anchor is therefore the
larger candidate at the exact elapsed time between anchors. Since that
anchor is strictly contact-free, this observation is not any selected
root of the larger window. No order or distinctness of internal roots,
smooth transition, inverse formula or new trajectory certificate is
assumed. This module proves actual phase identities before any smooth
coordinate argument.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set

/-- Genuine equality of two matching center quotient values recovers
their full incoming phases, even for different matchings and radii. -/
theorem matchingCenteredQuotientEvaluation_eq_implies_centerPhase
    {d N m n : ℕ} {ε δ η : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hη : 0 < η)
    (M : CollisionLabelMatching N m) (L : CollisionLabelMatching N n)
    (W : matchingChronologyDomain (d := d) ε (2 * δ) M)
    (V : matchingChronologyDomain (d := d) ε (2 * η) L)
    (same : matchingCenteredQuotientEvaluation hε hδ M W =
      matchingCenteredQuotientEvaluation hε hη L V) :
    matchingRealCandidate ε M W.1 δ = matchingRealCandidate ε L V.1 η := by
  have ordinary : matchingOrdinaryConfigurationAt M W ⟨δ, hδ.le, by linarith⟩ =
      matchingOrdinaryConfigurationAt L V ⟨η, hη.le, by linarith⟩ := by
    apply alexanderCollisionQuotientMk_injOn_strictIncoming hε
    · exact matchingChronologyDomain_allActiveContactsStrictIncoming W.property
        ⟨hδ.le, by linarith⟩
    · exact matchingChronologyDomain_allActiveContactsStrictIncoming V.property
        ⟨hη.le, by linarith⟩
    · exact same
  exact congrArg (fun z : AlexanderOrdinaryConfiguration d N ε => z.1.1) ordinary

/-- On the intersection of the two complete centered windows, equality
of center quotient values determines the same actual incoming path. The
two clocks are the literal translations `δ + t` and `η + t`. -/
theorem matchingRealCandidate_centered_eq_of_quotient_eq
    {d N m n : ℕ} {ε δ η t : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hη : 0 < η)
    (M : CollisionLabelMatching N m) (L : CollisionLabelMatching N n)
    (W : matchingChronologyDomain (d := d) ε (2 * δ) M)
    (V : matchingChronologyDomain (d := d) ε (2 * η) L)
    (same : matchingCenteredQuotientEvaluation hε hδ M W =
      matchingCenteredQuotientEvaluation hε hη L V)
    (firstTime : t ∈ Icc (-δ) δ) (secondTime : t ∈ Icc (-η) η) :
    matchingRealCandidate ε M W.1 (δ + t) =
      matchingRealCandidate ε L V.1 (η + t) := by
  obtain ⟨a, b, _left, _right, firstWindow, firstOriginal⟩ :=
    matchingRealCandidate_original_neighborhood_closedHorizon W.property
  obtain ⟨c, e, _left', _right', secondWindow, secondOriginal⟩ :=
    matchingRealCandidate_original_neighborhood_closedHorizon V.property
  have firstCenter := firstWindow (show δ ∈ Icc (0 : ℝ) (2 * δ) from
    ⟨hδ.le, by linarith⟩)
  have secondCenter := secondWindow (show η ∈ Icc (0 : ℝ) (2 * η) from
    ⟨hη.le, by linarith⟩)
  have firstObservation := firstWindow (show δ + t ∈ Icc (0 : ℝ) (2 * δ) by
    constructor <;> linarith only [firstTime.1, firstTime.2])
  have secondObservation := secondWindow (show η + t ∈ Icc (0 : ℝ) (2 * η) by
    constructor <;> linarith only [secondTime.1, secondTime.2])
  have common := matchingCenteredQuotientEvaluation_eq_implies_centerPhase hε hδ hη M L W V same
  apply (firstOriginal.translateTime δ).eq_at_of_eq_at
    (other := secondOriginal.translateTime η) (q := 0) hε
  · constructor <;> linarith only [firstCenter.1, firstCenter.2]
  · constructor <;> linarith only [secondCenter.1, secondCenter.2]
  · constructor <;> linarith only [firstObservation.1, firstObservation.2]
  · constructor <;> linarith only [secondObservation.1, secondObservation.2]
  · simpa only [add_zero] using common

/-- If the target radius is smaller, its actual initial anchor is the
source matching candidate at the exact nonnegative difference of radii.
Both matchings may have tied events; the centers may themselves collide. -/
theorem matchingRealCandidate_at_radius_sub_eq_anchor
    {d N m n : ℕ} {ε δ η : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hη : 0 < η)
    (M : CollisionLabelMatching N m) (L : CollisionLabelMatching N n)
    (W : matchingChronologyDomain (d := d) ε (2 * δ) M)
    (V : matchingChronologyDomain (d := d) ε (2 * η) L)
    (same : matchingCenteredQuotientEvaluation hε hδ M W =
      matchingCenteredQuotientEvaluation hε hη L V) (radius : η ≤ δ) :
    matchingRealCandidate ε M W.1 (δ - η) = V.1 := by
  have firstTime : -η ∈ Icc (-δ) δ := by
    constructor <;> linarith only [radius, hη, hδ]
  have secondTime : -η ∈ Icc (-η) η := ⟨le_rfl, by linarith⟩
  have comparison := matchingRealCandidate_centered_eq_of_quotient_eq hε hδ hη
    M L W V same firstTime secondTime
  simpa only [← sub_eq_add_neg, sub_self, matchingRealCandidate_initial V.property]
    using comparison

/-- The source candidate cannot have a selected contact exactly at the
smaller chart's initial anchor. Strict separation of the actual target
anchor proves the non-root condition needed for a fixed smooth sector. -/
theorem matchingSelectedRoot_ne_radius_sub_of_center_eq
    {d N m n : ℕ} {ε δ η : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hη : 0 < η)
    (M : CollisionLabelMatching N m) (L : CollisionLabelMatching N n)
    (W : matchingChronologyDomain (d := d) ε (2 * δ) M)
    (V : matchingChronologyDomain (d := d) ε (2 * η) L)
    (same : matchingCenteredQuotientEvaluation hε hδ M W =
      matchingCenteredQuotientEvaluation hε hη L V) (radius : η ≤ δ)
    (edge : Fin m) : δ - η ≠ oneCollisionTime ε (M.left edge) (M.right edge) W.1 := by
  intro atRoot
  have contact := (matchingChronologyDomain_selected_dist_eq_iff W.property edge).mpr atRoot
  have anchor := matchingRealCandidate_at_radius_sub_eq_anchor hε hδ hη M L W V same radius
  rw [anchor] at contact
  exact (ne_of_gt (matchingChronologyDomain_strictSeparation_initial V.property
    (M.left edge) (M.right edge) (M.left_ne_right edge))) contact

end Boltzmann.HardSphere
