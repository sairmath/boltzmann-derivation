module

public import Boltzmann.HardSphere.Section15ActualCollisionHistory
public import Boltzmann.HardSphere.ExtendedDynamics
public import Boltzmann.Molecule.Section15CollisionBounds

/-!
# The original G bound for an actual isolated collision history

Locked source: arXiv:2408.07818v3, Proposition 15.2, (15.6), footnote 17,
printed page 179, and Appendix A, printed pages 186--188.

The external BFK input below is stated independently of any molecule,
selected atom set, boundary partition or target G bound. It concerns a
literal finite-label subsystem of a supplied E-dynamics certificate on an
order-connected time window, assuming no collision couples that subsystem
to its complement on that window. It is POINTWISE, not an AE conclusion.
Its finite-collision conclusion and the original Appendix A bound remain
explicit external inputs; there is no inhabitant or added logical axiom.

The remaining construction uses real chronological windows between the
actual predecessor/successor event times. Eventwise equality with the
actual projected trajectory is proved before its collision count is used.
The final bound is a history theorem, not a declaration that the molecular
Proposition 15.2 is closed: the molecular bottom-edge injection and the
appropriate actual E-history realization remain separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15

open Boltzmann.Molecule Classical
open scoped NNReal

noncomputable section

/-- A literal retained subsystem has no collision with an omitted physical
particle anywhere in the specified time window. -/
def IsolatedSubsystemOn {d N K : ℕ} (epsilon : ℝ) (gamma : RawTrajectory d N)
    (embedding : Fin K ↪ Fin N) (window : Set ℝ≥0) : Prop :=
  ∀ time ∈ window, ∀ (first : Fin K) (other : Fin N) (normal : Velocity d),
    CollisionAtPair epsilon gamma time (embedding first) other normal →
      other ∈ Set.range embedding

/-- Explicit pointwise subinterval/subsystem version of the external BFK
input used in Proposition 15.2. This statement knows nothing about the
selected set or the desired molecule bound, and counts collisions of the
literal projected path. No instance of this proposition is postulated. -/
structure SubintervalSubsystemBFKInput : Prop where
  isolated_collision_bound : ∀ {d N K : ℕ} {epsilon : ℝ}
    {initial : Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (embedding : Fin K ↪ Fin N) (window : Set ℝ≥0),
    2 ≤ d → 0 < epsilon →
    window.OrdConnected →
    IsolatedSubsystemOn epsilon certificate.trajectory embedding window →
    (collisionTimes epsilon (subsystemTrajectory certificate.trajectory embedding) ∩
      window).Finite ∧
      ((collisionTimes epsilon (subsystemTrajectory certificate.trajectory embedding) ∩
        window).ncard : ℝ) ≤ extendedCollisionBound K

/-- A finite particle set is normalized only by an equivalence whose
inverse is followed by the actual original-label inclusion. -/
def particleSetEmbedding {N : ℕ} (particles : Finset (Fin N)) :
    Fin particles.card ↪ Fin N where
  toFun index := (particles.equivFin.symm index).1
  inj' _ _ equal := particles.equivFin.symm.injective (Subtype.ext equal)

/-- Every normalized subsystem index keeps a retained original label. -/
theorem particleSetEmbedding_mem {N : ℕ} (particles : Finset (Fin N))
    (index : Fin particles.card) : particleSetEmbedding particles index ∈ particles :=
  (particles.equivFin.symm index).2

/-- The range is exactly the given retained set, not a same-sized substitute. -/
theorem mem_range_particleSetEmbedding {N : ℕ} (particles : Finset (Fin N))
    (particle : Fin N) : particle ∈ Set.range (particleSetEmbedding particles) ↔
      particle ∈ particles := by
  constructor
  · rintro ⟨index, rfl⟩
    exact particleSetEmbedding_mem particles index
  · intro member
    refine ⟨particles.equivFin ⟨particle, member⟩, ?_⟩
    exact congrArg Subtype.val (particles.equivFin.symm_apply_apply ⟨particle, member⟩)

variable {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {horizon : ℝ≥0}

/-- The genuine time interval around one nonboundary occurrence: all earlier
boundary times lie strictly to its left, and all later boundary times lie
strictly to its right. The ambient closed horizon is retained. -/
def collisionGapWindow (boundaries : Finset (CollisionOccurrenceOn epsilon gamma horizon))
    (anchor : CollisionOccurrenceOn epsilon gamma horizon) : Set ℝ≥0 :=
  {time | time ≤ horizon ∧
    (∀ boundary ∈ boundaries, boundary < anchor → boundary.time < time) ∧
    (∀ boundary ∈ boundaries, anchor < boundary → time < boundary.time)}

/-- The constructed time set is an interval in the exact order-connected
sense, not an arbitrary set containing the desired event times. -/
theorem collisionGapWindow_ordConnected
    (boundaries : Finset (CollisionOccurrenceOn epsilon gamma horizon))
    (anchor : CollisionOccurrenceOn epsilon gamma horizon) :
    (collisionGapWindow boundaries anchor).OrdConnected := by
  refine ⟨?_⟩
  intro left leftMem right rightMem time between
  refine ⟨between.2.trans rightMem.1, ?_, ?_⟩
  · intro boundary boundaryMem before
    exact lt_of_lt_of_le (leftMem.2.1 boundary boundaryMem before) between.1
  · intro boundary boundaryMem after
    exact lt_of_le_of_lt between.2 (rightMem.2.2 boundary boundaryMem after)

/-- On actual occurrences, membership in the real time interval is exactly
membership in its chronological gap, retaining the original time. -/
theorem occurrence_mem_collisionGapWindow_iff
    (boundaries : Finset (CollisionOccurrenceOn epsilon gamma horizon))
    (anchor : CollisionOccurrenceOn epsilon gamma horizon)
    (anchorOutside : anchor ∉ boundaries)
    (event : CollisionOccurrenceOn epsilon gamma horizon) :
    event.time ∈ collisionGapWindow boundaries anchor ↔
      event ∉ boundaries ∧ gapIndex boundaries event = gapIndex boundaries anchor := by
  constructor
  · intro inWindow
    have outside : event ∉ boundaries := by
      intro member
      rcases lt_trichotomy event anchor with before | equal | after
      · exact (lt_irrefl event.time) (inWindow.2.1 event member before)
      · exact anchorOutside (equal ▸ member)
      · exact (lt_irrefl event.time) (inWindow.2.2 event member after)
    refine ⟨outside, ?_⟩
    apply congrArg Finset.card
    ext boundary
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨member, before⟩
      refine ⟨member, ?_⟩
      by_contra notBefore
      have unequal : anchor ≠ boundary := fun equal => anchorOutside (equal ▸ member)
      have after := lt_of_le_of_ne (le_of_not_gt notBefore) unequal
      exact (not_lt_of_ge (inWindow.2.2 boundary member after).le) before
    · rintro ⟨member, before⟩
      exact ⟨member, inWindow.2.1 boundary member before⟩
  · rintro ⟨outside, sameGap⟩
    refine ⟨event.time_mem_window.2, ?_, ?_⟩
    · intro boundary member before
      apply (gapIndex_boundary_lt_iff boundaries member).mp
      rw [sameGap]
      exact gapIndex_lt_of_boundary boundaries member before
    · intro boundary member after
      apply (gapIndex_le_boundary_iff boundaries member outside).mp
      rw [sameGap]
      exact gapIndex_mono boundaries after.le

section FiniteHistory

variable [Fintype (CollisionOccurrenceOn epsilon gamma horizon)]

/-- The actual active particle restriction is isolated on the whole real
interval, not only at an arbitrarily chosen list of event times. -/
theorem collisionGap_isolated
    (selected : Finset (CollisionOccurrenceOn epsilon gamma horizon))
    (convex : LineConvex actualTouches selected) {index : ℕ}
    {anchor : CollisionOccurrenceOn epsilon gamma horizon}
    (anchorMem : anchor ∈ selectedGap selected (boundaryEvents actualTouches selected) index) :
    IsolatedSubsystemOn epsilon gamma
      (particleSetEmbedding (activeParticles actualTouches selected index))
      (collisionGapWindow (boundaryEvents actualTouches selected) anchor) := by
  obtain ⟨anchorSelected, anchorIndex⟩ := Finset.mem_filter.mp anchorMem
  intro time inWindow first other normal collision
  let event : CollisionOccurrenceOn epsilon gamma horizon :=
    ⟨time, ⟨zero_le, inWindow.1⟩, _, _, normal, collision⟩
  have eventWindow : event.time ∈
      collisionGapWindow (boundaryEvents actualTouches selected) anchor := inWindow
  obtain ⟨outside, sameGap⟩ := (occurrence_mem_collisionGapWindow_iff _ anchor
    (selected_not_mem_boundaryEvents actualTouches selected anchorSelected) event).mp eventWindow
  have inGap : event ∈ gapEvents (boundaryEvents actualTouches selected) index := by
    simp only [gapEvents, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨outside, sameGap.trans anchorIndex⟩
  apply (mem_range_particleSetEmbedding _ other).mpr
  exact actual_active_collision_partner_active selected convex inGap
    (particleSetEmbedding_mem _ first) collision

/-- EXACT equality of actual projected collision times with the selected
gap's original time image. Both directions preserve physical events; the
forward direction is not a same-cardinality construction. -/
theorem selectedGap_time_image_eq_subsystem_collisions
    (admissible : AdmissibleTrajectory epsilon gamma)
    (selected : Finset (CollisionOccurrenceOn epsilon gamma horizon))
    (convex : LineConvex actualTouches selected) {index : ℕ}
    {anchor : CollisionOccurrenceOn epsilon gamma horizon}
    (anchorMem : anchor ∈ selectedGap selected (boundaryEvents actualTouches selected) index) :
    ((selectedGap selected (boundaryEvents actualTouches selected) index).image
        CollisionOccurrenceOn.time : Set ℝ≥0) =
      collisionTimes epsilon
        (subsystemTrajectory gamma
          (particleSetEmbedding (activeParticles actualTouches selected index))) ∩
        collisionGapWindow (boundaryEvents actualTouches selected) anchor := by
  let active := activeParticles actualTouches selected index
  let embedding := particleSetEmbedding active
  obtain ⟨anchorSelected, anchorIndex⟩ := Finset.mem_filter.mp anchorMem
  have anchorOutside := selected_not_mem_boundaryEvents actualTouches selected anchorSelected
  ext time
  constructor
  · intro timeMem
    obtain ⟨event, eventMem, timeEq⟩ := Finset.mem_image.mp timeMem
    obtain ⟨eventSelected, eventIndex⟩ := Finset.mem_filter.mp eventMem
    obtain ⟨first, second, normal, collision⟩ := event.collisionAt
    have firstActive : first ∈ active := by
      have member := selected_touch_active actualTouches selected eventSelected
        (show actualTouches event first from ⟨second, normal, collision⟩)
      rw [eventIndex] at member
      exact member
    have secondActive : second ∈ active := by
      have member := selected_touch_active actualTouches selected eventSelected
        (show actualTouches event second from ⟨first, -normal, collision.swap⟩)
      rw [eventIndex] at member
      exact member
    obtain ⟨localFirst, firstEq⟩ := (mem_range_particleSetEmbedding active first).mpr firstActive
    obtain ⟨localSecond, secondEq⟩ := (mem_range_particleSetEmbedding active second).mpr secondActive
    have ambientCollision : CollisionAtPair epsilon gamma event.time
        (embedding localFirst) (embedding localSecond) normal := by
      simpa only [embedding, firstEq, secondEq] using collision
    refine ⟨?_, ?_⟩
    · rw [← timeEq]
      exact ⟨localFirst, localSecond, normal,
        collisionAtPair_restrict_subsystem embedding ambientCollision⟩
    · rw [← timeEq]
      exact (occurrence_mem_collisionGapWindow_iff _ anchor anchorOutside event).mpr
        ⟨selected_not_mem_boundaryEvents actualTouches selected eventSelected,
          eventIndex.trans anchorIndex.symm⟩
  · rintro ⟨localCollision, inWindow⟩
    obtain ⟨first, second, normal, localPair⟩ := localCollision
    obtain ⟨ambientNormal, ambientCollision⟩ :=
      (subsystem_exists_collisionAtPair_iff admissible embedding time first second).mp
        ⟨normal, localPair⟩
    let event : CollisionOccurrenceOn epsilon gamma horizon :=
      ⟨time, ⟨zero_le, inWindow.1⟩, _, _, ambientNormal, ambientCollision⟩
    obtain ⟨outside, sameGap⟩ :=
      (occurrence_mem_collisionGapWindow_iff _ anchor anchorOutside event).mp inWindow
    have inGap : event ∈ gapEvents (boundaryEvents actualTouches selected) index := by
      simp only [gapEvents, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨outside, sameGap.trans anchorIndex⟩
    have selectedMem : event ∈ selected :=
      active_touch_selected actualTouches selected convex inGap
        (particleSetEmbedding_mem active first) ⟨_, ambientNormal, ambientCollision⟩
    exact Finset.mem_image.mpr ⟨event,
      Finset.mem_filter.mpr ⟨selectedMem, sameGap.trans anchorIndex⟩, rfl⟩

/-- The literal event-time injection turns the proved set equality into
the exact subsystem collision count, without merging repeated particle pairs. -/
theorem selectedGap_card_eq_subsystem_ncard
    (admissible : AdmissibleTrajectory epsilon gamma)
    (selected : Finset (CollisionOccurrenceOn epsilon gamma horizon))
    (convex : LineConvex actualTouches selected) {index : ℕ}
    {anchor : CollisionOccurrenceOn epsilon gamma horizon}
    (anchorMem : anchor ∈ selectedGap selected (boundaryEvents actualTouches selected) index) :
    (selectedGap selected (boundaryEvents actualTouches selected) index).card =
      (collisionTimes epsilon
        (subsystemTrajectory gamma
          (particleSetEmbedding (activeParticles actualTouches selected index))) ∩
        collisionGapWindow (boundaryEvents actualTouches selected) anchor).ncard := by
  rw [← selectedGap_time_image_eq_subsystem_collisions admissible selected convex anchorMem,
    Set.ncard_coe_finset]
  symm
  exact Finset.card_image_of_injective _ (fun _ _ equal => Subtype.ext equal)

end FiniteHistory

section ExtendedHistory

variable {initial : Configuration d N}
  (certificate : ExtendedDynamicsCertificate epsilon initial)
  [Fintype (CollisionOccurrenceOn epsilon certificate.trajectory horizon)]

/-- The independent pointwise subsystem BFK input bounds each genuine
chronological gap after its actual restriction and event count are proved. -/
theorem actual_gap_card_le_extendedCollisionBound
    (input : SubintervalSubsystemBFKInput)
    (dimension : 2 ≤ d)
    (selected : Finset (CollisionOccurrenceOn epsilon certificate.trajectory horizon))
    (convex : LineConvex actualTouches selected) (index : ℕ) :
    ((selectedGap selected (boundaryEvents actualTouches selected) index).card : ℝ) ≤
      extendedCollisionBound (activeParticles actualTouches selected index).card := by
  by_cases nonempty : (selectedGap selected (boundaryEvents actualTouches selected) index).Nonempty
  · obtain ⟨anchor, anchorMem⟩ := nonempty
    have bound := input.isolated_collision_bound certificate
      (particleSetEmbedding (activeParticles actualTouches selected index))
      (collisionGapWindow (boundaryEvents actualTouches selected) anchor)
      dimension certificate.diameter_positive
      (collisionGapWindow_ordConnected _ anchor)
      (collisionGap_isolated selected convex anchorMem)
    rw [selectedGap_card_eq_subsystem_ncard certificate.admissible selected convex anchorMem]
    exact bound.2
  · rw [Finset.not_nonempty_iff_eq_empty.mp nonempty, Finset.card_empty, Nat.cast_zero]
    exact extendedCollisionBound_nonneg _

/-- The original printed `G(q)` for a supplied actual finite E-history and
a line-convex subset of its literal closed collision occurrences. The only
collision-count premise is the independent subsystem BFK input above.
Molecular realization and the actual bottom-edge `|B| ≤ q` proof are not
claimed by this history theorem. -/
theorem actual_history_card_le_moleculeCollisionBound
    (input : SubintervalSubsystemBFKInput)
    (dimension : 2 ≤ d)
    (selected : Finset (CollisionOccurrenceOn epsilon certificate.trajectory horizon))
    (convex : LineConvex actualTouches selected) {q : ℕ}
    (particleBound : (participatingParticles actualTouches selected).card ≤ q) :
    (selected.card : ℝ) ≤ moleculeCollisionBound q := by
  have exactCount : (selected.card : ℝ) =
      ∑ index ∈ Finset.range ((boundaryEvents actualTouches selected).card + 1),
        ((selectedGap selected (boundaryEvents actualTouches selected) index).card : ℝ) := by
    exact_mod_cast actual_selected_card_eq_sum_gap_card selected
  rw [exactCount]
  apply section15_sum_extendedCollisionBound_le
    (Finset.range ((boundaryEvents actualTouches selected).card + 1)) q
    (fun index => (activeParticles actualTouches selected index).card)
    (fun index => (selectedGap selected (boundaryEvents actualTouches selected) index).card)
  · simpa only [Finset.card_range] using actual_gap_count_le selected particleBound
  · intro index _
    exact (activeParticles_card_le actualTouches selected index).trans particleBound
  · intro index _
    exact actual_gap_card_le_extendedCollisionBound certificate input dimension selected convex index

end ExtendedHistory

end

end Boltzmann.HardSphere.Section15
