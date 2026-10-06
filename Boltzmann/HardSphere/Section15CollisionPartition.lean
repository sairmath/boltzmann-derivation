module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic

/-!
# The finite chronological partition in Proposition 15.2

Locked source: arXiv:2408.07818v3, Proposition 15.2 and (15.6), printed
page 179. Events retain their original ordered identities and particle
incidence. For a line-convex event set, we construct the immediately
preceding and succeeding external events on each participating line.
Their union has at most twice the number of participating particles.

The chronological gaps are represented by the number of boundary events
strictly preceding an event. This includes the first and last gaps, and
does not discard repeated collisions of the same particle pair. The active
particles in a gap satisfy exactly the predecessor/successor inequalities
in (15.6). Every event in the gap touching an active particle belongs to
the selected set, and each selected event has all its particles active.

This is a finite-history argument. It does not assert that arbitrary
combinatorial histories are physically realizable, supply the molecular
bottom-edge injection, construct the restricted subsystem dynamics, or
assert a collision bound. In particular, no almost-everywhere statement
is applied to an arbitrary trajectory.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15

open Classical

noncomputable section

variable {Event Particle : Type*} [Fintype Event] [LinearOrder Event]
  [Fintype Particle]

/-- Particle-line convexity of the actual selected chronological events. -/
def LineConvex (touches : Event → Particle → Prop) (selected : Finset Event) : Prop :=
  ∀ ⦃first middle last : Event⦄ ⦃particle : Particle⦄,
    first ∈ selected → last ∈ selected → touches first particle →
    touches middle particle → touches last particle →
    first < middle → middle < last → middle ∈ selected

/-- The original participating particles, not a relabelled cardinality carrier. -/
def participatingParticles (touches : Event → Particle → Prop)
    (selected : Finset Event) : Finset Particle :=
  Finset.univ.filter fun particle => ∃ event ∈ selected, touches event particle

/-- Collisions on a participating line strictly before its first selected collision. -/
def precedingEvents (touches : Event → Particle → Prop)
    (selected : Finset Event) (particle : Particle) : Finset Event :=
  Finset.univ.filter fun event => touches event particle ∧
    ∀ other ∈ selected, touches other particle → event < other

/-- Collisions on a participating line strictly after its last selected collision. -/
def succeedingEvents (touches : Event → Particle → Prop)
    (selected : Finset Event) (particle : Particle) : Finset Event :=
  Finset.univ.filter fun event => touches event particle ∧
    ∀ other ∈ selected, touches other particle → other < event

/-- The predecessor boundary, empty when that line has no predecessor event. -/
def predecessorBoundary (touches : Event → Particle → Prop)
    (selected : Finset Event) (particle : Particle) : Finset Event :=
  if nonempty : (precedingEvents touches selected particle).Nonempty then
    {(precedingEvents touches selected particle).max' nonempty} else ∅

/-- The successor boundary, empty when that line has no successor event. -/
def successorBoundary (touches : Event → Particle → Prop)
    (selected : Finset Event) (particle : Particle) : Finset Event :=
  if nonempty : (succeedingEvents touches selected particle).Nonempty then
    {(succeedingEvents touches selected particle).min' nonempty} else ∅

/-- At most two boundary occurrences per participating particle. Shared
boundary occurrences remain a single occurrence, not duplicate cuts. -/
def boundaryEvents (touches : Event → Particle → Prop)
    (selected : Finset Event) : Finset Event :=
  (participatingParticles touches selected).biUnion fun particle =>
    predecessorBoundary touches selected particle ∪
      successorBoundary touches selected particle

omit [Fintype Particle] in
/-- Membership in a predecessor singleton retains its defining extremum. -/
theorem predecessorBoundary_spec (touches : Event → Particle → Prop)
    (selected : Finset Event) {particle : Particle} {event : Event}
    (member : event ∈ predecessorBoundary touches selected particle) :
    event ∈ precedingEvents touches selected particle ∧
      ∀ other ∈ precedingEvents touches selected particle, other ≤ event := by
  unfold predecessorBoundary at member
  split_ifs at member with nonempty
  · have equal := Finset.mem_singleton.mp member
    subst event
    exact ⟨Finset.max'_mem _ _, fun other h => Finset.le_max' _ other h⟩
  · exact (Finset.notMem_empty _ member).elim

omit [Fintype Particle] in
/-- Membership in a successor singleton retains its defining extremum. -/
theorem successorBoundary_spec (touches : Event → Particle → Prop)
    (selected : Finset Event) {particle : Particle} {event : Event}
    (member : event ∈ successorBoundary touches selected particle) :
    event ∈ succeedingEvents touches selected particle ∧
      ∀ other ∈ succeedingEvents touches selected particle, event ≤ other := by
  unfold successorBoundary at member
  split_ifs at member with nonempty
  · have equal := Finset.mem_singleton.mp member
    subst event
    exact ⟨Finset.min'_mem _ _, fun other h => Finset.min'_le _ other h⟩
  · exact (Finset.notMem_empty _ member).elim

omit [Fintype Particle] in
/-- Every preceding event lies below the actual predecessor boundary. -/
theorem exists_predecessorBoundary_ge (touches : Event → Particle → Prop)
    (selected : Finset Event) {particle : Particle} {event : Event}
    (member : event ∈ precedingEvents touches selected particle) :
    ∃ boundary ∈ predecessorBoundary touches selected particle, event ≤ boundary := by
  have nonempty : (precedingEvents touches selected particle).Nonempty := ⟨event, member⟩
  refine ⟨(precedingEvents touches selected particle).max' nonempty, ?_,
    Finset.le_max' _ _ member⟩
  simp [predecessorBoundary, nonempty]

omit [Fintype Particle] in
/-- Every succeeding event lies above the actual successor boundary. -/
theorem exists_successorBoundary_le (touches : Event → Particle → Prop)
    (selected : Finset Event) {particle : Particle} {event : Event}
    (member : event ∈ succeedingEvents touches selected particle) :
    ∃ boundary ∈ successorBoundary touches selected particle, boundary ≤ event := by
  have nonempty : (succeedingEvents touches selected particle).Nonempty := ⟨event, member⟩
  refine ⟨(succeedingEvents touches selected particle).min' nonempty, ?_,
    Finset.min'_le _ _ member⟩
  simp [successorBoundary, nonempty]

/-- The number of distinct boundary occurrences is at most `2 |B|`. -/
theorem boundaryEvents_card_le (touches : Event → Particle → Prop)
    (selected : Finset Event) :
    (boundaryEvents touches selected).card ≤
      2 * (participatingParticles touches selected).card := by
  unfold boundaryEvents
  calc
    _ ≤ ∑ particle ∈ participatingParticles touches selected,
        (predecessorBoundary touches selected particle ∪
          successorBoundary touches selected particle).card := Finset.card_biUnion_le
    _ ≤ ∑ _particle ∈ participatingParticles touches selected, 2 := by
      apply Finset.sum_le_sum
      intro particle _
      have first : (predecessorBoundary touches selected particle).card ≤ 1 := by
        unfold predecessorBoundary
        split_ifs <;> simp
      have last : (successorBoundary touches selected particle).card ≤ 1 := by
        unfold successorBoundary
        split_ifs <;> simp
      exact (Finset.card_union_le _ _).trans (by omega)
    _ = _ := by simp [Nat.mul_comm]

/-- No selected event is one of the cutting boundary occurrences. -/
theorem selected_not_mem_boundaryEvents (touches : Event → Particle → Prop)
    (selected : Finset Event) {event : Event} (member : event ∈ selected) :
    event ∉ boundaryEvents touches selected := by
  intro boundary
  obtain ⟨particle, _, h⟩ := Finset.mem_biUnion.mp boundary
  rcases Finset.mem_union.mp h with before | after
  · have spec := (Finset.mem_filter.mp (predecessorBoundary_spec touches selected before).1).2
    exact (lt_irrefl event) (spec.2 event member spec.1)
  · have spec := (Finset.mem_filter.mp (successorBoundary_spec touches selected after).1).2
    exact (lt_irrefl event) (spec.2 event member spec.1)

/-- Convexity leaves no third possibility for an external touching event:
it is either before every selected event on its line or after every one. -/
theorem external_event_before_or_after (touches : Event → Particle → Prop)
    (selected : Finset Event) (convex : LineConvex touches selected)
    {event : Event} {particle : Particle}
    (participates : particle ∈ participatingParticles touches selected)
    (touch : touches event particle) (external : event ∉ selected) :
    event ∈ precedingEvents touches selected particle ∨
      event ∈ succeedingEvents touches selected particle := by
  obtain ⟨chosen, chosenMem, chosenTouch⟩ := (Finset.mem_filter.mp participates).2
  have unequal : event ≠ chosen := fun equal => external (equal ▸ chosenMem)
  rcases lt_or_gt_of_ne unequal with earlier | later
  · left
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, touch, ?_⟩
    intro other otherMem otherTouch
    by_contra notEarlier
    have otherBefore : other < event :=
      lt_of_le_of_ne (le_of_not_gt notEarlier)
        (fun equal => external (equal ▸ otherMem))
    exact external (convex otherMem chosenMem otherTouch touch chosenTouch otherBefore earlier)
  · right
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, touch, ?_⟩
    intro other otherMem otherTouch
    by_contra notLater
    have otherAfter : event < other :=
      lt_of_le_of_ne (le_of_not_gt notLater)
        (fun equal => external (equal.symm ▸ otherMem))
    exact external (convex chosenMem otherMem chosenTouch touch otherTouch later otherAfter)

/-- Chronological gap index: zero before the first boundary and `|D|`
after the last boundary. Boundary occurrences themselves are excluded
from the gap carrier below. -/
def gapIndex (boundaries : Finset Event) (event : Event) : ℕ :=
  (boundaries.filter fun boundary => boundary < event).card

omit [Fintype Event] in
/-- The gap index is always one of the `|D| + 1` interval indices. -/
theorem gapIndex_le (boundaries : Finset Event) (event : Event) :
    gapIndex boundaries event ≤ boundaries.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

omit [Fintype Event] in
/-- Chronological ordering cannot decrease the gap index. -/
theorem gapIndex_mono (boundaries : Finset Event) {first last : Event}
    (ordered : first ≤ last) : gapIndex boundaries first ≤ gapIndex boundaries last := by
  apply Finset.card_le_card
  intro boundary member
  obtain ⟨mem, before⟩ := Finset.mem_filter.mp member
  exact Finset.mem_filter.mpr ⟨mem, lt_of_lt_of_le before ordered⟩

omit [Fintype Event] in
/-- Crossing an actual boundary strictly increases the gap index. -/
theorem gapIndex_lt_of_boundary (boundaries : Finset Event) {boundary event : Event}
    (member : boundary ∈ boundaries) (before : boundary < event) :
    gapIndex boundaries boundary < gapIndex boundaries event := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨mem, lt⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨mem, lt_trans lt before⟩
  · intro equal
    have self : boundary ∈ boundaries.filter fun x => x < boundary := by
      rw [equal]
      exact Finset.mem_filter.mpr ⟨member, before⟩
    exact (lt_irrefl boundary) (Finset.mem_filter.mp self).2

omit [Fintype Event] in
/-- A predecessor has been crossed precisely when its rank is smaller. -/
theorem gapIndex_boundary_lt_iff (boundaries : Finset Event) {boundary event : Event}
    (member : boundary ∈ boundaries) :
    gapIndex boundaries boundary < gapIndex boundaries event ↔ boundary < event := by
  constructor
  · intro smaller
    by_contra notBefore
    exact (not_lt_of_ge (gapIndex_mono boundaries (le_of_not_gt notBefore))) smaller
  · exact gapIndex_lt_of_boundary boundaries member

omit [Fintype Event] in
/-- An event outside the boundary set lies before a boundary exactly when
its gap index does not exceed that boundary's rank. -/
theorem gapIndex_le_boundary_iff (boundaries : Finset Event) {boundary event : Event}
    (member : boundary ∈ boundaries) (outside : event ∉ boundaries) :
    gapIndex boundaries event ≤ gapIndex boundaries boundary ↔ event < boundary := by
  constructor
  · intro smaller
    have unequal : event ≠ boundary := fun equal => outside (equal ▸ member)
    rcases lt_or_gt_of_ne unequal with before | after
    · exact before
    · exact (not_lt_of_ge smaller (gapIndex_lt_of_boundary boundaries member after)).elim
  · exact fun before => gapIndex_mono boundaries before.le

/-- The original occurrence identities in one open chronological gap. -/
def gapEvents (boundaries : Finset Event) (index : ℕ) : Finset Event :=
  Finset.univ.filter fun event => event ∉ boundaries ∧ gapIndex boundaries event = index

/-- The exact active-particle inequalities of (15.6), read on the finite
chronological gap rather than on an artificially extended time interval. -/
def activeParticles (touches : Event → Particle → Prop) (selected : Finset Event)
    (index : ℕ) : Finset Particle :=
  (participatingParticles touches selected).filter fun particle =>
    (∀ boundary ∈ predecessorBoundary touches selected particle,
      gapIndex (boundaryEvents touches selected) boundary < index) ∧
    (∀ boundary ∈ successorBoundary touches selected particle,
      index ≤ gapIndex (boundaryEvents touches selected) boundary)

/-- Both endpoints of every selected collision are active in its gap. -/
theorem selected_touch_active (touches : Event → Particle → Prop)
    (selected : Finset Event) {event : Event} {particle : Particle}
    (member : event ∈ selected) (touch : touches event particle) :
    particle ∈ activeParticles touches selected
      (gapIndex (boundaryEvents touches selected) event) := by
  have participates : particle ∈ participatingParticles touches selected :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, event, member, touch⟩
  refine Finset.mem_filter.mpr ⟨participates, ?_, ?_⟩
  · intro boundary boundaryMem
    have spec := (Finset.mem_filter.mp
      (predecessorBoundary_spec touches selected boundaryMem).1).2
    apply gapIndex_lt_of_boundary
    · exact Finset.mem_biUnion.mpr
        ⟨particle, participates, Finset.mem_union_left _ boundaryMem⟩
    · exact spec.2 event member touch
  · intro boundary boundaryMem
    have spec := (Finset.mem_filter.mp
      (successorBoundary_spec touches selected boundaryMem).1).2
    exact gapIndex_mono _ (spec.2 event member touch).le

/-- No event inside a gap can involve an active particle without belonging
to the selected event set. This is the combinatorial no-external-collision
conclusion, before any claim about a projected dynamics certificate. -/
theorem active_touch_selected (touches : Event → Particle → Prop)
    (selected : Finset Event) (convex : LineConvex touches selected)
    {index : ℕ} {event : Event} {particle : Particle}
    (inGap : event ∈ gapEvents (boundaryEvents touches selected) index)
    (active : particle ∈ activeParticles touches selected index)
    (touch : touches event particle) : event ∈ selected := by
  obtain ⟨outside, indexEq⟩ := (Finset.mem_filter.mp inGap).2
  obtain ⟨participates, before, after⟩ := Finset.mem_filter.mp active
  by_contra external
  rcases external_event_before_or_after touches selected convex participates touch external with
    earlier | later
  · obtain ⟨boundary, boundaryMem, ordered⟩ :=
      exists_predecessorBoundary_ge touches selected earlier
    have crossed := before boundary boundaryMem
    rw [← indexEq] at crossed
    exact (not_lt_of_ge (gapIndex_mono _ ordered)) crossed
  · obtain ⟨boundary, boundaryMem, ordered⟩ :=
      exists_successorBoundary_le touches selected later
    have boundaryAll : boundary ∈ boundaryEvents touches selected :=
      Finset.mem_biUnion.mpr
        ⟨particle, participates, Finset.mem_union_right _ boundaryMem⟩
    have remains := after boundary boundaryMem
    rw [← indexEq] at remains
    have eventBefore := (gapIndex_le_boundary_iff _ boundaryAll outside).mp remains
    exact (not_lt_of_ge ordered) eventBefore

/-- Each active particle is one of the original participating particles. -/
theorem activeParticles_card_le (touches : Event → Particle → Prop)
    (selected : Finset Event) (index : ℕ) :
    (activeParticles touches selected index).card ≤
      (participatingParticles touches selected).card :=
  Finset.card_le_card (Finset.filter_subset _ _)

/-- There are at most `2q + 1` chronological gaps once the actual bottom-edge
argument has supplied `|B| ≤ q`; that molecular argument is not assumed
under the name of Proposition 15.2. -/
theorem gap_count_le (touches : Event → Particle → Prop)
    (selected : Finset Event) {q : ℕ}
    (particleBound : (participatingParticles touches selected).card ≤ q) :
    (boundaryEvents touches selected).card + 1 ≤ 2 * q + 1 := by
  have bound := boundaryEvents_card_le touches selected
  omega

/-- Selected occurrences in one gap, with their original event identities. -/
def selectedGap (selected boundaries : Finset Event) (index : ℕ) : Finset Event :=
  selected.filter fun event => gapIndex boundaries event = index

omit [Fintype Event] in
/-- Exact disjoint-fiber cardinality identity for the chronological partition. -/
theorem selected_card_eq_sum_gap_card (selected boundaries : Finset Event) :
    selected.card = ∑ index ∈ Finset.range (boundaries.card + 1),
      (selectedGap selected boundaries index).card := by
  apply Finset.card_eq_sum_card_fiberwise
  intro event _
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (gapIndex_le boundaries event))

/-- A selected gap really lies in the open gap: none of its events is a
predecessor or successor boundary event. -/
theorem selectedGap_subset_gapEvents (touches : Event → Particle → Prop)
    (selected : Finset Event) (index : ℕ) :
    selectedGap selected (boundaryEvents touches selected) index ⊆
      gapEvents (boundaryEvents touches selected) index := by
  intro event member
  obtain ⟨selectedMem, indexEq⟩ := Finset.mem_filter.mp member
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    selected_not_mem_boundaryEvents touches selected selectedMem, indexEq⟩

omit [Fintype Event] in
/-- Distinct gap indices never identify two occurrences of the history. -/
theorem selectedGap_disjoint (selected boundaries : Finset Event)
    {first last : ℕ} (different : first ≠ last) :
    Disjoint (selectedGap selected boundaries first)
      (selectedGap selected boundaries last) := by
  apply Finset.disjoint_left.mpr
  intro event firstMem lastMem
  exact different ((Finset.mem_filter.mp firstMem).2.symm.trans
    (Finset.mem_filter.mp lastMem).2)

/-- Each gap is order-convex as a subset of the complete finite event
history. Its description therefore does not merely group arbitrary events
of equal cardinality into bins. -/
theorem gapEvents_orderConvex (boundaries : Finset Event) (index : ℕ)
    {first middle last : Event}
    (firstMem : first ∈ gapEvents boundaries index)
    (lastMem : last ∈ gapEvents boundaries index)
    (firstBefore : first ≤ middle) (lastAfter : middle ≤ last) :
    middle ∈ gapEvents boundaries index := by
  obtain ⟨firstOutside, firstEq⟩ := (Finset.mem_filter.mp firstMem).2
  obtain ⟨lastOutside, lastEq⟩ := (Finset.mem_filter.mp lastMem).2
  have middleEq : gapIndex boundaries middle = index := by
    have left := gapIndex_mono boundaries firstBefore
    have right := gapIndex_mono boundaries lastAfter
    omega
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, middleEq⟩
  intro middleBoundary
  have different : middle ≠ last := fun equal => lastOutside (equal ▸ middleBoundary)
  have strict : middle < last := lt_of_le_of_ne lastAfter different
  have increase := gapIndex_lt_of_boundary boundaries middleBoundary strict
  omega

/-- The eventwise correspondence for the restricted particles: an event
in a gap is selected exactly when one of its original participants is
active there. Existence of a participant is a property of a collision,
not a numerical collision-bound assumption. -/
theorem selected_iff_active_touch (touches : Event → Particle → Prop)
    (selected : Finset Event) (convex : LineConvex touches selected)
    {index : ℕ} {event : Event}
    (inGap : event ∈ gapEvents (boundaryEvents touches selected) index)
    (hasParticipant : ∃ particle, touches event particle) :
    event ∈ selected ↔
      ∃ particle ∈ activeParticles touches selected index, touches event particle := by
  constructor
  · intro selectedMem
    obtain ⟨particle, touch⟩ := hasParticipant
    refine ⟨particle, ?_, touch⟩
    have active := selected_touch_active touches selected selectedMem touch
    rw [(Finset.mem_filter.mp inGap).2.2] at active
    exact active
  · rintro ⟨particle, active, touch⟩
    exact active_touch_selected touches selected convex inGap active touch

/-- Once one active particle collides inside a gap, every original
participant in that same event is active. Hence no collision in the gap
couples the active subsystem to its complement. -/
theorem active_collision_all_participants (touches : Event → Particle → Prop)
    (selected : Finset Event) (convex : LineConvex touches selected)
    {index : ℕ} {event : Event} {particle other : Particle}
    (inGap : event ∈ gapEvents (boundaryEvents touches selected) index)
    (active : particle ∈ activeParticles touches selected index)
    (touch : touches event particle) (otherTouch : touches event other) :
    other ∈ activeParticles touches selected index := by
  have selectedMem := active_touch_selected touches selected convex inGap active touch
  have otherActive := selected_touch_active touches selected selectedMem otherTouch
  rw [(Finset.mem_filter.mp inGap).2.2] at otherActive
  exact otherActive

omit [Fintype Event] in
/-- Pure finite summation of interval bounds. Supplying these bounds for
physical subsystems is a separate dynamics theorem, not proved or assumed
under the name of Proposition 15.2 here. -/
theorem selected_card_le_of_gap_bounds (selected boundaries : Finset Event)
    {bound : ℝ}
    (gapBounds : ∀ index ∈ Finset.range (boundaries.card + 1),
      ((selectedGap selected boundaries index).card : ℝ) ≤ bound) :
    (selected.card : ℝ) ≤ (boundaries.card + 1 : ℝ) * bound := by
  have count : (selected.card : ℝ) =
      ∑ index ∈ Finset.range (boundaries.card + 1),
        ((selectedGap selected boundaries index).card : ℝ) := by
    exact_mod_cast selected_card_eq_sum_gap_card selected boundaries
  rw [count]
  calc
    _ ≤ ∑ _index ∈ Finset.range (boundaries.card + 1), bound :=
      Finset.sum_le_sum gapBounds
    _ = _ := by simp

end

end Boltzmann.HardSphere.Section15
