module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Exact ranks of finite participating-event sets

This is finite-order algebra for the particle-line construction in
Definition 3.1(1c), (2), (5a)--(5b) of the locked arXiv:2408.07818v3,
printed pages 25--26. The rank is literally the number of strictly earlier
members of the specified finite set. It is not a chosen enumeration with
an assumed agreement to that count.

The actual increasing enumeration decodes every participating event and
every valid rank. Order, equality and consecutive-event tests are proved
only for members of that set. Events not touching a given particle are
not incorrectly assigned distinct ranks. Empty sets require no inhabitant.

There are no trajectory, time-window, layer, incidence or path-certificate
assumptions here. In particular these lemmas do not themselves assert the
well-formedness of a molecule or an associated reduction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

variable {α : Type*} [LinearOrder α]

/-- Every actual participating event has a valid zero-based rank. -/
theorem finiteTouchRank_lt_card (events : Finset α) (event : α)
    (member : event ∈ events) :
    (events.filter (fun earlier => earlier < event)).card < events.card := by
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
  exact ⟨event, member, by simp⟩

/-- The literal number of earlier events equals the increasing enumeration's
original index, not merely a cardinality of some equivalent carrier. -/
theorem finiteTouchRank_orderEmbOfFin (events : Finset α)
    (index : Fin events.card) :
    (events.filter (fun earlier => earlier < events.orderEmbOfFin rfl index)).card =
      index.val := by
  classical
  have counted : (Finset.Iio index).card =
      (events.filter (fun earlier => earlier < events.orderEmbOfFin rfl index)).card := by
    apply Finset.card_bij (fun previous _ => events.orderEmbOfFin rfl previous)
    · intro previous before
      exact Finset.mem_filter.mpr
        ⟨events.orderEmbOfFin_mem rfl previous,
          (events.orderEmbOfFin rfl).strictMono (Finset.mem_Iio.mp before)⟩
    · intro first _ second _ same
      exact (events.orderEmbOfFin rfl).injective same
    · intro event member
      rcases Finset.mem_filter.mp member with ⟨belongs, before⟩
      let decoded : Fin events.card :=
        (events.orderIsoOfFin rfl).symm ⟨event, belongs⟩
      have decode : events.orderEmbOfFin rfl decoded = event :=
        congrArg Subtype.val ((events.orderIsoOfFin rfl).apply_symm_apply ⟨event, belongs⟩)
      refine ⟨decoded, Finset.mem_Iio.mpr ?_, decode⟩
      apply (events.orderEmbOfFin rfl).lt_iff_lt.mp
      rw [decode]
      exact before
  exact counted.symm.trans (Fin.card_Iio index)

/-- Sorting at the literal earlier-event count returns the SAME event. -/
theorem orderEmbOfFin_finiteTouchRank (events : Finset α) (event : α)
    (member : event ∈ events) :
    events.orderEmbOfFin rfl
      ⟨(events.filter (fun earlier => earlier < event)).card,
        finiteTouchRank_lt_card events event member⟩ = event := by
  let decoded : Fin events.card := (events.orderIsoOfFin rfl).symm ⟨event, member⟩
  have decode : events.orderEmbOfFin rfl decoded = event :=
    congrArg Subtype.val ((events.orderIsoOfFin rfl).apply_symm_apply ⟨event, member⟩)
  have rank := finiteTouchRank_orderEmbOfFin events decoded
  rw [decode] at rank
  have sameIndex :
      (⟨(events.filter (fun earlier => earlier < event)).card,
        finiteTouchRank_lt_card events event member⟩ : Fin events.card) = decoded :=
    Fin.ext rank
  rw [sameIndex]
  exact decode

/-- Rank order is event order on the actual participating carrier. -/
theorem finiteTouchRank_lt_iff (events : Finset α) (first second : α)
    (firstMember : first ∈ events) (secondMember : second ∈ events) :
    (events.filter (fun earlier => earlier < first)).card <
        (events.filter (fun earlier => earlier < second)).card ↔ first < second := by
  let firstIndex : Fin events.card :=
    ⟨(events.filter (fun earlier => earlier < first)).card,
      finiteTouchRank_lt_card events first firstMember⟩
  let secondIndex : Fin events.card :=
    ⟨(events.filter (fun earlier => earlier < second)).card,
      finiteTouchRank_lt_card events second secondMember⟩
  have firstDecode : events.orderEmbOfFin rfl firstIndex = first :=
    orderEmbOfFin_finiteTouchRank events first firstMember
  have secondDecode : events.orderEmbOfFin rfl secondIndex = second :=
    orderEmbOfFin_finiteTouchRank events second secondMember
  have order : events.orderEmbOfFin rfl firstIndex <
      events.orderEmbOfFin rfl secondIndex ↔ firstIndex < secondIndex :=
    (events.orderEmbOfFin rfl).lt_iff_lt
  rw [firstDecode, secondDecode] at order
  exact order.symm

/-- Equal incoming ranks identify the actual original events on one line. -/
theorem finiteTouchRank_eq_iff (events : Finset α) (first second : α)
    (firstMember : first ∈ events) (secondMember : second ∈ events) :
    (events.filter (fun earlier => earlier < first)).card =
        (events.filter (fun earlier => earlier < second)).card ↔ first = second := by
  constructor
  · intro sameRank
    have sameIndex :
        (⟨(events.filter (fun earlier => earlier < first)).card,
          finiteTouchRank_lt_card events first firstMember⟩ : Fin events.card) =
        ⟨(events.filter (fun earlier => earlier < second)).card,
          finiteTouchRank_lt_card events second secondMember⟩ := Fin.ext sameRank
    have same := congrArg (events.orderEmbOfFin rfl) sameIndex
    exact (orderEmbOfFin_finiteTouchRank events first firstMember).symm.trans
      (same.trans (orderEmbOfFin_finiteTouchRank events second secondMember))
  · rintro rfl
    rfl

/-- Every valid incoming rank has exactly one original participating event. -/
theorem existsUnique_finiteTouchRank (events : Finset α) (index : Fin events.card) :
    ∃! event : α, event ∈ events ∧
      (events.filter (fun earlier => earlier < event)).card = index.val := by
  refine ⟨events.orderEmbOfFin rfl index,
    ⟨events.orderEmbOfFin_mem rfl index, finiteTouchRank_orderEmbOfFin events index⟩, ?_⟩
  intro other member
  apply (finiteTouchRank_eq_iff events other (events.orderEmbOfFin rfl index)
    member.1 (events.orderEmbOfFin_mem rfl index)).mp
  exact member.2.trans (finiteTouchRank_orderEmbOfFin events index).symm

/-- Consecutive ranks mean precisely consecutive touching events. No event
on some other particle is required to lie between them or to be absent. -/
theorem finiteTouchRank_succ_iff (events : Finset α) (first second : α)
    (firstMember : first ∈ events) (secondMember : second ∈ events) :
    (events.filter (fun earlier => earlier < first)).card + 1 =
        (events.filter (fun earlier => earlier < second)).card ↔
      first < second ∧
        ∀ middle ∈ events, ¬ (first < middle ∧ middle < second) := by
  constructor
  · intro consecutive
    constructor
    · apply (finiteTouchRank_lt_iff events first second firstMember secondMember).mp
      omega
    · intro middle member between
      have afterFirst :=
        (finiteTouchRank_lt_iff events first middle firstMember member).mpr between.1
      have beforeSecond :=
        (finiteTouchRank_lt_iff events middle second member secondMember).mpr between.2
      omega
  · rintro ⟨ordered, noMiddle⟩
    have rankLt :=
      (finiteTouchRank_lt_iff events first second firstMember secondMember).mpr ordered
    by_contra notConsecutive
    have secondBound := finiteTouchRank_lt_card events second secondMember
    let middleIndex : Fin events.card :=
      ⟨(events.filter (fun earlier => earlier < first)).card + 1, by omega⟩
    have middleMember := events.orderEmbOfFin_mem rfl middleIndex
    have middleRank := finiteTouchRank_orderEmbOfFin events middleIndex
    have afterFirst : first < events.orderEmbOfFin rfl middleIndex := by
      apply (finiteTouchRank_lt_iff events first _ firstMember middleMember).mp
      rw [middleRank]
      exact Nat.lt_succ_self _
    have beforeSecond : events.orderEmbOfFin rfl middleIndex < second := by
      apply (finiteTouchRank_lt_iff events _ second middleMember secondMember).mp
      rw [middleRank]
      change (events.filter (fun earlier => earlier < first)).card + 1 < _
      omega
    exact noMiddle _ middleMember ⟨afterFirst, beforeSecond⟩

end Boltzmann.Molecule
