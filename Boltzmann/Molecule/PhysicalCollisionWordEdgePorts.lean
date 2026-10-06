module

public import Boltzmann.Molecule.PhysicalCollisionWordIncidence
public import Boltzmann.Molecule.FiniteTouchRank

/-!
# Actual edge-port fibers of a physical collision word

Locked source: arXiv:2408.07818v3, Definition 3.1(1b)--(1c), (2),
printed pages 25--26. On one physical particle, gap k is bottom at its
k-th participating event when that event exists, and top at its (k-1)-st
participating event when k is positive. The rank decoder proves existence;
rank injectivity and distinct participant slots prove uniqueness.

These are the original ports and edges of the raw incidence, not new
surrogate carriers. Their exact fibers derive bond orientation, two-port
bond arity, one-port nonempty ends and port-free empty ends. Untouched
physical particles retain their empty edge. No line-path certificate,
layer data, trajectory, terminal convention or reduction is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical

noncomputable section

variable {N : ℕ}
variable (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})

private theorem participant_mem_touches (event : Fin word.length) (slot : Bool) :
    event ∈ physicalCollisionWordTouches word
      (physicalCollisionWordParticipant word event slot) := by
  cases slot <;> simp [physicalCollisionWordTouches]

private theorem participant_injective (event : Fin word.length) :
    Function.Injective (physicalCollisionWordParticipant word event) := by
  intro first second same
  cases first <;> cases second
  · rfl
  · exact False.elim (physicalCollisionWordParticipant_distinct word event same)
  · exact False.elim (physicalCollisionWordParticipant_distinct word event same.symm)
  · rfl

/-- Equality to an original gap is exactly equality of the physical owner
and the literal incoming rank, shifted by one only for a top port. -/
theorem physicalCollisionWordPortEdge_eq_iff
    (event : Fin word.length) (slot : Bool) (side : Side)
    (edge : PhysicalCollisionWordEdge word) :
    physicalCollisionWordPortEdge word (event, slot, side) = edge ↔
      physicalCollisionWordParticipant word event slot = edge.1 ∧
        physicalCollisionWordRank word event slot +
          (match side with | .bottom => 0 | .top => 1) = edge.2.val := by
  constructor
  · intro same
    exact ⟨congrArg Sigma.fst same,
      congrArg (fun gap : PhysicalCollisionWordEdge word => gap.2.val) same⟩
  · rcases edge with ⟨particle, gap⟩
    rintro ⟨owner, rank⟩
    dsimp only at owner rank
    subst particle
    apply congrArg (fun index :
      Fin (physicalCollisionWordTouchCount word
        (physicalCollisionWordParticipant word event slot) + 1) =>
      (⟨physicalCollisionWordParticipant word event slot, index⟩ :
        PhysicalCollisionWordEdge word))
    exact Fin.ext rank

/-- Original side-fiber membership through the exact port and edge naming. -/
theorem physicalCollisionWordRawIncidence_port_mem_gapOnSide_iff
    (port : PhysicalCollisionWordPort word) (edge : PhysicalCollisionWordEdge word)
    (side : Side) :
    physicalCollisionWordPortEquivIdentity word port ∈
      (physicalCollisionWordRawIncidence word).portsOfEdgeOnSide
        (physicalCollisionWordEdgeEquivIdentity word edge) side ↔
      physicalCollisionWordPortEdge word port = edge ∧ port.2.2 = side := by
  calc
    _ ↔ (physicalCollisionWordRawIncidence word).portEdge
          (physicalCollisionWordPortEquivIdentity word port) =
            physicalCollisionWordEdgeEquivIdentity word edge ∧
        (physicalCollisionWordRawIncidence word).portSide
          (physicalCollisionWordPortEquivIdentity word port) = side :=
      (physicalCollisionWordRawIncidence word).mem_portsOfEdgeOnSide _ _ _
    _ ↔ _ := by
      rw [physicalCollisionWordRawIncidence_portEdge_naming,
        physicalCollisionWordRawIncidence_portSide_naming]
      exact and_congr (physicalCollisionWordEdgeEquivIdentity word).injective.eq_iff Iff.rfl

private theorem portEdge_atSide_injective (side : Side) :
    Function.Injective (fun entry : Fin word.length × Bool =>
      physicalCollisionWordPortEdge word (entry.1, entry.2, side)) := by
  rintro ⟨first, firstSlot⟩ ⟨second, secondSlot⟩ same
  have owner : physicalCollisionWordParticipant word first firstSlot =
      physicalCollisionWordParticipant word second secondSlot := congrArg Sigma.fst same
  have ranks : physicalCollisionWordRank word first firstSlot =
      physicalCollisionWordRank word second secondSlot := by
    have shifted := congrArg (fun edge : PhysicalCollisionWordEdge word => edge.2.val) same
    cases side <;> dsimp only [physicalCollisionWordPortEdge] at shifted <;> omega
  have firstMember := participant_mem_touches word first firstSlot
  have secondMember : second ∈ physicalCollisionWordTouches word
      (physicalCollisionWordParticipant word first firstSlot) := by
    rw [owner]
    exact participant_mem_touches word second secondSlot
  unfold physicalCollisionWordRank at ranks
  rw [← owner] at ranks
  have events := (finiteTouchRank_eq_iff
    (physicalCollisionWordTouches word (physicalCollisionWordParticipant word first firstSlot))
    first second firstMember secondMember).mp ranks
  subst second
  have slots := participant_injective word first owner
  subst secondSlot
  rfl

private theorem exists_event_slot_at_rank (particle : Fin N)
    (index : Fin (physicalCollisionWordTouchCount word particle)) :
    ∃ (event : Fin word.length) (slot : Bool),
      physicalCollisionWordParticipant word event slot = particle ∧
        physicalCollisionWordRank word event slot = index.val := by
  rcases existsUnique_finiteTouchRank (physicalCollisionWordTouches word particle) index with
    ⟨event, ⟨member, rank⟩, _⟩
  rcases (Finset.mem_filter.mp member).2 with first | second
  · refine ⟨event, false, first, ?_⟩
    unfold physicalCollisionWordRank
    rw [first]
    exact rank
  · refine ⟨event, true, second, ?_⟩
    unfold physicalCollisionWordRank
    rw [second]
    exact rank

private theorem exists_portOnSide_iff (edge : PhysicalCollisionWordEdge word) (side : Side) :
    (∃ port, port ∈ (physicalCollisionWordRawIncidence word).portsOfEdgeOnSide
      (physicalCollisionWordEdgeEquivIdentity word edge) side) ↔
      (match side with
        | .bottom => edge.2.val < physicalCollisionWordTouchCount word edge.1
        | .top => 0 < edge.2.val) := by
  constructor
  · rintro ⟨port, member⟩
    obtain ⟨⟨event, slot, portSide⟩, rfl⟩ :=
      (physicalCollisionWordPortEquivIdentity word).surjective port
    rcases (physicalCollisionWordRawIncidence_port_mem_gapOnSide_iff
      word (event, slot, portSide) edge side).mp member with ⟨edgeEq, sideEq⟩
    dsimp only at sideEq
    subst portSide
    rcases (physicalCollisionWordPortEdge_eq_iff word event slot side edge).mp edgeEq with
      ⟨owner, rank⟩
    have bound := physicalCollisionWordRank_lt_touchCount word event slot
    rw [owner] at bound
    cases side <;> dsimp only at rank ⊢ <;> omega
  · intro available
    cases side with
    | bottom =>
      rcases exists_event_slot_at_rank word edge.1 ⟨edge.2.val, available⟩ with
        ⟨event, slot, owner, rank⟩
      refine ⟨physicalCollisionWordPortEquivIdentity word (event, slot, .bottom), ?_⟩
      apply (physicalCollisionWordRawIncidence_port_mem_gapOnSide_iff word _ edge .bottom).mpr
      refine ⟨(physicalCollisionWordPortEdge_eq_iff word event slot .bottom edge).mpr ?_, rfl⟩
      exact ⟨owner, rank⟩
    | top =>
      have below : edge.2.val - 1 < physicalCollisionWordTouchCount word edge.1 := by
        have bound := edge.2.isLt
        dsimp only at available
        omega
      rcases exists_event_slot_at_rank word edge.1 ⟨edge.2.val - 1, below⟩ with
        ⟨event, slot, owner, rank⟩
      refine ⟨physicalCollisionWordPortEquivIdentity word (event, slot, .top), ?_⟩
      apply (physicalCollisionWordRawIncidence_port_mem_gapOnSide_iff word _ edge .top).mpr
      refine ⟨(physicalCollisionWordPortEdge_eq_iff word event slot .top edge).mpr ?_, rfl⟩
      refine ⟨owner, ?_⟩
      dsimp only at available rank ⊢
      omega

/-- The bottom fiber is a singleton exactly below the last gap; the top
fiber is a singleton exactly above the first gap. These are actual ports. -/
theorem physicalCollisionWordRawIncidence_existsUnique_portOnSide_iff
    (edge : PhysicalCollisionWordEdge word) (side : Side) :
    (∃! port, port ∈ (physicalCollisionWordRawIncidence word).portsOfEdgeOnSide
      (physicalCollisionWordEdgeEquivIdentity word edge) side) ↔
      (match side with
        | .bottom => edge.2.val < physicalCollisionWordTouchCount word edge.1
        | .top => 0 < edge.2.val) := by
  constructor
  · rintro ⟨port, member, _⟩
    exact (exists_portOnSide_iff word edge side).mp ⟨port, member⟩
  · intro available
    rcases (exists_portOnSide_iff word edge side).mpr available with ⟨port, member⟩
    refine ⟨port, member, ?_⟩
    intro other otherMember
    obtain ⟨⟨event, slot, portSide⟩, rfl⟩ :=
      (physicalCollisionWordPortEquivIdentity word).surjective port
    obtain ⟨⟨otherEvent, otherSlot, otherSide⟩, rfl⟩ :=
      (physicalCollisionWordPortEquivIdentity word).surjective other
    rcases (physicalCollisionWordRawIncidence_port_mem_gapOnSide_iff
      word _ edge side).mp member with ⟨edgeEq, sideEq⟩
    rcases (physicalCollisionWordRawIncidence_port_mem_gapOnSide_iff
      word _ edge side).mp otherMember with ⟨otherEdgeEq, otherSideEq⟩
    dsimp only at sideEq otherSideEq
    subst portSide
    subst otherSide
    have entries : (otherEvent, otherSlot) = (event, slot) :=
      portEdge_atSide_injective word side (otherEdgeEq.trans edgeEq.symm)
    exact congrArg (fun entry : Fin word.length × Bool =>
      physicalCollisionWordPortEquivIdentity word (entry.1, entry.2, side)) entries

/-- Exact cardinality of each actual side fiber, including both boundaries. -/
theorem physicalCollisionWordRawIncidence_portsOfEdgeOnSide_card
    (edge : PhysicalCollisionWordEdge word) (side : Side) :
    ((physicalCollisionWordRawIncidence word).portsOfEdgeOnSide
      (physicalCollisionWordEdgeEquivIdentity word edge) side).card =
      if (match side with
        | .bottom => edge.2.val < physicalCollisionWordTouchCount word edge.1
        | .top => 0 < edge.2.val) then 1 else 0 := by
  split_ifs with available
  · exact Finset.card_eq_one_iff_existsUnique.mpr
      ((physicalCollisionWordRawIncidence_existsUnique_portOnSide_iff word edge side).mpr available)
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro port member
    exact available ((exists_portOnSide_iff word edge side).mp ⟨port, member⟩)

/-- The total port count is the sum of the two genuine, disjoint side fibers. -/
theorem physicalCollisionWordRawIncidence_portsOfEdge_card (edge : PhysicalCollisionWordEdge word) :
    ((physicalCollisionWordRawIncidence word).portsOfEdge
      (physicalCollisionWordEdgeEquivIdentity word edge)).card =
      (if edge.2.val < physicalCollisionWordTouchCount word edge.1 then 1 else 0) +
        (if 0 < edge.2.val then 1 else 0) := by
  rw [← (physicalCollisionWordRawIncidence word).portsOfEdgeOnSide_union,
    Finset.card_union_of_disjoint
      ((physicalCollisionWordRawIncidence word).disjoint_portsOfEdgeOnSide_bottom_top _),
    physicalCollisionWordRawIncidence_portsOfEdgeOnSide_card,
    physicalCollisionWordRawIncidence_portsOfEdgeOnSide_card]
  split_ifs <;> rfl

/-- Untouched lines have no ports, not a spurious first or last event. -/
theorem physicalCollisionWordRawIncidence_portsOfEdge_eq_empty_of_noTouches
    (edge : PhysicalCollisionWordEdge word)
    (noTouches : physicalCollisionWordTouchCount word edge.1 = 0) :
    (physicalCollisionWordRawIncidence word).portsOfEdge
      (physicalCollisionWordEdgeEquivIdentity word edge) = ∅ := by
  apply Finset.card_eq_zero.mp
  rw [physicalCollisionWordRawIncidence_portsOfEdge_card]
  have gapZero : edge.2.val = 0 := by
    have bound := edge.2.isLt
    omega
  simp [noTouches, gapZero]

/-- Every original bond has one actual bottom and one actual top port. -/
theorem physicalCollisionWordRawIncidence_bondOrientationWellFormed :
    (physicalCollisionWordRawIncidence word).BondOrientationWellFormed := by
  have bounds (edge : PhysicalCollisionWordEdge word)
      (bond : physicalCollisionWordEdgeForm word edge = .bond) :
      0 < edge.2.val ∧ edge.2.val < physicalCollisionWordTouchCount word edge.1 := by
    unfold physicalCollisionWordEdgeForm at bond
    split_ifs at bond with empty boundary
    have bound := edge.2.isLt
    omega
  constructor
  · intro edge bond
    obtain ⟨original, rfl⟩ := (physicalCollisionWordEdgeEquivIdentity word).surjective edge
    rw [physicalCollisionWordRawIncidence_edgeForm_naming] at bond
    rw [physicalCollisionWordRawIncidence_portsOfEdgeOnSide_card]
    simp only [ite_eq_left (bounds original bond).2]
  · intro edge bond
    obtain ⟨original, rfl⟩ := (physicalCollisionWordEdgeEquivIdentity word).surjective edge
    rw [physicalCollisionWordRawIncidence_edgeForm_naming] at bond
    rw [physicalCollisionWordRawIncidence_portsOfEdgeOnSide_card]
    simp only [ite_eq_left (bounds original bond).1]

/-- Every original nonempty end has exactly one port. -/
theorem physicalCollisionWordRawIncidence_nonemptyEndsHaveOnePort :
    (physicalCollisionWordRawIncidence word).NonemptyEndsHaveOnePort := by
  intro edge status form
  obtain ⟨original, rfl⟩ := (physicalCollisionWordEdgeEquivIdentity word).surjective edge
  rw [physicalCollisionWordRawIncidence_edgeForm_naming] at form
  have nonzero : physicalCollisionWordTouchCount word original.1 ≠ 0 := by
    intro zero
    simp [physicalCollisionWordEdgeForm, zero] at form
  have endpoint : original.2.val = 0 ∨
      original.2.val = physicalCollisionWordTouchCount word original.1 := by
    by_contra interior
    unfold physicalCollisionWordEdgeForm at form
    rw [ite_eq_right nonzero, ite_eq_right interior] at form
    cases form
  rw [physicalCollisionWordRawIncidence_portsOfEdge_card]
  rcases endpoint with first | last
  · simp [first, Nat.pos_of_ne_zero nonzero]
  · simp [last, Nat.pos_of_ne_zero nonzero]

/-- Every actual empty end retains its genuinely empty port fiber. -/
theorem physicalCollisionWordRawIncidence_emptyEndsHaveNoPorts :
    (physicalCollisionWordRawIncidence word).EmptyEndsHaveNoPorts := by
  intro edge form
  obtain ⟨original, rfl⟩ := (physicalCollisionWordEdgeEquivIdentity word).surjective edge
  rw [physicalCollisionWordRawIncidence_edgeForm_naming] at form
  have noTouches : physicalCollisionWordTouchCount word original.1 = 0 := by
    by_contra nonzero
    unfold physicalCollisionWordEdgeForm at form
    split_ifs at form
  rw [physicalCollisionWordRawIncidence_portsOfEdge_eq_empty_of_noTouches word original noTouches]
  exact Finset.card_empty

/-- Two-port total bond arity follows from the proved orientation certificate. -/
theorem physicalCollisionWordRawIncidence_bondsHaveTwoPorts :
    (physicalCollisionWordRawIncidence word).BondsHaveTwoPorts :=
  (physicalCollisionWordRawIncidence_bondOrientationWellFormed word).bondsHaveTwoPorts

end

end Boltzmann.Molecule
