module

public import Boltzmann.Molecule.Definition73BackwardPrefixSuccessor
public import Boltzmann.Molecule.LineCollisionGraph

/-!
# Section 14: line components of the scheduled backward prefixes of a tree

Locked arXiv:2408.07818v3, Section 14.3 (the `rho = 0` sub-leading trees
with `|M|_p ≥ Lambda_ell`, paid by the time factor), Definition 7.3 and the
backward recursion of Remark 7.7.

The actual backward prefix kernel processes the scheduled atoms from the
top. The first `count` scheduled atoms join particle lines through their two
actual bottom owners. `prefixRep` is an explicit union representative of
those joins: the class of the second owner is merged into that of the first.

* `PrefixTransversal count pins`: every line class after `count` atoms
  contains exactly one pinned line.
* `prefixTransversal_step`: when the next atom joins two different classes,
  the transversal after it splits into a transversal before it, with one of
  the two owners added to the pinned set; the four cases are the ones used by
  the general-tree realization.
* `PrefixTree`: every scheduled atom joins two different classes. It follows
  from `|M|_p = |M| + 1` and connectivity of the line/collision graph
  (`prefixTree_of_card`), by counting classes.

Only finite combinatorics of the actual schedule and presentations is
proved here; no measure, kernel or estimate appears.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14GeneralTree

open Classical BackwardPrefixSuccessor

noncomputable section

variable {M : RawIncidence}
  (schedule : M.Definition73AtomLinearization)
  (presentations : M.Definition73AtomBranchPresentationFamily)

/-- The union representative of a line after the first `count` scheduled
atoms: the next atom merges the class of its second owner into the class of
its first owner. -/
def prefixRep : ℕ → M.Line → M.Line
  | 0, line => line
  | count + 1, line =>
      if h : count < M.atomCount then
        if prefixRep count line =
            prefixRep count (actualBottomOwnerPair schedule presentations ⟨count, h⟩).2 then
          prefixRep count (actualBottomOwnerPair schedule presentations ⟨count, h⟩).1
        else prefixRep count line
      else prefixRep count line

theorem prefixRep_zero (line : M.Line) : prefixRep schedule presentations 0 line = line := rfl

theorem prefixRep_succ (count : ℕ) (h : count < M.atomCount) (line : M.Line) :
    prefixRep schedule presentations (count + 1) line =
      if prefixRep schedule presentations count line =
          prefixRep schedule presentations count
            (actualBottomOwnerPair schedule presentations ⟨count, h⟩).2 then
        prefixRep schedule presentations count
          (actualBottomOwnerPair schedule presentations ⟨count, h⟩).1
      else prefixRep schedule presentations count line := by
  rw [prefixRep, dite_eq_left h]

theorem prefixRep_succ_of_le (count : ℕ) (h : M.atomCount ≤ count) (line : M.Line) :
    prefixRep schedule presentations (count + 1) line = prefixRep schedule presentations count line := by
  rw [prefixRep, dite_eq_right (Nat.not_lt.mpr h)]

private theorem merge_eq_iff {α : Type*} [DecidableEq α] (first second a b : α) :
    (if a = second then first else a) = (if b = second then first else b) ↔
      a = b ∨ ((a = first ∨ a = second) ∧ (b = first ∨ b = second)) := by
  by_cases ha : a = second
  · subst ha
    by_cases hb : b = a
    · subst hb
      simp
    · rw [ite_eq_left rfl, ite_eq_right hb]
      constructor
      · intro h
        exact Or.inr ⟨Or.inr rfl, Or.inl h.symm⟩
      · rintro (h | ⟨_, h | h⟩)
        · exact absurd h.symm hb
        · exact h.symm
        · exact absurd h hb
  · by_cases hb : b = second
    · subst hb
      rw [ite_eq_right ha, ite_eq_left rfl]
      constructor
      · intro h
        exact Or.inr ⟨Or.inl h, Or.inr rfl⟩
      · rintro (h | ⟨h | h, _⟩)
        · exact absurd h ha
        · exact h
        · exact absurd h ha
    · rw [ite_eq_right ha, ite_eq_right hb]
      constructor
      · exact Or.inl
      · rintro (h | ⟨h | h, h' | h'⟩)
        · exact h
        · exact h.trans h'.symm
        · exact absurd h' hb
        · exact absurd h ha
        · exact absurd h ha

/-- Exact class structure after one more scheduled atom. -/
theorem prefixRep_succ_eq_iff (count : ℕ) (h : count < M.atomCount) (a b : M.Line) :
    prefixRep schedule presentations (count + 1) a = prefixRep schedule presentations (count + 1) b ↔
      prefixRep schedule presentations count a = prefixRep schedule presentations count b ∨
        ((prefixRep schedule presentations count a =
              prefixRep schedule presentations count (actualBottomOwnerPair schedule presentations ⟨count, h⟩).1 ∨
            prefixRep schedule presentations count a =
              prefixRep schedule presentations count (actualBottomOwnerPair schedule presentations ⟨count, h⟩).2) ∧
          (prefixRep schedule presentations count b =
              prefixRep schedule presentations count (actualBottomOwnerPair schedule presentations ⟨count, h⟩).1 ∨
            prefixRep schedule presentations count b =
              prefixRep schedule presentations count (actualBottomOwnerPair schedule presentations ⟨count, h⟩).2)) := by
  rw [prefixRep_succ schedule presentations count h a, prefixRep_succ schedule presentations count h b]
  exact merge_eq_iff _ _ _ _

/-- Joined lines stay joined. -/
theorem prefixRep_succ_eq_of_eq (count : ℕ) {a b : M.Line}
    (same : prefixRep schedule presentations count a = prefixRep schedule presentations count b) :
    prefixRep schedule presentations (count + 1) a = prefixRep schedule presentations (count + 1) b := by
  by_cases h : count < M.atomCount
  · exact (prefixRep_succ_eq_iff schedule presentations count h a b).mpr (Or.inl same)
  · rw [prefixRep_succ_of_le schedule presentations count (Nat.not_lt.mp h),
      prefixRep_succ_of_le schedule presentations count (Nat.not_lt.mp h)]
    exact same

theorem prefixRep_eq_of_le_of_eq {count later : ℕ} (le : count ≤ later) {a b : M.Line}
    (same : prefixRep schedule presentations count a = prefixRep schedule presentations count b) :
    prefixRep schedule presentations later a = prefixRep schedule presentations later b := by
  induction later, le using Nat.le_induction with
  | base => exact same
  | succ later _ ih => exact prefixRep_succ_eq_of_eq schedule presentations later ih

/-- The two owners of the next atom are joined by it. -/
theorem prefixRep_succ_owners (count : ℕ) (h : count < M.atomCount) :
    prefixRep schedule presentations (count + 1) (actualBottomOwnerPair schedule presentations ⟨count, h⟩).1 =
      prefixRep schedule presentations (count + 1) (actualBottomOwnerPair schedule presentations ⟨count, h⟩).2 :=
  (prefixRep_succ_eq_iff schedule presentations count h _ _).mpr (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)

/-- Every line class after `count` scheduled atoms has exactly one pinned line. -/
def PrefixTransversal (count : ℕ) (pins : Finset M.Line) : Prop :=
  ∀ line : M.Line, ∃! pin : M.Line, pin ∈ pins ∧
    prefixRep schedule presentations count pin = prefixRep schedule presentations count line

/-- Every scheduled atom joins two different line classes. -/
def PrefixTree : Prop :=
  ∀ index : Fin M.atomCount,
    prefixRep schedule presentations index.val (actualBottomOwnerPair schedule presentations index).1 ≠
      prefixRep schedule presentations index.val (actualBottomOwnerPair schedule presentations index).2

/-- Before any atom every class is a single line, so a transversal pins all lines. -/
theorem prefixTransversal_zero_mem {pins : Finset M.Line}
    (transversal : PrefixTransversal schedule presentations 0 pins) (line : M.Line) : line ∈ pins := by
  obtain ⟨pin, ⟨member, same⟩, _⟩ := transversal line
  rw [prefixRep_zero, prefixRep_zero] at same
  exact same ▸ member

/-- Splitting a transversal at a joining atom. If the unique pinned line of the
joined class lies in the class of `keep`, then pinning the other owner `other`
gives a transversal before the atom. -/
private theorem prefixTransversal_split (count : ℕ) (h : count < M.atomCount)
    {pins : Finset M.Line} (transversal : PrefixTransversal schedule presentations (count + 1) pins)
    (keep other : M.Line)
    (owners : (keep = (actualBottomOwnerPair schedule presentations ⟨count, h⟩).1 ∧
        other = (actualBottomOwnerPair schedule presentations ⟨count, h⟩).2) ∨
      (keep = (actualBottomOwnerPair schedule presentations ⟨count, h⟩).2 ∧
        other = (actualBottomOwnerPair schedule presentations ⟨count, h⟩).1))
    (different : prefixRep schedule presentations count keep ≠ prefixRep schedule presentations count other)
    (pin : M.Line) (pinned : pin ∈ pins)
    (pinClass : prefixRep schedule presentations count pin = prefixRep schedule presentations count keep) :
    PrefixTransversal schedule presentations count (insert other pins) := by
  let rep := prefixRep schedule presentations count
  let o := actualBottomOwnerPair schedule presentations ⟨count, h⟩
  have joined (a : M.Line) : (rep a = rep o.1 ∨ rep a = rep o.2) ↔ (rep a = rep keep ∨ rep a = rep other) := by
    rcases owners with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Iff.rfl
    · exact or_comm
  -- in the joined class at `count + 1`, the only pinned line is `pin`
  have onlyPin (q : M.Line) (qPinned : q ∈ pins) (qJoined : rep q = rep keep ∨ rep q = rep other) : q = pin := by
    obtain ⟨unique, ⟨_, _⟩, uniqueSpec⟩ := transversal keep
    have first := uniqueSpec q ⟨qPinned, (prefixRep_succ_eq_iff schedule presentations count h q keep).mpr
      (Or.inr ⟨(joined q).mpr qJoined, (joined keep).mpr (Or.inl rfl)⟩)⟩
    have second := uniqueSpec pin ⟨pinned, (prefixRep_succ_eq_iff schedule presentations count h pin keep).mpr
      (Or.inr ⟨(joined pin).mpr (Or.inl pinClass), (joined keep).mpr (Or.inl rfl)⟩)⟩
    exact first.trans second.symm
  intro line
  by_cases inKeep : rep line = rep keep
  · refine ⟨pin, ⟨Finset.mem_insert_of_mem pinned, pinClass.trans inKeep.symm⟩, ?_⟩
    rintro q ⟨qMember, qClass⟩
    rcases Finset.mem_insert.mp qMember with qOther | qPinned
    · exact False.elim (different (inKeep.symm.trans (qClass.symm.trans (congrArg rep qOther))))
    · exact onlyPin q qPinned (Or.inl (qClass.trans inKeep))
  by_cases inOther : rep line = rep other
  · refine ⟨other, ⟨Finset.mem_insert_self other pins, inOther.symm⟩, ?_⟩
    rintro q ⟨qMember, qClass⟩
    rcases Finset.mem_insert.mp qMember with qOther | qPinned
    · exact qOther
    · have equal := onlyPin q qPinned (Or.inr (qClass.trans inOther))
      exact False.elim (different ((pinClass.symm.trans (congrArg rep equal.symm)).trans (qClass.trans inOther)))
  · obtain ⟨unique, ⟨uniquePinned, uniqueClass⟩, uniqueSpec⟩ := transversal line
    have notJoined : ¬ (rep line = rep o.1 ∨ rep line = rep o.2) := by
      rw [joined line]
      tauto
    have uniqueLevel : rep unique = rep line := by
      rcases (prefixRep_succ_eq_iff schedule presentations count h unique line).mp uniqueClass with same | ⟨_, lineJoined⟩
      · exact same
      · exact False.elim (notJoined lineJoined)
    refine ⟨unique, ⟨Finset.mem_insert_of_mem uniquePinned, uniqueLevel⟩, ?_⟩
    rintro q ⟨qMember, qClass⟩
    rcases Finset.mem_insert.mp qMember with qOther | qPinned
    · exact False.elim (inOther (qClass.symm.trans (congrArg rep qOther)))
    · exact uniqueSpec q ⟨qPinned, prefixRep_succ_eq_of_eq schedule presentations count qClass⟩

/-- **The four splitting cases used by the realization.** -/
theorem prefixTransversal_step (count : ℕ) (h : count < M.atomCount)
    (tree : prefixRep schedule presentations count (actualBottomOwnerPair schedule presentations ⟨count, h⟩).1 ≠
      prefixRep schedule presentations count (actualBottomOwnerPair schedule presentations ⟨count, h⟩).2)
    {pins : Finset M.Line} (transversal : PrefixTransversal schedule presentations (count + 1) pins) :
    let o := actualBottomOwnerPair schedule presentations ⟨count, h⟩
    (o.1 ∈ pins → o.2 ∉ pins ∧ PrefixTransversal schedule presentations count (insert o.2 pins)) ∧
    (o.1 ∉ pins → o.2 ∈ pins → PrefixTransversal schedule presentations count (insert o.1 pins)) ∧
    (o.1 ∉ pins → o.2 ∉ pins →
      (∃ q ∈ pins, prefixRep schedule presentations count q = prefixRep schedule presentations count o.1) →
      PrefixTransversal schedule presentations count (insert o.2 pins)) ∧
    (o.1 ∉ pins → o.2 ∉ pins →
      ¬ (∃ q ∈ pins, prefixRep schedule presentations count q = prefixRep schedule presentations count o.1) →
      PrefixTransversal schedule presentations count (insert o.1 pins)) := by
  intro o
  let rep := prefixRep schedule presentations count
  -- the unique pinned line of the joined class
  obtain ⟨pin, ⟨pinned, pinClass⟩, pinUnique⟩ := transversal o.1
  have pinJoined : rep pin = rep o.1 ∨ rep pin = rep o.2 := by
    rcases (prefixRep_succ_eq_iff schedule presentations count h pin o.1).mp pinClass with same | ⟨joined, _⟩
    · exact Or.inl same
    · exact joined
  have onlyPin (q : M.Line) (qPinned : q ∈ pins) (qJoined : rep q = rep o.1 ∨ rep q = rep o.2) : q = pin :=
    pinUnique q ⟨qPinned, (prefixRep_succ_eq_iff schedule presentations count h q o.1).mpr
      (Or.inr ⟨qJoined, Or.inl rfl⟩)⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro first
    have pinFirst : o.1 = pin := onlyPin o.1 first (Or.inl rfl)
    refine ⟨fun second => tree (congrArg rep (onlyPin o.2 second (Or.inr rfl) |>.trans pinFirst.symm)).symm, ?_⟩
    exact prefixTransversal_split schedule presentations count h transversal o.1 o.2
      (Or.inl ⟨rfl, rfl⟩) tree o.1 first rfl
  · intro _ second
    exact prefixTransversal_split schedule presentations count h transversal o.2 o.1
      (Or.inr ⟨rfl, rfl⟩) (Ne.symm tree) o.2 second rfl
  · rintro _ _ ⟨q, qPinned, qClass⟩
    exact prefixTransversal_split schedule presentations count h transversal o.1 o.2
      (Or.inl ⟨rfl, rfl⟩) tree q qPinned qClass
  · intro _ _ none
    have pinSecond : rep pin = rep o.2 := by
      rcases pinJoined with first | second
      · exact False.elim (none ⟨pin, pinned, first⟩)
      · exact second
    exact prefixTransversal_split schedule presentations count h transversal o.2 o.1
      (Or.inr ⟨rfl, rfl⟩) (Ne.symm tree) pin pinned pinSecond

/-! ## Counting classes -/

private theorem image_merge_card_same {α : Type*} [DecidableEq α] (S : Finset α) (first : α) :
    (S.image (fun x => if x = first then first else x)) = S := by
  ext x
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨y, member, rfl⟩
    by_cases h : y = first
    · rw [ite_eq_left h]
      exact h ▸ member
    · rw [ite_eq_right h]
      exact member
  · intro member
    refine ⟨x, member, ?_⟩
    by_cases h : x = first
    · rw [ite_eq_left h, h]
    · rw [ite_eq_right h]

private theorem image_merge_card_ne {α : Type*} [DecidableEq α] (S : Finset α) (first second : α)
    (firstMem : first ∈ S) (secondMem : second ∈ S) (different : first ≠ second) :
    (S.image (fun x => if x = second then first else x)).card + 1 = S.card := by
  have erased : S.image (fun x => if x = second then first else x) = S.erase second := by
    ext x
    simp only [Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨y, member, rfl⟩
      by_cases h : y = second
      · rw [ite_eq_left h]
        exact ⟨different, firstMem⟩
      · rw [ite_eq_right h]
        exact ⟨h, member⟩
    · rintro ⟨ne, member⟩
      exact ⟨x, member, ite_eq_right ne⟩
  rw [erased, Finset.card_erase_add_one secondMem]

/-- The number of classes plus the number of joining atoms is the number of lines. -/
theorem card_image_prefixRep_add_merges (count : ℕ) (bound : count ≤ M.atomCount) :
    (Finset.univ.image (prefixRep schedule presentations count)).card +
      ((Finset.univ : Finset (Fin M.atomCount)).filter (fun index => index.val < count ∧
        prefixRep schedule presentations index.val (actualBottomOwnerPair schedule presentations index).1 ≠
          prefixRep schedule presentations index.val (actualBottomOwnerPair schedule presentations index).2)).card =
      M.lineCount := by
  induction count with
  | zero =>
      have empty : ((Finset.univ : Finset (Fin M.atomCount)).filter (fun index => index.val < 0 ∧
          prefixRep schedule presentations index.val (actualBottomOwnerPair schedule presentations index).1 ≠
            prefixRep schedule presentations index.val (actualBottomOwnerPair schedule presentations index).2)) = ∅ := by
        ext index
        simp
      rw [empty, Finset.card_empty, add_zero]
      have identity : Finset.univ.image (prefixRep schedule presentations 0) = (Finset.univ : Finset M.Line) := by
        ext line
        simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        exact ⟨line, rfl⟩
      rw [identity, Finset.card_univ, Identity.card]
  | succ count ih =>
      have lt : count < M.atomCount := Nat.lt_of_succ_le bound
      have previous := ih (Nat.le_of_succ_le bound)
      let o := actualBottomOwnerPair schedule presentations ⟨count, lt⟩
      let P := fun index : Fin M.atomCount =>
        prefixRep schedule presentations index.val (actualBottomOwnerPair schedule presentations index).1 ≠
          prefixRep schedule presentations index.val (actualBottomOwnerPair schedule presentations index).2
      change (Finset.univ.image (prefixRep schedule presentations (count + 1))).card +
        ((Finset.univ : Finset (Fin M.atomCount)).filter (fun index => index.val < count + 1 ∧ P index)).card =
          M.lineCount
      change (Finset.univ.image (prefixRep schedule presentations count)).card +
        ((Finset.univ : Finset (Fin M.atomCount)).filter (fun index => index.val < count ∧ P index)).card =
          M.lineCount at previous
      have imageEq : Finset.univ.image (prefixRep schedule presentations (count + 1)) =
          (Finset.univ.image (prefixRep schedule presentations count)).image
            (fun x => if x = prefixRep schedule presentations count o.2 then
              prefixRep schedule presentations count o.1 else x) := by
        rw [Finset.image_image]
        congr 1
        funext line
        exact prefixRep_succ schedule presentations count lt line
      have split : ((Finset.univ : Finset (Fin M.atomCount)).filter (fun index => index.val < count + 1 ∧ P index)) =
          ((Finset.univ : Finset (Fin M.atomCount)).filter (fun index => index.val < count ∧ P index)) ∪
            ((Finset.univ : Finset (Fin M.atomCount)).filter (fun index => index.val = count ∧ P index)) := by
        ext index
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · rintro ⟨lt', p⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp lt' with lt'' | eq
          · exact Or.inl ⟨lt'', p⟩
          · exact Or.inr ⟨eq, p⟩
        · rintro (⟨lt', p⟩ | ⟨eq, p⟩)
          · exact ⟨Nat.lt_succ_of_lt lt', p⟩
          · exact ⟨eq ▸ Nat.lt_succ_self count, p⟩
      have disjoint : Disjoint ((Finset.univ : Finset (Fin M.atomCount)).filter (fun index => index.val < count ∧ P index))
          ((Finset.univ : Finset (Fin M.atomCount)).filter (fun index => index.val = count ∧ P index)) := by
        rw [Finset.disjoint_filter]
        intro index _ first second
        omega
      rw [split, Finset.card_union_of_disjoint disjoint, imageEq]
      by_cases joined : prefixRep schedule presentations count o.1 = prefixRep schedule presentations count o.2
      · have lastEmpty : ((Finset.univ : Finset (Fin M.atomCount)).filter
            (fun index => index.val = count ∧ P index)).card = 0 := by
          rw [Finset.card_eq_zero]
          ext index
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
          intro atCount
          have indexEq : index = ⟨count, lt⟩ := Fin.ext atCount
          subst indexEq
          exact fun different => different joined
        rw [← joined, image_merge_card_same, lastEmpty]
        omega
      · have lastOne : ((Finset.univ : Finset (Fin M.atomCount)).filter
            (fun index => index.val = count ∧ P index)).card = 1 := by
          rw [Finset.card_eq_one]
          refine ⟨⟨count, lt⟩, ?_⟩
          ext index
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨atCount, _⟩
            exact Fin.ext atCount
          · rintro rfl
            exact ⟨rfl, joined⟩
        have merge := image_merge_card_ne (Finset.univ.image (prefixRep schedule presentations count))
          (prefixRep schedule presentations count o.1) (prefixRep schedule presentations count o.2)
          (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) joined
        rw [lastOne]
        omega

/-- **The tree property from the particle count.** If after all atoms every
line is joined to a fixed one and `|M|_p = |M| + 1`, then every scheduled
atom joins two different classes. -/
theorem prefixTree_of_card (root : M.Line)
    (joined : ∀ line, prefixRep schedule presentations M.atomCount line =
      prefixRep schedule presentations M.atomCount root)
    (count : M.lineCount = M.atomCount + 1) :
    PrefixTree schedule presentations := by
  have total := card_image_prefixRep_add_merges schedule presentations M.atomCount le_rfl
  have single : (Finset.univ.image (prefixRep schedule presentations M.atomCount)).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨prefixRep schedule presentations M.atomCount root, ?_⟩
    ext line
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨source, rfl⟩
      exact joined source
    · rintro rfl
      exact ⟨root, rfl⟩
  have filterCard : ((Finset.univ : Finset (Fin M.atomCount)).filter (fun index => index.val < M.atomCount ∧
      prefixRep schedule presentations index.val (actualBottomOwnerPair schedule presentations index).1 ≠
        prefixRep schedule presentations index.val (actualBottomOwnerPair schedule presentations index).2)).card =
      M.atomCount := by
    omega
  have all : ((Finset.univ : Finset (Fin M.atomCount)).filter (fun index => index.val < M.atomCount ∧
      prefixRep schedule presentations index.val (actualBottomOwnerPair schedule presentations index).1 ≠
        prefixRep schedule presentations index.val (actualBottomOwnerPair schedule presentations index).2)) =
      Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Fintype.card_fin]
    exact filterCard
  intro index
  have member := Finset.mem_univ index
  rw [← all, Finset.mem_filter] at member
  exact member.2.2

/-- Connectivity of the line/collision graph joins all lines after the whole schedule. -/
theorem prefixRep_atomCount_eq_of_sameComponent
    (hbottom : M.AtomsHaveTwoBottomPorts) {a b : M.Line}
    (same : (M.lineCollisionGraph hbottom).SameComponent a b) :
    prefixRep schedule presentations M.atomCount a = prefixRep schedule presentations M.atomCount b := by
  induction same with
  | rel x y adjacent =>
      obtain ⟨atom, connects⟩ := adjacent
      obtain ⟨index, rfl⟩ := schedule.atomAt.surjective atom
      let presentation := presentations (schedule.atomAt index)
      have joinedAt := prefixRep_succ_owners schedule presentations index.val index.isLt
      have later := prefixRep_eq_of_le_of_eq schedule presentations (Nat.succ_le_of_lt index.isLt) joinedAt
      -- the graph endpoints are the two owner lines of the same atom
      have pairEq : (M.lineCollisionGraph hbottom).endpoints (schedule.atomAt index) =
          s((actualBottomOwnerPair schedule presentations index).1,
            (actualBottomOwnerPair schedule presentations index).2) := by
        change s(M.lineOfEdge (M.portEdge (M.bottomPortPair hbottom (schedule.atomAt index)).first),
            M.lineOfEdge (M.portEdge (M.bottomPortPair hbottom (schedule.atomAt index)).second)) =
          s(M.lineOfEdge (M.portEdge presentation.bottomFirst), M.lineOfEdge (M.portEdge presentation.bottomSecond))
        have ports : ({(M.bottomPortPair hbottom (schedule.atomAt index)).first,
            (M.bottomPortPair hbottom (schedule.atomAt index)).second} :
            Finset M.Port) = {presentation.bottomFirst, presentation.bottomSecond} := by
          rw [← (M.bottomPortPair hbottom (schedule.atomAt index)).exact_ports, presentation.bottomPortsAt_eq_pair]
        have firstMem : (M.bottomPortPair hbottom (schedule.atomAt index)).first ∈
            ({presentation.bottomFirst, presentation.bottomSecond} : Finset M.Port) := by
          rw [← ports]
          exact Finset.mem_insert_self _ _
        have secondMem : (M.bottomPortPair hbottom (schedule.atomAt index)).second ∈
            ({presentation.bottomFirst, presentation.bottomSecond} : Finset M.Port) := by
          rw [← ports]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have distinct := (M.bottomPortPair hbottom (schedule.atomAt index)).first_ne_second
        simp only [Finset.mem_insert, Finset.mem_singleton] at firstMem secondMem
        rcases firstMem with first | first <;> rcases secondMem with second | second
        · exact False.elim (distinct (first.trans second.symm))
        · rw [first, second]
        · rw [first, second]
          exact Sym2.eq_swap
        · exact False.elim (distinct (first.trans second.symm))
      have sym : s(x, y) = s((actualBottomOwnerPair schedule presentations index).1,
          (actualBottomOwnerPair schedule presentations index).2) := connects.symm.trans pairEq
      rcases Sym2.eq_iff.mp sym with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [hx, hy]
        exact later
      · rw [hx, hy]
        exact later.symm
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end

end Boltzmann.Molecule.Section14GeneralTree
