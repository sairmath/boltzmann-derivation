module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Relation
public import Lean.Elab.Tactic.Omega

/-!
# Finite acyclic selection of a connected closed set with two marks

This is the finite directed-graph argument underlying the two-mark
selection in Lemmas 11.16 and 13.5. The carrier and relation are arbitrary;
no molecule, atom kind, port convention or supplied selected set is used.

If a reachable set has at least two marks, choose such a set of minimum
cardinality. Acyclicity makes every immediate successor's reachable set
strictly smaller, and the local branching bound forces exactly two marks.
Otherwise maximize a connected closed set with at most one mark. Global
connectivity supplies a boundary edge, and adjoining the reachable set of
its outside endpoint gives the required two-mark set.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.FiniteMarkedSelection

open scoped BigOperators

variable {α : Type*} [Fintype α]

attribute [local instance] Classical.propDecidable Classical.decEq

/-- All vertices reached by following zero or more directed edges. -/
noncomputable def reachableAtoms (r : α → α → Prop) (a : α) : Finset α :=
  Finset.univ.filter fun b => Relation.ReflTransGen r a b

/-- Immediate successors, with the original vertex identities. -/
noncomputable def successors (r : α → α → Prop) (a : α) : Finset α :=
  Finset.univ.filter (r a)

/-- The selected carrier is closed under the directed relation. -/
def Closed (r : α → α → Prop) (A : Finset α) : Prop :=
  ∀ a ∈ A, ∀ b, r a b → b ∈ A

/-- Connectivity uses only vertices of the selected carrier. Symmetry is
provided by `EqvGen`; no orientation change is made to `r`. -/
def Connected (r : α → α → Prop) (A : Finset α) : Prop :=
  ∀ a b : {x // x ∈ A},
    Relation.EqvGen (fun x y : {z // z ∈ A} => r x.1 y.1) a b

variable {r : α → α → Prop}

@[simp] theorem mem_reachableAtoms (a b : α) :
    b ∈ reachableAtoms r a ↔ Relation.ReflTransGen r a b := by
  simp [reachableAtoms]

@[simp] theorem mem_successors (a b : α) : b ∈ successors r a ↔ r a b := by
  simp [successors]

theorem self_mem_reachableAtoms (a : α) : a ∈ reachableAtoms r a :=
  (mem_reachableAtoms a a).mpr Relation.ReflTransGen.refl

omit [Fintype α] in
theorem Closed.mem_of_reachable {A : Finset α} (closed : Closed r A)
    {a b : α} (ha : a ∈ A) (path : Relation.ReflTransGen r a b) : b ∈ A := by
  induction path with
  | refl => exact ha
  | @tail b c _ edge ih => exact closed b ih c edge

theorem reachableAtoms_closed (a : α) : Closed r (reachableAtoms r a) := by
  intro b hb c edge
  exact (mem_reachableAtoms a c).mpr (((mem_reachableAtoms a b).mp hb).tail edge)

omit [Fintype α] in
theorem Closed.union {A B : Finset α} (hA : Closed r A) (hB : Closed r B) :
    Closed r (A ∪ B) := by
  intro a ha b edge
  rcases Finset.mem_union.mp ha with ha | ha
  · exact Finset.mem_union_left B (hA a ha b edge)
  · exact Finset.mem_union_right A (hB a ha b edge)

omit [Fintype α] in
/-- Transport an actual induced path along a carrier inclusion. -/
theorem eqvGen_mono_carrier {A B : Finset α} (hAB : A ⊆ B)
    {a b : {x // x ∈ A}}
    (path : Relation.EqvGen (fun x y : {z // z ∈ A} => r x.1 y.1) a b) :
    Relation.EqvGen (fun x y : {z // z ∈ B} => r x.1 y.1)
      ⟨a.1, hAB a.2⟩ ⟨b.1, hAB b.2⟩ := by
  induction path with
  | rel _ _ edge => exact Relation.EqvGen.rel _ _ edge
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

omit [Fintype α] in
theorem Closed.eqvGen_of_reachable {A : Finset α} (closed : Closed r A)
    {a b : α} (ha : a ∈ A) (path : Relation.ReflTransGen r a b) :
    Relation.EqvGen (fun x y : {z // z ∈ A} => r x.1 y.1)
      ⟨a, ha⟩ ⟨b, closed.mem_of_reachable ha path⟩ := by
  induction path with
  | refl => exact Relation.EqvGen.refl _
  | @tail b c _ edge ih =>
      exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ edge)

theorem reachableAtoms_connected (a : α) : Connected r (reachableAtoms r a) := by
  intro x y
  have closed := reachableAtoms_closed (r := r) a
  have root := self_mem_reachableAtoms (r := r) a
  exact Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _
      (closed.eqvGen_of_reachable root ((mem_reachableAtoms a x.1).mp x.2)))
    (closed.eqvGen_of_reachable root ((mem_reachableAtoms a y.1).mp y.2))

omit [Fintype α] in
/-- Connected carriers joined by a directed edge in either orientation
have connected union, with every path vertex still in the union. -/
theorem connected_union_of_edge {A B : Finset α}
    (hA : Connected r A) (hB : Connected r B)
    {a b : α} (ha : a ∈ A) (hb : b ∈ B) (edge : r a b ∨ r b a) :
    Connected r (A ∪ B) := by
  have bridge : Relation.EqvGen
      (fun x y : {z // z ∈ A ∪ B} => r x.1 y.1)
      ⟨a, Finset.mem_union_left B ha⟩ ⟨b, Finset.mem_union_right A hb⟩ := by
    rcases edge with edge | edge
    · exact Relation.EqvGen.rel _ _ edge
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ edge)
  have root : ∀ x : {z // z ∈ A ∪ B}, Relation.EqvGen
      (fun u v : {z // z ∈ A ∪ B} => r u.1 v.1)
      ⟨a, Finset.mem_union_left B ha⟩ x := by
    intro x
    rcases Finset.mem_union.mp x.2 with hx | hx
    · exact eqvGen_mono_carrier Finset.subset_union_left (hA ⟨a, ha⟩ ⟨x.1, hx⟩)
    · exact Relation.EqvGen.trans _ _ _ bridge
        (eqvGen_mono_carrier Finset.subset_union_right (hB ⟨b, hb⟩ ⟨x.1, hx⟩))
  intro x y
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (root x)) (root y)

/-- A proper nonempty carrier has an actual crossing edge in a connected
ambient relation. This follows by preserving membership along `EqvGen`. -/
theorem exists_boundary (hconn : ∀ a b, Relation.EqvGen r a b)
    {A : Finset α} {a b : α} (ha : a ∈ A) (hb : b ∉ A) :
    ∃ x ∈ A, ∃ y, y ∉ A ∧ (r x y ∨ r y x) := by
  by_contra missing
  have edge_stable {x y : α} (edge : r x y) : x ∈ A ↔ y ∈ A := by
    constructor
    · intro hx
      by_contra hy
      exact missing ⟨x, hx, y, hy, Or.inl edge⟩
    · intro hy
      by_contra hx
      exact missing ⟨y, hy, x, hx, Or.inr edge⟩
  have stable {x y : α} (path : Relation.EqvGen r x y) : x ∈ A ↔ y ∈ A := by
    induction path with
    | rel _ _ edge => exact edge_stable edge
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact hb ((stable (hconn a b)).mp ha)

theorem reachableAtoms_eq_insert_biUnion (a : α) :
    reachableAtoms r a = insert a ((successors r a).biUnion (reachableAtoms r)) := by
  ext b
  rw [mem_reachableAtoms, Finset.mem_insert, Finset.mem_biUnion]
  constructor
  · intro path
    rcases Relation.ReflTransGen.cases_head path with equal | ⟨c, edge, tail⟩
    · exact Or.inl equal.symm
    · exact Or.inr ⟨c, (mem_successors a c).mpr edge, (mem_reachableAtoms c b).mpr tail⟩
  · rintro (rfl | ⟨c, hc, path⟩)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.head ((mem_successors a c).mp hc)
        ((mem_reachableAtoms c b).mp path)

/-- Following a genuine edge strictly decreases the reachable-set size
in a finite acyclic relation. -/
theorem reachableAtoms_card_lt_of_edge
    (hacyclic : ∀ a, ¬ Relation.TransGen r a a) {a b : α} (edge : r a b) :
    (reachableAtoms r b).card < (reachableAtoms r a).card := by
  have subset : reachableAtoms r b ⊆ reachableAtoms r a := by
    intro c hc
    exact (mem_reachableAtoms a c).mpr
      (Relation.ReflTransGen.head edge ((mem_reachableAtoms b c).mp hc))
  have missing : a ∉ reachableAtoms r b := by
    intro ha
    exact hacyclic a (Relation.TransGen.head' edge ((mem_reachableAtoms b a).mp ha))
  exact Finset.card_lt_card
    ((Finset.ssubset_iff_of_subset subset).mpr
      ⟨a, self_mem_reachableAtoms a, missing⟩)

/-- The branching case: a minimal reachable set containing two marks has
exactly two, by the local successor capacity. -/
theorem exists_two_marked_reachable
    (hacyclic : ∀ a, ¬ Relation.TransGen r a a) (T : Finset α)
    (hbranch : ∀ a, (successors r a).card + (if a ∈ T then 1 else 0) ≤ 2)
    (hex : ∃ a, 2 ≤ (reachableAtoms r a ∩ T).card) :
    ∃ a, (reachableAtoms r a ∩ T).card = 2 := by
  let candidates := Finset.univ.filter fun a => 2 ≤ (reachableAtoms r a ∩ T).card
  have nonempty : candidates.Nonempty := by
    obtain ⟨a, ha⟩ := hex
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
  obtain ⟨a, ha, minimal⟩ :=
    candidates.exists_min_image (fun b => (reachableAtoms r b).card) nonempty
  have small : ∀ b ∈ successors r a, (reachableAtoms r b ∩ T).card ≤ 1 := by
    intro b hb
    by_contra notSmall
    have candidate : b ∈ candidates :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ b, by omega⟩
    have lower := minimal b candidate
    have strict := reachableAtoms_card_lt_of_edge hacyclic ((mem_successors a b).mp hb)
    omega
  have unionBound : (((successors r a).biUnion (reachableAtoms r)) ∩ T).card ≤
      (successors r a).card := by
    rw [Finset.biUnion_inter]
    calc
      _ ≤ ∑ b ∈ successors r a, (reachableAtoms r b ∩ T).card := Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ successors r a, 1 := Finset.sum_le_sum small
      _ = _ := by simp
  have upper : (reachableAtoms r a ∩ T).card ≤ 2 := by
    rw [reachableAtoms_eq_insert_biUnion]
    by_cases marked : a ∈ T
    · rw [Finset.insert_inter_of_mem marked]
      have inserted := Finset.card_insert_le a
        (((successors r a).biUnion (reachableAtoms r)) ∩ T)
      have capacity := hbranch a
      simp only [ite_eq_left marked] at capacity
      omega
    · rw [Finset.insert_inter_of_notMem marked]
      have capacity := hbranch a
      simp only [ite_eq_right marked] at capacity
      omega
  exact ⟨a, Nat.le_antisymm upper (Finset.mem_filter.mp ha).2⟩

/-- If every reachable set has at most one mark, a maximal connected
closed one-mark carrier grows across a boundary to exactly two marks. -/
theorem exists_two_marked_closed_of_small_reachable (T : Finset α)
    (hconn : ∀ a b, Relation.EqvGen r a b) (hT : 2 ≤ T.card)
    (small : ∀ a, (reachableAtoms r a ∩ T).card ≤ 1) :
    ∃ A : Finset α, Closed r A ∧ Connected r A ∧ (A ∩ T).card = 2 := by
  obtain ⟨p, _⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  let candidates := Finset.univ.filter fun A : Finset α =>
    Closed r A ∧ Connected r A ∧ (A ∩ T).card ≤ 1 ∧ p ∈ A
  have nonempty : candidates.Nonempty := by
    refine ⟨reachableAtoms r p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact ⟨reachableAtoms_closed p, reachableAtoms_connected p, small p,
      self_mem_reachableAtoms p⟩
  obtain ⟨A, hA, maximal⟩ := candidates.exists_max_image Finset.card nonempty
  obtain ⟨closed, connected, oneMark, hpA⟩ := (Finset.mem_filter.mp hA).2
  have missing : ∃ q ∈ T, q ∉ A := by
    by_contra noMissing
    have subset : T ⊆ A := by
      intro q hq
      by_contra hqA
      exact noMissing ⟨q, hq, hqA⟩
    have equal : A ∩ T = T := Finset.inter_eq_right.mpr subset
    rw [equal] at oneMark
    omega
  obtain ⟨q, _, hqA⟩ := missing
  obtain ⟨x, hxA, y, hyA, edge⟩ := exists_boundary hconn hpA hqA
  let B := A ∪ reachableAtoms r y
  have subset : A ⊆ B := Finset.subset_union_left
  have hyB : y ∈ B := Finset.mem_union_right A (self_mem_reachableAtoms y)
  have strict : A.card < B.card := Finset.card_lt_card
    ((Finset.ssubset_iff_of_subset subset).mpr ⟨y, hyB, hyA⟩)
  have closedB : Closed r B := closed.union (reachableAtoms_closed y)
  have connectedB : Connected r B := connected_union_of_edge connected
    (reachableAtoms_connected y) hxA (self_mem_reachableAtoms y) edge
  have upper : (B ∩ T).card ≤ 2 := by
    change ((A ∪ reachableAtoms r y) ∩ T).card ≤ 2
    rw [Finset.union_inter_distrib_right]
    have unionBound := Finset.card_union_le (A ∩ T) (reachableAtoms r y ∩ T)
    have reachableBound := small y
    omega
  have lower : 2 ≤ (B ∩ T).card := by
    by_contra notTwo
    have candidate : B ∈ candidates := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, closedB, connectedB, by omega, subset hpA⟩
    have bound := maximal B candidate
    omega
  exact ⟨B, closedB, connectedB, Nat.le_antisymm upper lower⟩

/-- A finite connected DAG with at least two marks and successor capacity
two has a connected successor-closed carrier with exactly two marks. -/
theorem exists_two_marked_closed (r : α → α → Prop)
    (hacyclic : ∀ a, ¬ Relation.TransGen r a a) (T : Finset α)
    (hconn : ∀ a b, Relation.EqvGen r a b) (hT : 2 ≤ T.card)
    (hbranch : ∀ a, (successors r a).card + (if a ∈ T then 1 else 0) ≤ 2) :
    ∃ A : Finset α, Closed r A ∧ Connected r A ∧ (A ∩ T).card = 2 := by
  by_cases hex : ∃ a, 2 ≤ (reachableAtoms r a ∩ T).card
  · obtain ⟨a, exactlyTwo⟩ := exists_two_marked_reachable hacyclic T hbranch hex
    exact ⟨reachableAtoms r a, reachableAtoms_closed a, reachableAtoms_connected a, exactlyTwo⟩
  · apply exists_two_marked_closed_of_small_reachable T hconn hT
    intro a
    have notTwo : ¬ 2 ≤ (reachableAtoms r a ∩ T).card := fun h => hex ⟨a, h⟩
    omega

end Boltzmann.Molecule.FiniteMarkedSelection
