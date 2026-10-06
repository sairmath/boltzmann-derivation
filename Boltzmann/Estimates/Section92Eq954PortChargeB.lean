module

public import Boltzmann.Molecule.Cutting.CutSequenceInvariants
public import Boltzmann.Molecule.Cutting.CutDirection
public import Boltzmann.Molecule.Cutting.OvOrder

/-!
# The port charge `2·#fixed + #bond` after cutting, for (9.54)

Locked arXiv:2408.07818v3, proof of (9.53), Part 1 (printed pp. 85–86): the
quantity `3|M| − |E*|` does not change under cutting ("it can be directly
verified using Definition 8.3 (2)"), Definition 7.3 (`E*`: bonds and free ends,
p. 64) and Definition 8.3 (p. 68).

At an atom with four ports, a free end weighs `0`, a fixed end `2` and a bond
port `1` in `2·#fixed + #bond`; a component `X` has
`2 (3|X| − |E*(X)|) = (2·#fixed(X) + #bond ports(X)) − 2|X|`
(four ports per atom). This module proves the cut half of the monovariant in
the direction (9.54) uses: on a cut molecule reached from a FULL molecule `M`
by legal cuts, the total charge of all components is at most `2 · #bond(M)`.

The count is made per maximal ov-segment `σ`. A component that is broken on
`σ` (Definition 8.3(2b)) charges at most `2` per atom of `σ` (a fixed end at a
C-atom, the fixed end of the simple pair at an O-atom). A component that is
not broken on `σ` carries bonds only between its consecutive atoms of `σ`
(Definition 8.3(2a)): its lowest atom has no bond below and its highest none
above, so it charges at most `2 (#atoms on σ − 1)`. By
`CutMolecule.DeadWitnessed` (proved for every legal run in
`CutSequenceInvariants`), the first component meeting `σ` is not broken on
`σ`, so the total charge on `σ` is at most `2 (#atoms of σ − 1)`; and
`#atoms of σ ≤ #bonds of σ + 1`, because only the lowest atom of `σ` has no
bond of `σ` below it.

## Main statement

* `sum_charge_le_two_mul_card_bondEdges`: for a cut molecule with pairwise
  disjoint components covering all atoms and with `DeadWitnessed`, of a full
  well-formed incidence, `(mol.map charge).sum ≤ 2 · #bondEdges`.

No estimate is asserted; deletion, the initial bound and the elementary values
are in `Section92Eq954MonovariantB`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.Eq954

open Classical
open scoped BigOperators

noncomputable section

variable {M : RawIncidence}

/-! ## The charge of one port form -/

/-- The weight of a port form in `2·#fixed + #bond`: a fixed end weighs `2`, a
bond port `1`, a free end and an empty end `0`. -/
def formCharge : EdgeForm → ℕ
  | .bond => 1
  | .nonemptyEnd .fixed => 2
  | .nonemptyEnd .free => 0
  | .emptyEnd => 0

theorem formCharge_brokenForm (p : M.Port) :
    formCharge (CutComponent.brokenForm M p) =
      if M.atomKind (M.portAtom p) = .C ∨ M.portSide p = .bottom then 2 else 0 := by
  unfold CutComponent.brokenForm
  by_cases hC : M.atomKind (M.portAtom p) = .C
  · simp [hC, formCharge]
  · by_cases hside : M.portSide p = .bottom
    · simp [hC, hside, formCharge]
    · simp [hC, hside, formCharge]

/-- In a full molecule the outer form of a port carries no fixed end and no
bond, so it weighs nothing. -/
theorem formCharge_outerForm (hfull : M.IsFull) (p : M.Port) :
    formCharge (CutComponent.outerForm M p) = 0 := by
  unfold CutComponent.outerForm
  cases hform : M.edgeForm (M.portEdge p) with
  | bond => simp [formCharge]
  | nonemptyEnd status =>
      cases status with
      | free => simp [formCharge]
      | fixed => exact absurd hform ((M.isFull_iff_no_fixedEnd.mp hfull) _)
  | emptyEnd => simp [formCharge]

theorem formCharge_portForm_of_live (hfull : M.IsFull) (X : M.CutComponent) {p : M.Port}
    (hlive : ¬ X.dead (M.portEdge p)) :
    formCharge (X.portForm p) = if X.Continues p then 1 else 0 := by
  by_cases hc : X.Continues p
  · rw [X.portForm_of_continues hlive hc, ite_eq_left hc]
    rfl
  · rw [X.portForm_of_outer hlive hc, ite_eq_right hc, formCharge_outerForm hfull]

/-! ## Ports of one atom on one maximal ov-segment -/

/-- The ports of the atom `a` on the maximal ov-segment of the edge `e`. -/
def segPortsAt (M : RawIncidence) (e : M.Edge) (a : M.Atom) : Finset M.Port :=
  (M.portsAtAtom a).filter fun p => M.SameMaximalOvSegment e (M.portEdge p)

theorem mem_segPortsAt {e : M.Edge} {a : M.Atom} {p : M.Port} :
    p ∈ segPortsAt M e a ↔ M.portAtom p = a ∧ M.SameMaximalOvSegment e (M.portEdge p) := by
  simp [segPortsAt]

/-- An atom carries at most one port of a maximal ov-segment that is a C-atom
port or a bottom port: a C-atom never has both a bottom and a top port of one
segment, and an atom has at most one port per side and particle line. -/
theorem card_fixedSegPorts_le_one (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (e : M.Edge) (a : M.Atom) :
    ((segPortsAt M e a).filter fun p =>
      M.atomKind (M.portAtom p) = .C ∨ M.portSide p = .bottom).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro p hp q hq
  rw [Finset.mem_filter, mem_segPortsAt] at hp hq
  obtain ⟨⟨hpa, hpe⟩, hpk⟩ := hp
  obtain ⟨⟨hqa, hqe⟩, hqk⟩ := hq
  have hpq : M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q) :=
    M.sameMaximalOvSegment_trans (M.sameMaximalOvSegment_symm hpe) hqe
  have hline := M.lineOfEdge_eq_of_sameMaximalOvSegment hpq
  have hatom : M.portAtom p = M.portAtom q := hpa.trans hqa.symm
  by_cases hC : M.atomKind (M.portAtom p) = .C
  · by_cases hside : M.portSide p = M.portSide q
    · exact M.port_eq_of_same_atom_side_line hpath hacyclic hatom hside hline
    · exfalso
      cases hps : M.portSide p with
      | bottom =>
          have hqs : M.portSide q = .top := by
            cases hqs : M.portSide q with
            | bottom => exact absurd (hps.trans hqs.symm) hside
            | top => rfl
          exact M.not_both_sides_on_segment_of_cAtom hpath hacyclic hatom hC hps hqs hpq
      | top =>
          have hqs : M.portSide q = .bottom := by
            cases hqs : M.portSide q with
            | bottom => rfl
            | top => exact absurd (hps.trans hqs.symm) hside
          have hC' : M.atomKind (M.portAtom q) = .C := by rw [← hatom]; exact hC
          exact M.not_both_sides_on_segment_of_cAtom hpath hacyclic hatom.symm hC' hqs hps
            (M.sameMaximalOvSegment_symm hpq)
  · have hpb : M.portSide p = .bottom := hpk.resolve_left hC
    have hC' : ¬ M.atomKind (M.portAtom q) = .C := by rw [← hatom]; exact hC
    have hqb : M.portSide q = .bottom := hqk.resolve_left hC'
    exact M.port_eq_of_same_atom_side_line hpath hacyclic hatom (hpb.trans hqb.symm) hline

/-- An atom carries at most one port of a maximal ov-segment on each side. -/
theorem card_sideSegPorts_le_one (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (e : M.Edge) (a : M.Atom) (P : M.Port → Prop) [DecidablePred P] (side : Side)
    (hP : ∀ p, P p → M.portSide p = side) :
    ((segPortsAt M e a).filter P).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro p hp q hq
  rw [Finset.mem_filter, mem_segPortsAt] at hp hq
  obtain ⟨⟨hpa, hpe⟩, hpP⟩ := hp
  obtain ⟨⟨hqa, hqe⟩, hqP⟩ := hq
  have hpq : M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q) :=
    M.sameMaximalOvSegment_trans (M.sameMaximalOvSegment_symm hpe) hqe
  exact M.port_eq_of_same_atom_side_line hpath hacyclic (hpa.trans hqa.symm)
    ((hP p hpP).trans (hP q hqP).symm) (M.lineOfEdge_eq_of_sameMaximalOvSegment hpq)

/-! ## The charge of one atom on one maximal ov-segment -/

/-- The charge that the component `X` carries at the atom `a` on the maximal
ov-segment of `e`. -/
def atomCharge (X : M.CutComponent) (e : M.Edge) (a : M.Atom) : ℕ :=
  ∑ p ∈ segPortsAt M e a, formCharge (X.portForm p)

/-- **A component broken on a segment charges at most `2` per atom**: the
fixed end of Definition 8.3(2b) at a C-atom, or the fixed end of the simple
pair at an O-atom. -/
theorem atomCharge_le_of_dead (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (X : M.CutComponent) {e : M.Edge} (hdead : X.dead e) (a : M.Atom) :
    atomCharge X e a ≤ 2 := by
  have hform : ∀ p ∈ segPortsAt M e a, formCharge (X.portForm p) =
      if M.atomKind (M.portAtom p) = .C ∨ M.portSide p = .bottom then 2 else 0 := by
    intro p hp
    have hpe := (mem_segPortsAt.mp hp).2
    rw [X.portForm_of_dead (X.dead_congr hpe hdead), formCharge_brokenForm]
  unfold atomCharge
  rw [Finset.sum_congr rfl hform, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, smul_eq_mul]
  exact (Nat.mul_le_mul_right 2 (card_fixedSegPorts_le_one hpath hacyclic e a)).trans
    (by norm_num)

/-- The bottom ports of a live component that continue along the segment: at
most one, and only if the component has an atom of the segment below. -/
theorem card_live_bottom_le (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (X : M.CutComponent) (e : M.Edge) (a : M.Atom) :
    ((segPortsAt M e a).filter fun p => X.Continues p ∧ M.portSide p = .bottom).card ≤
      if ∃ b ∈ X.atoms ∩ M.segmentAtoms e, M.Precedes b a then 1 else 0 := by
  by_cases h : ∃ b ∈ X.atoms ∩ M.segmentAtoms e, M.Precedes b a
  · rw [ite_eq_left h]
    exact card_sideSegPorts_le_one hpath hacyclic e a
      (fun p => X.Continues p ∧ M.portSide p = .bottom) .bottom fun _ hp => hp.2
  · rw [ite_eq_right h, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro p hp ⟨⟨b, hbX, _, hsees⟩, hside⟩
    obtain ⟨hpa, hpe⟩ := mem_segPortsAt.mp hp
    apply h
    refine ⟨b, Finset.mem_inter.mpr ⟨hbX, ?_⟩, ?_⟩
    · rw [M.segmentAtoms_congr hpe]
      exact M.mem_segmentAtoms_of_seesAtom hsees
    · rw [← hpa]
      exact M.precedes_of_ovParent hpath (M.ovParent_of_seesAtom_bottom hside hsees)

/-- The top ports of a live component that continue along the segment: at most
one, and only if the component has an atom of the segment above. -/
theorem card_live_top_le (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (X : M.CutComponent) (e : M.Edge) (a : M.Atom) :
    ((segPortsAt M e a).filter fun p => X.Continues p ∧ ¬ M.portSide p = .bottom).card ≤
      if ∃ b ∈ X.atoms ∩ M.segmentAtoms e, M.Precedes a b then 1 else 0 := by
  have htop : ∀ p : M.Port, ¬ M.portSide p = .bottom → M.portSide p = .top := by
    intro p hp
    cases hs : M.portSide p with
    | bottom => exact absurd hs hp
    | top => rfl
  by_cases h : ∃ b ∈ X.atoms ∩ M.segmentAtoms e, M.Precedes a b
  · rw [ite_eq_left h]
    exact card_sideSegPorts_le_one hpath hacyclic e a
      (fun p => X.Continues p ∧ ¬ M.portSide p = .bottom) .top fun p hp => htop p hp.2
  · rw [ite_eq_right h, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro p hp ⟨⟨b, hbX, _, hsees⟩, hside⟩
    obtain ⟨hpa, hpe⟩ := mem_segPortsAt.mp hp
    apply h
    refine ⟨b, Finset.mem_inter.mpr ⟨hbX, ?_⟩, ?_⟩
    · rw [M.segmentAtoms_congr hpe]
      exact M.mem_segmentAtoms_of_seesAtom hsees
    · rw [← hpa]
      exact M.precedes_of_ovParent hpath (M.ovParent_of_seesAtom_top (htop p hside) hsees)

/-- **A component not broken on a segment charges only its bonds along it**
(Definition 8.3(2a)): at an atom, one bond below if the component has an atom
of the segment below, and one above if it has one above. -/
theorem atomCharge_le_of_live (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hfull : M.IsFull) (X : M.CutComponent) {e : M.Edge} (hlive : ¬ X.dead e) (a : M.Atom) :
    atomCharge X e a ≤
      (if ∃ b ∈ X.atoms ∩ M.segmentAtoms e, M.Precedes b a then 1 else 0) +
        (if ∃ b ∈ X.atoms ∩ M.segmentAtoms e, M.Precedes a b then 1 else 0) := by
  have hform : ∀ p ∈ segPortsAt M e a, formCharge (X.portForm p) =
      if X.Continues p then 1 else 0 := by
    intro p hp
    have hpe := (mem_segPortsAt.mp hp).2
    refine formCharge_portForm_of_live hfull X ?_
    intro hd
    exact hlive (X.dead_congr (M.sameMaximalOvSegment_symm hpe) hd)
  unfold atomCharge
  rw [Finset.sum_congr rfl hform, Finset.sum_boole, Nat.cast_id]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (segPortsAt M e a).filter fun p => X.Continues p) (fun p => M.portSide p = .bottom)
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit
  have h1 := card_live_bottom_le hpath hacyclic X e a
  have h2 := card_live_top_le hpath hacyclic X e a
  omega

/-! ## The charge of one component on one maximal ov-segment -/

/-- The charge that the component `X` carries on the maximal ov-segment of `e`. -/
def segCharge (X : M.CutComponent) (e : M.Edge) : ℕ :=
  ∑ a ∈ X.atoms, atomCharge X e a

theorem atomCharge_eq_zero_of_not_mem (X : M.CutComponent) {e : M.Edge} {a : M.Atom}
    (ha : a ∉ M.segmentAtoms e) : atomCharge X e a = 0 := by
  unfold atomCharge
  apply Finset.sum_eq_zero
  intro p hp
  exfalso
  obtain ⟨hpa, hpe⟩ := mem_segPortsAt.mp hp
  exact ha ((M.mem_segmentAtoms e a).mpr ⟨p, hpa, hpe⟩)

theorem segCharge_eq_sum_inter (X : M.CutComponent) (e : M.Edge) :
    segCharge X e = ∑ a ∈ X.atoms ∩ M.segmentAtoms e, atomCharge X e a := by
  unfold segCharge
  refine (Finset.sum_subset Finset.inter_subset_left ?_).symm
  intro a ha hnot
  exact atomCharge_eq_zero_of_not_mem X fun h => hnot (Finset.mem_inter.mpr ⟨ha, h⟩)

/-- In a nonempty finite set of atoms, some atom has no atom of the set below
it, since `Precedes` is a strict order. -/
theorem sum_exists_below_add_one_le (hacyclic : M.ParentAcyclic) {S : Finset M.Atom}
    (hS : S.Nonempty) :
    (∑ a ∈ S, if ∃ b ∈ S, M.Precedes b a then 1 else 0) + 1 ≤ S.card := by
  haveI : IsTrans M.Atom fun x y => M.Precedes x y :=
    ⟨fun _ _ _ hab hbc => Relation.TransGen.trans hbc hab⟩
  haveI : Std.Irrefl fun x y : M.Atom => M.Precedes x y := ⟨fun a h => hacyclic a h⟩
  obtain ⟨m, hm, hmin⟩ :=
    (Finite.wellFounded_of_trans_of_irrefl fun x y : M.Atom => M.Precedes x y).has_min
      (S : Set M.Atom) (Finset.coe_nonempty.mpr hS)
  rw [← Finset.add_sum_erase S _ hm, ite_eq_right (by
    rintro ⟨b, hb, hbm⟩
    exact hmin b hb hbm)]
  have hle : (∑ a ∈ S.erase m, if ∃ b ∈ S, M.Precedes b a then 1 else 0) ≤
      ∑ _a ∈ S.erase m, 1 :=
    Finset.sum_le_sum fun a _ => by split_ifs <;> omega
  rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hm] at hle
  have hpos := Finset.card_pos.mpr hS
  omega

/-- In a nonempty finite set of atoms, some atom has no atom of the set above
it. -/
theorem sum_exists_above_add_one_le (hacyclic : M.ParentAcyclic) {S : Finset M.Atom}
    (hS : S.Nonempty) :
    (∑ a ∈ S, if ∃ b ∈ S, M.Precedes a b then 1 else 0) + 1 ≤ S.card := by
  haveI : IsTrans M.Atom fun x y => M.Precedes y x :=
    ⟨fun _ _ _ hab hbc => Relation.TransGen.trans hab hbc⟩
  haveI : Std.Irrefl fun x y : M.Atom => M.Precedes y x := ⟨fun a h => hacyclic a h⟩
  obtain ⟨m, hm, hmax⟩ :=
    (Finite.wellFounded_of_trans_of_irrefl fun x y : M.Atom => M.Precedes y x).has_min
      (S : Set M.Atom) (Finset.coe_nonempty.mpr hS)
  rw [← Finset.add_sum_erase S _ hm, ite_eq_right (by
    rintro ⟨b, hb, hmb⟩
    exact hmax b hb hmb)]
  have hle : (∑ a ∈ S.erase m, if ∃ b ∈ S, M.Precedes a b then 1 else 0) ≤
      ∑ _a ∈ S.erase m, 1 :=
    Finset.sum_le_sum fun a _ => by split_ifs <;> omega
  rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hm] at hle
  have hpos := Finset.card_pos.mpr hS
  omega

/-- **The charge of one component on one segment.** A broken component charges
at most `2` per atom of the segment; a live component meeting the segment at
most `2 (#atoms on it − 1)`. -/
theorem segCharge_add_two_le (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hfull : M.IsFull) (X : M.CutComponent) (e : M.Edge) :
    segCharge X e +
        2 * (if ¬ X.dead e ∧ (X.atoms ∩ M.segmentAtoms e).Nonempty then 1 else 0) ≤
      2 * (X.atoms ∩ M.segmentAtoms e).card := by
  rw [segCharge_eq_sum_inter]
  by_cases hdead : X.dead e
  · rw [ite_eq_right fun h => h.1 hdead, mul_zero, add_zero]
    calc ∑ a ∈ X.atoms ∩ M.segmentAtoms e, atomCharge X e a ≤
          ∑ _a ∈ X.atoms ∩ M.segmentAtoms e, 2 :=
        Finset.sum_le_sum fun a _ => atomCharge_le_of_dead hpath hacyclic X hdead a
      _ = 2 * (X.atoms ∩ M.segmentAtoms e).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · by_cases hS : (X.atoms ∩ M.segmentAtoms e).Nonempty
    · rw [ite_eq_left ⟨hdead, hS⟩]
      have h1 := Finset.sum_le_sum fun a (_ : a ∈ X.atoms ∩ M.segmentAtoms e) =>
        atomCharge_le_of_live hpath hacyclic hfull X hdead a
      rw [Finset.sum_add_distrib] at h1
      have h2 := sum_exists_below_add_one_le hacyclic hS
      have h3 := sum_exists_above_add_one_le hacyclic hS
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      rw [hS]
      simp

/-! ## The first component meeting a segment is not broken on it -/

/-- By `DeadWitnessed`, the component of least position meeting a segment is
not broken on it. -/
theorem exists_live_meeting (mol : M.CutMolecule) (hwit : mol.DeadWitnessed)
    (hcover : ∀ a : M.Atom, ∃ X ∈ mol, a ∈ X.atoms) {e : M.Edge}
    (hne : (M.segmentAtoms e).Nonempty) :
    ∃ X ∈ mol, ¬ X.dead e ∧ (X.atoms ∩ M.segmentAtoms e).Nonempty := by
  have hex : ∃ i : ℕ, ∃ X : M.CutComponent, mol[i]? = some X ∧
      ∃ a ∈ M.segmentAtoms e, a ∈ X.atoms := by
    obtain ⟨a, ha⟩ := hne
    obtain ⟨X, hX, haX⟩ := hcover a
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hX
    exact ⟨i, X, hi, a, ha, haX⟩
  obtain ⟨X, hX, a, ha, haX⟩ := Nat.find_spec hex
  refine ⟨X, List.mem_of_getElem? hX, ?_, ⟨a, Finset.mem_inter.mpr ⟨haX, ha⟩⟩⟩
  intro hdead
  obtain ⟨k, hk, Y, hY, b, hb, hbY⟩ := hwit _ X hX e hdead
  exact Nat.find_min hex hk ⟨Y, hY, b, hb, hbY⟩

/-- The atoms of pairwise disjoint components meet a set in at most its size. -/
theorem sum_card_inter_le (mol : M.CutMolecule)
    (hpair : mol.Pairwise fun X Y => Disjoint X.atoms Y.atoms) (A : Finset M.Atom) :
    (mol.map fun X => (X.atoms ∩ A).card).sum ≤ A.card := by
  induction mol generalizing A with
  | nil => simp
  | cons X rest ih =>
      rw [List.pairwise_cons] at hpair
      have hrest : (rest.map fun Y => (Y.atoms ∩ A).card) =
          rest.map fun Y => (Y.atoms ∩ (A \ X.atoms)).card := by
        apply List.map_congr_left
        intro Y hY
        congr 1
        ext b
        simp only [Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro ⟨hbY, hbA⟩
          exact ⟨hbY, hbA, fun hbX => Finset.disjoint_left.mp (hpair.1 Y hY) hbX hbY⟩
        · rintro ⟨hbY, hbA, _⟩
          exact ⟨hbY, hbA⟩
      rw [List.map_cons, List.sum_cons, hrest]
      have hih := ih hpair.2 (A \ X.atoms)
      have hsplit := Finset.card_inter_add_card_sdiff A X.atoms
      rw [Finset.inter_comm] at hsplit
      omega

/-! ## Only the lowest atom of a segment has no bond of the segment below -/

/-- The atom `a` has a bottom port on the segment of `e` whose edge is a bond. -/
def HasBottomBond (M : RawIncidence) (e : M.Edge) (a : M.Atom) : Prop :=
  ∃ p : M.Port, M.portAtom p = a ∧ M.portSide p = .bottom ∧
    M.SameMaximalOvSegment e (M.portEdge p) ∧ M.edgeForm (M.portEdge p) = .bond

/-- The bonds of the maximal ov-segment of `e`. -/
def segBonds (M : RawIncidence) (e : M.Edge) : Finset M.Edge :=
  M.bondEdges.filter fun f => M.SameMaximalOvSegment e f

/-- Distinct atoms with a bottom bond on the segment have distinct bottom
bonds. -/
theorem card_hasBottomBond_le (hpath : M.LinePathWellFormed) (e : M.Edge) :
    ((M.segmentAtoms e).filter (HasBottomBond M e)).card ≤ (segBonds M e).card := by
  let g : M.Atom → M.Edge := fun a =>
    if h : HasBottomBond M e a then M.portEdge h.choose else e
  apply Finset.card_le_card_of_injOn g
  · intro a ha
    have ha' : HasBottomBond M e a := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
    obtain ⟨_, _, hseg, hbond⟩ := ha'.choose_spec
    have hg : g a = M.portEdge ha'.choose := dite_eq_left ha'
    rw [Finset.mem_coe, hg, segBonds, Finset.mem_filter, M.mem_bondEdges]
    exact ⟨hbond, hseg⟩
  · intro a ha b hb hab
    have ha' : HasBottomBond M e a := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
    have hb' : HasBottomBond M e b := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
    have hga : g a = M.portEdge ha'.choose := dite_eq_left ha'
    have hgb : g b = M.portEdge hb'.choose := dite_eq_left hb'
    rw [hga, hgb] at hab
    obtain ⟨hpa, hps, _, _⟩ := ha'.choose_spec
    obtain ⟨hqa, hqs, _, _⟩ := hb'.choose_spec
    have hpq := M.eq_of_portEdge_eq_of_portSide_eq hpath hab (hps.trans hqs.symm)
    rw [← hpa, ← hqa, hpq]

/-- An atom of the segment without a bottom bond of the segment carries a port
of the segment on an edge with no O-serial predecessor, and that edge is an end
when the port is a bottom port. -/
theorem exists_sourcePort (hpath : M.LinePathWellFormed) {e : M.Edge} {a : M.Atom}
    (ha : a ∈ M.segmentAtoms e) (hnot : ¬ HasBottomBond M e a) :
    ∃ p : M.Port, M.portAtom p = a ∧ M.SameMaximalOvSegment e (M.portEdge p) ∧
      (¬ ∃ g, M.OSerialNext g (M.portEdge p)) ∧
      (M.portSide p = .bottom → ∃ status, M.edgeForm (M.portEdge p) = .nonemptyEnd status) := by
  obtain ⟨p0, hp0a, hp0e⟩ := (M.mem_segmentAtoms e a).mp ha
  have bottomCase : ∀ q : M.Port, M.portAtom q = a → M.portSide q = .bottom →
      M.SameMaximalOvSegment e (M.portEdge q) →
      ∃ p : M.Port, M.portAtom p = a ∧ M.SameMaximalOvSegment e (M.portEdge p) ∧
        (¬ ∃ g, M.OSerialNext g (M.portEdge p)) ∧
        (M.portSide p = .bottom →
          ∃ status, M.edgeForm (M.portEdge p) = .nonemptyEnd status) := by
    intro q hqa hqs hqe
    have hnb : M.edgeForm (M.portEdge q) ≠ .bond := fun hb => hnot ⟨q, hqa, hqs, hqe, hb⟩
    have hne : M.edgeForm (M.portEdge q) ≠ .emptyEnd := M.edgeForm_portEdge_ne_emptyEnd hpath q
    obtain ⟨status, hstatus⟩ : ∃ status, M.edgeForm (M.portEdge q) = .nonemptyEnd status := by
      cases h : M.edgeForm (M.portEdge q) with
      | bond => exact absurd h hnb
      | nonemptyEnd s => exact ⟨s, rfl⟩
      | emptyEnd => exact absurd h hne
    refine ⟨q, hqa, hqe, ?_, fun _ => ⟨status, hstatus⟩⟩
    rintro ⟨g, o, _, hserial⟩
    obtain ⟨r, _, hrs, hre⟩ := M.exists_port_of_edgeAtAtomOnSide hserial.2.1
    have hrq : r = q := M.nonemptyEnd_unique_port hpath hstatus hre rfl
    rw [hrq, hqs] at hrs
    exact Side.noConfusion hrs
  cases hside : M.portSide p0 with
  | bottom => exact bottomCase p0 hp0a hside hp0e
  | top =>
      by_cases hO : M.atomKind a = .O
      · obtain ⟨q, hq⟩ := M.exists_serialPartner hpath p0
        have hqs : M.portSide q = .bottom := by
          cases h : M.portSide q with
          | bottom => rfl
          | top => exact absurd (hside.trans h.symm) hq.2.1
        have hO' : M.atomKind (M.portAtom p0) = .O := by rw [hp0a]; exact hO
        have hseg := M.sameMaximalOvSegment_of_serialPortsAt hO' hq
        exact bottomCase q (hq.1.symm.trans hp0a) hqs (M.sameMaximalOvSegment_trans hp0e hseg)
      · refine ⟨p0, hp0a, hp0e, ?_, fun h => absurd (hside.symm.trans h) (by decide)⟩
        rintro ⟨g, o, hoO, hserial⟩
        have hp0top : M.EdgeAtAtomOnSide a .top (M.portEdge p0) :=
          (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p0, hp0a, hside, rfl⟩
        have hoa : o = a := hpath.eq_atom_of_edgeAtAtomOnSide hserial.2.1 hp0top
        rw [hoa] at hoO
        exact hO hoO

/-- At most one atom of a segment has no bottom bond of the segment: it sits on
the unique edge of the segment without an O-serial predecessor. -/
theorem card_not_hasBottomBond_le_one (hpath : M.LinePathWellFormed) (e : M.Edge) :
    ((M.segmentAtoms e).filter fun a => ¬ HasBottomBond M e a).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  rw [Finset.mem_filter] at ha hb
  obtain ⟨p, hpa, hpe, hpn, hpend⟩ := exists_sourcePort hpath ha.1 ha.2
  obtain ⟨q, hqa, hqe, hqn, hqend⟩ := exists_sourcePort hpath hb.1 hb.2
  have hpq : M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q) :=
    M.sameMaximalOvSegment_trans (M.sameMaximalOvSegment_symm hpe) hqe
  have hedge : M.portEdge p = M.portEdge q := by
    rcases M.reflTransGen_oSerialNext_total hpath hpq with h | h
    · rcases Relation.ReflTransGen.cases_tail h with h' | ⟨c, _, hc⟩
      · exact h'.symm
      · exact absurd ⟨c, hc⟩ hqn
    · rcases Relation.ReflTransGen.cases_tail h with h' | ⟨c, _, hc⟩
      · exact h'
      · exact absurd ⟨c, hc⟩ hpn
  by_cases hside : M.portSide p = M.portSide q
  · have := M.eq_of_portEdge_eq_of_portSide_eq hpath hedge hside
    rw [← hpa, ← hqa, this]
  · exfalso
    cases hps : M.portSide p with
    | bottom =>
        obtain ⟨status, hstatus⟩ := hpend hps
        have := M.nonemptyEnd_unique_port hpath hstatus rfl hedge.symm
        exact hside (congrArg M.portSide this)
    | top =>
        have hqs : M.portSide q = .bottom := by
          cases h : M.portSide q with
          | bottom => rfl
          | top => exact absurd (hps.trans h.symm) hside
        obtain ⟨status, hstatus⟩ := hqend hqs
        have := M.nonemptyEnd_unique_port hpath hstatus hedge rfl
        exact hside (congrArg M.portSide this)

/-- **A segment has at most one more atom than bonds.** -/
theorem card_segmentAtoms_le (hpath : M.LinePathWellFormed) (e : M.Edge) :
    (M.segmentAtoms e).card ≤ (segBonds M e).card + 1 := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := M.segmentAtoms e)
    (HasBottomBond M e)
  have h1 := card_hasBottomBond_le hpath e
  have h2 := card_not_hasBottomBond_le_one hpath e
  omega

/-! ## The charge of all components on one segment -/

/-- **The cut molecule charges each maximal ov-segment at most twice its
bonds.** -/
theorem sum_segCharge_le (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hfull : M.IsFull) (mol : M.CutMolecule)
    (hpair : mol.Pairwise fun X Y => Disjoint X.atoms Y.atoms) (hwit : mol.DeadWitnessed)
    (hcover : ∀ a : M.Atom, ∃ X ∈ mol, a ∈ X.atoms) (e : M.Edge) :
    (mol.map fun X => segCharge X e).sum ≤ 2 * (segBonds M e).card := by
  have hcomp := List.sum_le_sum (l := mol) fun X _ =>
    segCharge_add_two_le hpath hacyclic hfull X e
  rw [List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left] at hcomp
  have hdisj := sum_card_inter_le mol hpair (M.segmentAtoms e)
  by_cases hne : (M.segmentAtoms e).Nonempty
  · obtain ⟨X, hX, hlive, hmeet⟩ := exists_live_meeting mol hwit hcover hne
    have hone : 1 ≤ (mol.map fun Y =>
        if ¬ Y.dead e ∧ (Y.atoms ∩ M.segmentAtoms e).Nonempty then 1 else 0).sum := by
      have hmem := List.le_sum_of_mem (List.mem_map_of_mem (f := fun Y : M.CutComponent =>
        if ¬ Y.dead e ∧ (Y.atoms ∩ M.segmentAtoms e).Nonempty then 1 else 0) hX)
      rw [ite_eq_left ⟨hlive, hmeet⟩] at hmem
      exact hmem
    have hF4 := card_segmentAtoms_le hpath e
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hzero : (M.segmentAtoms e).card = 0 := by rw [hne, Finset.card_empty]
    omega

/-! ## The total charge of a cut molecule -/

/-- The total charge of a component: every port of every one of its atoms. -/
def charge (X : M.CutComponent) : ℕ :=
  ∑ a ∈ X.atoms, ∑ p ∈ M.portsAtAtom a, formCharge (X.portForm p)

/-- A finite sum inside a list sum commutes with it. -/
theorem list_sum_finset_sum {α β : Type*} (l : List α) (t : Finset β) (f : α → β → ℕ) :
    (l.map fun x => ∑ b ∈ t, f x b).sum = ∑ b ∈ t, (l.map fun x => f x b).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
      simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

/-- The charge of a component splits over the maximal ov-segments. -/
theorem charge_eq_sum_segments (X : M.CutComponent) :
    charge X = ∑ σ ∈ M.maximalOvSegments, ∑ a ∈ X.atoms,
      ∑ p ∈ (M.portsAtAtom a).filter (fun p => M.maximalOvSegmentEdges (M.portEdge p) = σ),
        formCharge (X.portForm p) := by
  unfold charge
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  exact (Finset.sum_fiberwise_of_maps_to
    (g := fun p => M.maximalOvSegmentEdges (M.portEdge p))
    (fun p _ => M.maximalOvSegmentEdges_mem_maximalOvSegments _) _).symm

/-- **The cut half of the monovariant of (9.54).** On a cut molecule of a full
molecule whose components are pairwise disjoint, cover all atoms and satisfy
`DeadWitnessed` (every legal run from the whole molecule), the total charge
`2·#fixed + #bond` of the components is at most `2 · #bond` of the molecule. -/
theorem sum_charge_le_two_mul_card_bondEdges (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hfull : M.IsFull) (mol : M.CutMolecule)
    (hpair : mol.Pairwise fun X Y => Disjoint X.atoms Y.atoms) (hwit : mol.DeadWitnessed)
    (hcover : ∀ a : M.Atom, ∃ X ∈ mol, a ∈ X.atoms) :
    (mol.map charge).sum ≤ 2 * M.bondEdges.card := by
  have hcharge : (mol.map charge).sum = (mol.map fun X => ∑ σ ∈ M.maximalOvSegments,
      ∑ a ∈ X.atoms, ∑ p ∈ (M.portsAtAtom a).filter
        (fun p => M.maximalOvSegmentEdges (M.portEdge p) = σ), formCharge (X.portForm p)).sum := by
    congr 1
    exact List.map_congr_left fun X _ => charge_eq_sum_segments X
  rw [hcharge, list_sum_finset_sum]
  have hbonds : M.bondEdges.card = ∑ σ ∈ M.maximalOvSegments,
      (M.bondEdges.filter fun f => M.maximalOvSegmentEdges f = σ).card :=
    Finset.card_eq_sum_card_fiberwise fun f _ => M.maximalOvSegmentEdges_mem_maximalOvSegments f
  rw [hbonds, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro σ hσ
  obtain ⟨e0, rfl⟩ := (M.mem_maximalOvSegments σ).mp hσ
  have hports : ∀ a : M.Atom, (M.portsAtAtom a).filter
      (fun p => M.maximalOvSegmentEdges (M.portEdge p) = M.maximalOvSegmentEdges e0) =
        segPortsAt M e0 a := by
    intro a
    unfold segPortsAt
    apply Finset.filter_congr
    intro p _
    rw [M.maximalOvSegmentEdges_eq_iff]
    exact ⟨M.sameMaximalOvSegment_symm, M.sameMaximalOvSegment_symm⟩
  have hX : (mol.map fun X => ∑ a ∈ X.atoms, ∑ p ∈ (M.portsAtAtom a).filter
      (fun p => M.maximalOvSegmentEdges (M.portEdge p) = M.maximalOvSegmentEdges e0),
        formCharge (X.portForm p)) = mol.map fun X => segCharge X e0 := by
    apply List.map_congr_left
    intro X _
    unfold segCharge atomCharge
    apply Finset.sum_congr rfl
    intro a _
    rw [hports a]
  have hB : (M.bondEdges.filter fun f => M.maximalOvSegmentEdges f = M.maximalOvSegmentEdges e0) =
      segBonds M e0 := by
    unfold segBonds
    apply Finset.filter_congr
    intro f _
    rw [M.maximalOvSegmentEdges_eq_iff]
    exact ⟨M.sameMaximalOvSegment_symm, M.sameMaximalOvSegment_symm⟩
  rw [hX, hB]
  exact sum_segCharge_le hpath hacyclic hfull mol hpair hwit hcover e0

end

end Boltzmann.Molecule.RawIncidence.Eq954
