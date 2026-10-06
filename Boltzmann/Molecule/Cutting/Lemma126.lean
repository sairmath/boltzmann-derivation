module

public import Boltzmann.Molecule.Cutting.CutSequenceInvariants
public import Boltzmann.Molecule.Cutting.StrongDegeneracy
public import Boltzmann.Molecule.Cutting.OvOrder
public import Boltzmann.Molecule.Cutting.CutDirection

/-!
# Lemma 12.6: non-primitive `{33A}` molecules are good after one splitting

Locked source: arXiv:2408.07818v3, Lemma 12.6 and its proof, printed
page 135:

> "For each `{33A}` molecule `{n, n′}` obtained in any cutting sequence after
> any deletion of O-atoms, if the atom pair `{n, n′}` is not primitive in `M`
> before any operation, then by splitting into 2 sub-cases, we can either
> make this `{33A}` molecule good, or cut it into a good `{3}` and a normal
> `{2}` molecule."

The proof is translated for cutting sequences on the whole molecule without
deletions (Definition 8.10 without operation (1); deletions are decision D1
of the work plan).  Two properties of the molecule class enter as named
hypotheses:

* `TimeMonotone`: on the support, the time of a parent atom is at least the
  time of its child (the ordering `t_n ≥ t_r ≥ t_{q_1} ≥ ⋯ ≥ t_{n′}` "due to
  the ov-child relations" used on page 135);
* `CycleEndsAreCAtoms`: the instance of Proposition 10.4(3) used on page
  135: the two ends of a bond closed into a single-layer cycle by a chain of
  C-atoms are C-atoms ("by Proposition 10.4 (3), we see that both `n` and `n′`
  must be C-atom").

The three cases of the printed proof are followed literally: an atom of the
segment from `n` down to `q_1` cut before `{n, n′}` (Case A), an atom of the
segment from `n′` up to `q_r` cut before (Case B), and neither (Case C, which
contradicts the `{33A}` shape).  In Cases A and B the near sub-case
`|t_n − t_{n′}| ≤ ε^υ` makes the `{3}` molecule good by Definition 9.4(3a)(i),
and the far sub-case makes `{n, n′}` good by Definition 9.4(3b).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

attribute [local instance] Classical.propDecidable

/-! ## Named hypotheses -/

/-- **Time ordering along parenthood** on a support restriction. -/
def TimeMonotone {d : ℕ} (M : RawIncidence) (R : Set (Definition94Variables d M)) : Prop :=
  ∀ z ∈ R, ∀ a b : M.Atom, M.Parent a b → z.2 b ≤ z.2 a

theorem TimeMonotone.le_of_precedes {d : ℕ} {R : Set (Definition94Variables d M)}
    (h : TimeMonotone M R) {z : Definition94Variables d M} (hz : z ∈ R) {a b : M.Atom}
    (hab : M.Precedes b a) : z.2 b ≤ z.2 a := by
  induction hab with
  | single hp => exact h z hz _ _ hp
  | tail _ hp ih => exact (h z hz _ _ hp).trans ih

/-- A chain of C-atoms descending by ov-childhood from `n` to `n′`, the
negation of the last clause of primitivity in Definition 12.4. -/
def CChainFrom (M : RawIncidence) (n n' : M.Atom) : Prop :=
  ∃ chain : List M.Atom, chain ≠ [] ∧ (∀ q ∈ chain, M.atomKind q = .C) ∧
    List.IsChain M.OvParent (n :: chain ++ [n'])

/-- **Proposition 10.4(3), the instance used by Lemma 12.6:** the two ends of
a bond closed into a single-layer cycle by a chain of C-atoms are C-atoms. -/
def CycleEndsAreCAtoms (M : RawIncidence) (layers : LayerData M) : Prop :=
  ∀ n n' : M.Atom, layers.atomLayer n = layers.atomLayer n' → M.Parent n n' →
    M.CChainFrom n n' → M.atomKind n = .C ∧ M.atomKind n' = .C

/-! ## Segment chains -/

/-- An edge has at most one atom on a given side. -/
theorem eq_of_edgeAtAtomOnSide (M : RawIncidence) (hpath : M.LinePathWellFormed) {e : M.Edge}
    {side : Side} {a b : M.Atom} (ha : M.EdgeAtAtomOnSide a side e)
    (hb : M.EdgeAtAtomOnSide b side e) : a = b := by
  obtain ⟨p, hpa, hps, hpe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp ha
  obtain ⟨q, hqa, hqs, hqe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp hb
  suffices hpq : p = q by rw [← hpa, ← hqa, hpq]
  cases hform : M.edgeForm e with
  | bond =>
      have hone : (M.portsOfEdgeOnSide e side).card = 1 := by
        cases side
        · exact hpath.bondOrientation.bottomPort_card e hform
        · exact hpath.bondOrientation.topPort_card e hform
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hone
      have hp : p ∈ M.portsOfEdgeOnSide e side := (M.mem_portsOfEdgeOnSide _ _ _).mpr ⟨hpe, hps⟩
      have hq : q ∈ M.portsOfEdgeOnSide e side := (M.mem_portsOfEdgeOnSide _ _ _).mpr ⟨hqe, hqs⟩
      rw [hu, Finset.mem_singleton] at hp hq
      exact hp.trans hq.symm
  | nonemptyEnd status => exact M.nonemptyEnd_unique_port hpath hform hpe hqe
  | emptyEnd =>
      exfalso
      have := (M.mem_portsOfEdge e p).mpr hpe
      rw [M.portsOfEdge_eq_empty_of_emptyEnd hpath.emptyEndArity hform] at this
      exact Finset.notMem_empty p this

/-- Two serial chains ending at the same edge are comparable. -/
theorem reflTransGen_oSerialNext_comparable_of_tail (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {a b e : M.Edge}
    (ha : Relation.ReflTransGen M.OSerialNext a e) (hb : Relation.ReflTransGen M.OSerialNext b e) :
    Relation.ReflTransGen M.OSerialNext a b ∨ Relation.ReflTransGen M.OSerialNext b a := by
  induction ha generalizing b with
  | refl => exact Or.inr hb
  | tail ham hme ih =>
      rcases Relation.ReflTransGen.cases_tail hb with rfl | ⟨d, hbd, hde⟩
      · exact Or.inl (ham.tail hme)
      · have hdm := hpath.oSerialNext_left_unique hde hme
        subst hdm
        exact ih hbd

/-- Two serial chains starting at the same edge are comparable. -/
theorem reflTransGen_oSerialNext_comparable_of_head (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {a b e : M.Edge}
    (ha : Relation.ReflTransGen M.OSerialNext e a) (hb : Relation.ReflTransGen M.OSerialNext e b) :
    Relation.ReflTransGen M.OSerialNext a b ∨ Relation.ReflTransGen M.OSerialNext b a := by
  induction ha using Relation.ReflTransGen.head_induction_on generalizing b with
  | refl => exact Or.inl hb
  | head hec hca ih =>
      rcases Relation.ReflTransGen.cases_head hb with rfl | ⟨d, hed, hdb⟩
      · exact Or.inr (Relation.ReflTransGen.head hec hca)
      · have hdc := hpath.oSerialNext_right_unique hed hec
        subst hdc
        exact ih hdb

/-- The atom below the lower edge of a serial passage is an O-atom. -/
theorem atomKind_eq_O_of_oSerialNext (M : RawIncidence) (hpath : M.LinePathWellFormed)
    {c e : M.Edge} (h : M.OSerialNext c e) {q : M.Atom} (hq : M.EdgeAtAtomOnSide q .top e) :
    M.atomKind q = .O := by
  obtain ⟨o, hO, _, hoe, _⟩ := h
  rw [M.eq_of_edgeAtAtomOnSide hpath hq hoe]
  exact hO

/-- The atom above the upper edge of a serial passage is an O-atom. -/
theorem atomKind_eq_O_of_oSerialNext' (M : RawIncidence) (hpath : M.LinePathWellFormed)
    {e c : M.Edge} (h : M.OSerialNext e c) {q : M.Atom} (hq : M.EdgeAtAtomOnSide q .bottom e) :
    M.atomKind q = .O := by
  obtain ⟨o, hO, hoe, _, _⟩ := h
  rw [M.eq_of_edgeAtAtomOnSide hpath hq hoe]
  exact hO

/-- **Atoms seen from a bottom port are ordered towards its C-atom end.** -/
theorem eq_or_precedes_of_seesAtom_bottom (M : RawIncidence) (hpath : M.LinePathWellFormed)
    {p : M.Port} (hside : M.portSide p = .bottom) {r q : M.Atom} (hr : M.SeesAtom p r)
    (hq : M.SeesAtom p q) (hqC : M.atomKind q = .C) : r = q ∨ M.Precedes q r := by
  rcases hr with ⟨_, lowr, hlowr, hchainr⟩ | ⟨htop, _⟩
  swap; · rw [hside] at htop; exact absurd htop (by decide)
  rcases hq with ⟨_, lowq, hlowq, hchainq⟩ | ⟨htop, _⟩
  swap; · rw [hside] at htop; exact absurd htop (by decide)
  rcases M.reflTransGen_oSerialNext_comparable_of_tail hpath hchainq hchainr with hqr | hrq
  · rcases Relation.ReflTransGen.cases_tail hqr with rfl | ⟨c, hqc, hcr⟩
    · exact Or.inl (M.eq_of_edgeAtAtomOnSide hpath hlowr hlowq)
    · obtain ⟨o, _, hoc, hor, _⟩ := hcr
      have hor' : o = r := M.eq_of_edgeAtAtomOnSide hpath hor hlowr
      subst hor'
      exact Or.inr (M.precedes_of_chain hpath hlowq hqc hoc)
  · rcases Relation.ReflTransGen.cases_tail hrq with rfl | ⟨c, _, hcq⟩
    · exact Or.inl (M.eq_of_edgeAtAtomOnSide hpath hlowr hlowq)
    · have := M.atomKind_eq_O_of_oSerialNext hpath hcq hlowq
      rw [hqC] at this
      exact absurd this (by decide)

/-- **Atoms seen from a top port are ordered towards its C-atom end.** -/
theorem eq_or_precedes_of_seesAtom_top (M : RawIncidence) (hpath : M.LinePathWellFormed)
    {p : M.Port} (hside : M.portSide p = .top) {r q : M.Atom} (hr : M.SeesAtom p r)
    (hq : M.SeesAtom p q) (hqC : M.atomKind q = .C) : r = q ∨ M.Precedes r q := by
  rcases hr with ⟨hbot, _⟩ | ⟨_, highr, hhighr, hchainr⟩
  · rw [hside] at hbot; exact absurd hbot (by decide)
  rcases hq with ⟨hbot, _⟩ | ⟨_, highq, hhighq, hchainq⟩
  · rw [hside] at hbot; exact absurd hbot (by decide)
  rcases M.reflTransGen_oSerialNext_comparable_of_head hpath hchainr hchainq with hrq | hqr
  · rcases Relation.ReflTransGen.cases_head hrq with rfl | ⟨c, hrc, hcq⟩
    · exact Or.inl (M.eq_of_edgeAtAtomOnSide hpath hhighr hhighq)
    · obtain ⟨o, _, hor, hoc, _⟩ := hrc
      have hor' : o = r := M.eq_of_edgeAtAtomOnSide hpath hor hhighr
      subst hor'
      exact Or.inr (M.precedes_of_chain hpath hoc hcq hhighq)
  · rcases Relation.ReflTransGen.cases_head hqr with rfl | ⟨c, hqc, _⟩
    · exact Or.inl (M.eq_of_edgeAtAtomOnSide hpath hhighr hhighq)
    · have := M.atomKind_eq_O_of_oSerialNext' hpath hqc hhighq
      rw [hqC] at this
      exact absurd this (by decide)

/-- An atom seen from a bottom port precedes the port's atom. -/
theorem precedes_of_seesAtom_bottom (M : RawIncidence) (hpath : M.LinePathWellFormed)
    {p : M.Port} (hside : M.portSide p = .bottom) {r : M.Atom} (hr : M.SeesAtom p r) :
    M.Precedes r (M.portAtom p) := by
  rcases hr with ⟨_, low, hlow, hchain⟩ | ⟨htop, _⟩
  · exact M.precedes_of_chain hpath hlow hchain ⟨p, by simp [hside], rfl⟩
  · rw [hside] at htop; exact absurd htop (by decide)

/-- The port's atom precedes an atom seen from a top port. -/
theorem precedes_of_seesAtom_top (M : RawIncidence) (hpath : M.LinePathWellFormed)
    {p : M.Port} (hside : M.portSide p = .top) {r : M.Atom} (hr : M.SeesAtom p r) :
    M.Precedes (M.portAtom p) r := by
  rcases hr with ⟨hbot, _⟩ | ⟨_, high, hhigh, hchain⟩
  · rw [hside] at hbot; exact absurd hbot (by decide)
  · exact M.precedes_of_chain hpath ⟨p, by simp [hside], rfl⟩ hchain hhigh

/-! ## Chains of ov-parents -/

theorem precedes_of_isChain_ovParent (M : RawIncidence) (hpath : M.LinePathWellFormed) :
    ∀ (x : M.Atom) (l : List M.Atom), List.IsChain M.OvParent (x :: l) →
      ∀ z ∈ l, M.Precedes z x := by
  intro x l
  induction l generalizing x with
  | nil => intro _ z hz; simp at hz
  | cons y l ih =>
      intro h z hz
      have hxy : M.OvParent x y := (List.isChain_cons.mp h).1 y rfl
      have hyx : M.Precedes y x := M.precedes_of_ovParent hpath hxy
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hyx
      · exact Relation.TransGen.trans hyx (ih y (List.isChain_cons.mp h).2 z hz)

theorem exists_last_of_isChain_ovParent (M : RawIncidence) :
    ∀ (l : List M.Atom) (y : M.Atom), l ≠ [] → List.IsChain M.OvParent (l ++ [y]) →
      ∃ x ∈ l, M.OvParent x y := by
  intro l y hne h
  induction l with
  | nil => exact absurd rfl hne
  | cons x l ih =>
      cases l with
      | nil => exact ⟨x, List.mem_singleton_self x, (List.isChain_cons.mp h).1 y rfl⟩
      | cons w l =>
          obtain ⟨x', hx', hxy⟩ := ih (by simp) (List.isChain_cons.mp h).2
          exact ⟨x', List.mem_cons_of_mem x hx', hxy⟩

/-! ## Components: fixed ends -/

theorem CutComponent.outerForm_ne_fixed (M : RawIncidence) (hfull : M.IsFull) (p : M.Port) :
    CutComponent.outerForm M p ≠ .nonemptyEnd .fixed := by
  unfold CutComponent.outerForm
  cases hform : M.edgeForm (M.portEdge p) with
  | bond => exact fun h => EndStatus.noConfusion (EdgeForm.nonemptyEnd.inj h)
  | nonemptyEnd status =>
      cases status with
      | free => exact fun h => EndStatus.noConfusion (EdgeForm.nonemptyEnd.inj h)
      | fixed => exact absurd hform ((M.isFull_iff_no_fixedEnd.mp hfull) _)
  | emptyEnd => exact fun h => EdgeForm.noConfusion h

theorem CutComponent.dead_of_portForm_eq_fixed (M : RawIncidence) (hfull : M.IsFull)
    (C : M.CutComponent) {p : M.Port} (h : C.portForm p = .nonemptyEnd .fixed) :
    C.dead (M.portEdge p) := by
  by_contra hdead
  by_cases hcont : C.Continues p
  · rw [C.portForm_of_continues hdead hcont] at h
    exact EdgeForm.noConfusion h
  · rw [C.portForm_of_outer hdead hcont] at h
    exact CutComponent.outerForm_ne_fixed M hfull p h

theorem CutComponent.portForm_ne_fixed_of_not_dead (M : RawIncidence) (hfull : M.IsFull)
    (C : M.CutComponent) {p : M.Port} (h : ¬ C.dead (M.portEdge p)) :
    C.portForm p ≠ .nonemptyEnd .fixed :=
  fun hfix => h (CutComponent.dead_of_portForm_eq_fixed M hfull C hfix)

theorem CutComponent.card_fixedPortsAt_add_degree (M : RawIncidence)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts) (C : M.CutComponent)
    (a : M.Atom) : (C.fixedPortsAt a).card + C.degree a = 4 := by
  classical
  unfold CutComponent.fixedPortsAt CutComponent.degree CutComponent.nonFixedPortsAt
  rw [Finset.card_filter_add_card_filter_not, M.card_portsAtAtom_eq_four htop hbottom]

/-- Turning a single atom into a piece keeps its fixed ends. -/
theorem CutComponent.portForm_piece_singleton_eq_fixed_iff (M : RawIncidence)
    (hfull : M.IsFull) (C : M.CutComponent) {m : M.Atom} {p : M.Port} (hp : M.portAtom p = m) :
    (C.piece {m}).portForm p = .nonemptyEnd .fixed ↔ C.portForm p = .nonemptyEnd .fixed := by
  by_cases hdead : C.dead (M.portEdge p)
  · rw [(C.piece {m}).portForm_of_dead hdead, C.portForm_of_dead hdead]
  · have hnot : ¬ (C.piece {m}).Continues p := by
      rintro ⟨b, hb, hne, _⟩
      rw [CutComponent.piece_atoms, Finset.mem_singleton] at hb
      exact hne (hb.trans hp.symm)
    constructor
    · intro h
      rw [(C.piece {m}).portForm_of_outer hdead hnot] at h
      exact absurd h (CutComponent.outerForm_ne_fixed M hfull p)
    · intro h
      exact absurd h (CutComponent.portForm_ne_fixed_of_not_dead M hfull C hdead)

theorem CutComponent.fixedPortsAt_piece_singleton (M : RawIncidence) (hfull : M.IsFull)
    (C : M.CutComponent) (m : M.Atom) : (C.piece {m}).fixedPortsAt m = C.fixedPortsAt m := by
  classical
  unfold CutComponent.fixedPortsAt
  refine Finset.filter_congr fun p hp => ?_
  rw [M.mem_portsAtAtom] at hp
  exact CutComponent.portForm_piece_singleton_eq_fixed_iff M hfull C hp

theorem CutComponent.degree_piece_singleton (M : RawIncidence) (hfull : M.IsFull)
    (C : M.CutComponent) (m : M.Atom) : (C.piece {m}).degree m = C.degree m := by
  classical
  unfold CutComponent.degree CutComponent.nonFixedPortsAt
  refine congrArg Finset.card (Finset.filter_congr fun p hp => ?_)
  rw [M.mem_portsAtAtom] at hp
  rw [not_iff_not]
  exact CutComponent.portForm_piece_singleton_eq_fixed_iff M hfull C hp

/-- A fixed end of a component stays fixed in its remainders. -/
theorem CutComponent.portForm_remainder_of_fixed (M : RawIncidence) (hfull : M.IsFull)
    (C : M.CutComponent) (A : Finset M.Atom) {p : M.Port}
    (h : C.portForm p = .nonemptyEnd .fixed) :
    (C.remainder A).portForm p = .nonemptyEnd .fixed := by
  have hdead := CutComponent.dead_of_portForm_eq_fixed M hfull C h
  rw [(C.remainder A).portForm_of_dead (Or.inl hdead)]
  rw [C.portForm_of_dead hdead] at h
  exact h

/-- The bond from a C-atom to a cut atom becomes a fixed end of the remainder. -/
theorem CutComponent.portForm_remainder_eq_fixed_of_seesAtom (M : RawIncidence)
    (C : M.CutComponent) {A : Finset M.Atom} {p : M.Port} {b : M.Atom} (hb : b ∈ A)
    (hsees : M.SeesAtom p b) (hC : M.atomKind (M.portAtom p) = .C) :
    (C.remainder A).portForm p = .nonemptyEnd .fixed := by
  rw [(C.remainder A).portForm_of_dead (Or.inr ⟨b, hb, M.mem_segmentAtoms_of_seesAtom hsees⟩)]
  unfold CutComponent.brokenForm
  rw [ite_eq_left hC]

/-! ## Lemma 12.6 -/

theorem pair_eq_cases {α : Type} [DecidableEq α] {a b c d : α} (hab : a ≠ b)
    (h : ({a, b} : Finset α) = {c, d}) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha : a ∈ ({c, d} : Finset α) := h ▸ Finset.mem_insert_self a {b}
  have hb : b ∈ ({c, d} : Finset α) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  rw [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact absurd (ha.trans hb.symm) hab
  · exact Or.inl ⟨ha, hb⟩
  · exact Or.inr ⟨ha, hb⟩
  · exact absurd (ha.trans hb.symm) hab

/-- **Lemma 12.6** for cutting sequences on the whole molecule.  A `{33A}`
component `X = {n, n′}` of a sound current molecule whose bond goes from `n`
down to `n′`, with `{n, n′}` not primitive: in the far sub-case
`|t_n − t_{n′}| ≥ ε^υ` the component is a good `{33A}` molecule, and in the
near sub-case it is good or one of its atoms can be cut off as a good `{3}`
molecule leaving a `{2}` molecule. -/
theorem lemma_12_6_of_witness (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hfull : M.IsFull) {d : ℕ}
    (ctx : GoodnessContext d M) (htime : TimeMonotone M ctx.restriction)
    (h1043 : M.CycleEndsAreCAtoms ctx.layers) {mol : M.CutMolecule}
    (hsound : CutMolecule.Sound mol) {i : ℕ} {X : M.CutComponent} (hX : mol[i]? = some X)
    (h33 : X.IsThirtyThree) {m₀ k₀ : M.Atom} (hmk₀ : m₀ ≠ k₀) (hatoms₀ : X.atoms = {m₀, k₀})
    (htwoAt : (X.remainder {m₀}).IsTwoAt k₀) {n n' : M.Atom} (hatoms : X.atoms = {n, n'})
    (hparent : M.Parent n n') (hnotprim : ¬ M.PrimitivePair ctx.layers n n') :
    (ctx.TimesFar n n' → ctx.IsGoodThirtyThreeA X) ∧
    (ctx.TimesNear n n' → ctx.IsGoodThirtyThreeA X ∨
      (ctx.IsGoodThree (mol.take i) (X.piece {m₀}) ∧ (X.remainder {m₀}).IsTwo)) := by
  classical
  have hne : n ≠ n' := hacyclic.parent_ne hparent
  obtain ⟨m₁, k₁, hmk₁, hatoms₁, hbond₁, hdeg₁, hdeg₂⟩ := h33
  have h33A' : X.IsThirtyThreeA :=
    ⟨⟨m₁, k₁, hmk₁, hatoms₁, hbond₁, hdeg₁, hdeg₂⟩, m₀, k₀, hmk₀, hatoms₀, htwoAt⟩
  -- degrees and the bond, oriented from `n` to `n′`
  have hdeg : X.degree n = 3 ∧ X.degree n' = 3 ∧ X.BondBetween n n' := by
    rcases pair_eq_cases hmk₁ (hatoms₁.symm.trans hatoms) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at hdeg₁ hbond₁
      rw [h2] at hdeg₂ hbond₁
      exact ⟨hdeg₁, hdeg₂, hbond₁⟩
    · rw [h1] at hdeg₁ hbond₁
      rw [h2] at hdeg₂ hbond₁
      obtain ⟨p, q, hp, hq, hpb, hqb, hps, hqs⟩ := hbond₁
      exact ⟨hdeg₂, hdeg₁, q, p, hq, hp, hqb, hpb, hqs, hps⟩
  obtain ⟨hdegn, hdegn', pb, qb, hpbn, hqbn', hpbbond, hqbbond, hpbsees, hqbsees⟩ := hdeg
  -- the fixed ends of `n` and `n′`
  have hfixcard : ∀ a : M.Atom, X.degree a = 3 → (X.fixedPortsAt a).card = 1 := by
    intro a ha
    have := CutComponent.card_fixedPortsAt_add_degree M htop hbottom X a
    omega
  have hmemfix : ∀ {a : M.Atom} {p : M.Port}, p ∈ X.fixedPortsAt a ↔
      M.portAtom p = a ∧ X.portForm p = .nonemptyEnd .fixed := by
    intro a p
    unfold CutComponent.fixedPortsAt
    rw [Finset.mem_filter, M.mem_portsAtAtom]
  obtain ⟨g, hg⟩ := Finset.card_eq_one.mp (hfixcard n hdegn)
  obtain ⟨g', hg'⟩ := Finset.card_eq_one.mp (hfixcard n' hdegn')
  obtain ⟨hgatom, hgfix⟩ := hmemfix.mp (show g ∈ X.fixedPortsAt n by rw [hg]; simp)
  obtain ⟨hg'atom, hg'fix⟩ := hmemfix.mp (show g' ∈ X.fixedPortsAt n' by rw [hg']; simp)
  have hm₀mem : m₀ = n ∨ m₀ = n' := by
    have : m₀ ∈ X.atoms := by rw [hatoms₀]; simp
    rw [hatoms, Finset.mem_insert, Finset.mem_singleton] at this
    exact this
  -- goodness of the `{33A}` molecule from a far condition
  have hgoodOf : (ctx.PositionsFar (M.portEdge g) (M.portEdge g') ∨
      ctx.VelocitiesFarStrong (M.portEdge g) (M.portEdge g') ∨ ctx.TimesFar n n' ∨
      ctx.layers.atomLayer n ≠ ctx.layers.atomLayer n') → ctx.IsGoodThirtyThreeA X := by
    intro hc
    exact ⟨h33A', n, n', hne, hatoms, g, g', ⟨by rw [hatoms, hgatom]; simp, hgfix⟩, hgatom,
      ⟨by rw [hatoms, hg'atom]; simp, hg'fix⟩, hg'atom, hc⟩
  by_cases hlayer : ctx.layers.atomLayer n = ctx.layers.atomLayer n'
  swap
  · exact ⟨fun _ => hgoodOf (Or.inr (Or.inr (Or.inr hlayer))),
      fun _ => Or.inl (hgoodOf (Or.inr (Or.inr (Or.inr hlayer))))⟩
  -- the chain of C-atoms closing the cycle
  have hchain : M.CChainFrom n n' := by
    by_contra h
    exact hnotprim ⟨hlayer, M.ovParent_of_parent hparent, h⟩
  obtain ⟨hnC, hn'C⟩ := h1043 n n' hlayer hparent hchain
  obtain ⟨chain, hchne, hchC, hch⟩ := hchain
  obtain ⟨q₁, rest, rfl⟩ := List.exists_cons_of_ne_nil hchne
  have hnq₁ : M.OvParent n q₁ := (List.isChain_cons.mp hch).1 q₁ rfl
  have hq₁C : M.atomKind q₁ = .C := hchC q₁ List.mem_cons_self
  have hn'q₁ : M.Precedes n' q₁ :=
    M.precedes_of_isChain_ovParent hpath q₁ (rest ++ [n']) (List.isChain_cons.mp hch).2 n'
      (by simp)
  obtain ⟨qr, hqrmem, hqrn'⟩ := M.exists_last_of_isChain_ovParent (q₁ :: rest) n' (by simp)
    (List.isChain_cons.mp hch).2
  have hqrC : M.atomKind qr = .C := hchC qr hqrmem
  have hqrn : M.Precedes qr n :=
    M.precedes_of_isChain_ovParent hpath n ((q₁ :: rest) ++ [n']) hch qr
      (List.mem_append_left _ hqrmem)
  -- the bond ports have the expected sides
  have hpbside : M.portSide pb = .bottom := by
    cases hs : M.portSide pb with
    | bottom => rfl
    | top =>
        exfalso
        have h1 := M.precedes_of_seesAtom_top hpath hs hpbsees
        rw [hpbn] at h1
        exact hacyclic.precedes_asymm h1 (M.precedes_of_parent hparent)
  have hqbside : M.portSide qb = .top := by
    cases hs : M.portSide qb with
    | top => rfl
    | bottom =>
        exfalso
        have h1 := M.precedes_of_seesAtom_bottom hpath hs hqbsees
        rw [hqbn'] at h1
        exact hacyclic.precedes_asymm h1 (M.precedes_of_parent hparent)
  -- the ports of `n` and `n′` towards the chain
  obtain ⟨upper, lower, hup, hlow, hchainup⟩ := hnq₁
  obtain ⟨p₂, hp₂n, hp₂side, hp₂edge⟩ := M.exists_port_of_edgeAtAtomOnSide hup
  have hp₂sees : M.SeesAtom p₂ q₁ :=
    Or.inl ⟨hp₂side, lower, hlow, by rw [hp₂edge]; exact hchainup⟩
  obtain ⟨upper', lower', hup', hlow', hchainup'⟩ := hqrn'
  obtain ⟨p₂', hp₂'n', hp₂'side, hp₂'edge⟩ := M.exists_port_of_edgeAtAtomOnSide hlow'
  have hp₂'sees : M.SeesAtom p₂' qr :=
    Or.inr ⟨hp₂'side, upper', hup', by rw [hp₂'edge]; exact hchainup'⟩
  have hp₂ne : p₂ ≠ pb := by
    intro h
    subst h
    rcases M.eq_or_precedes_of_seesAtom_bottom hpath hp₂side hpbsees hp₂sees hq₁C with h | h
    · rw [← h] at hn'q₁
      exact hacyclic.precedes_irrefl n' hn'q₁
    · exact hacyclic.precedes_asymm h hn'q₁
  have hp₂'ne : p₂' ≠ qb := by
    intro h
    subst h
    rcases M.eq_or_precedes_of_seesAtom_top hpath hp₂'side hqbsees hp₂'sees hqrC with h | h
    · rw [← h] at hqrn
      exact hacyclic.precedes_irrefl n hqrn
    · exact hacyclic.precedes_asymm h hqrn
  -- atoms of earlier components are neither `n` nor `n′`
  have hnotEarlier : ∀ k < i, ∀ Y : M.CutComponent, mol[k]? = some Y →
      ∀ a ∈ Y.atoms, a ≠ n ∧ a ≠ n' := by
    intro k hk Y hY a haY
    have hdisj := hsound.disjoint k i (by omega) Y X hY hX
    constructor
    · intro h
      exact Finset.disjoint_left.mp hdisj haY (by rw [hatoms, h]; simp)
    · intro h
      exact Finset.disjoint_left.mp hdisj haY (by rw [hatoms, h]; simp)
  -- the conclusion from an earlier atom `r` with `t_{n′} ≤ t_r ≤ t_n`
  have conclude : (∃ r : M.Atom, (∃ t : M.Port, GoodnessContext.EarlierLivePort (mol.take i) r t) ∧
      ∀ z ∈ ctx.restriction, z.2 n' ≤ z.2 r ∧ z.2 r ≤ z.2 n) →
      (ctx.TimesFar n n' → ctx.IsGoodThirtyThreeA X) ∧
      (ctx.TimesNear n n' → ctx.IsGoodThirtyThreeA X ∨
        (ctx.IsGoodThree (mol.take i) (X.piece {m₀}) ∧ (X.remainder {m₀}).IsTwo)) := by
    rintro ⟨r, ⟨t, hearlier⟩, hbounds⟩
    refine ⟨fun hfar => hgoodOf (Or.inr (Or.inr (Or.inl hfar))), fun hnear => Or.inr ⟨?_, ?_⟩⟩
    · -- the good `{3}` molecule
      have hm₀deg : X.degree m₀ = 3 := by
        rcases hm₀mem with h | h <;> rw [h]
        · exact hdegn
        · exact hdegn'
      have hTimes : ctx.TimesNear m₀ r := by
        intro z hz
        have h1 := hnear z hz
        have h1' := abs_nonneg (z.2 n - z.2 n')
        obtain ⟨hlo, hhi⟩ := hbounds z hz
        rw [abs_le] at h1 ⊢
        rcases hm₀mem with h | h <;> rw [h]
        · constructor <;> linarith
        · constructor <;> linarith
      obtain ⟨e1, he1⟩ := Finset.card_eq_one.mp (hfixcard m₀ hm₀deg)
      obtain ⟨he1atom, he1fix⟩ := hmemfix.mp (show e1 ∈ X.fixedPortsAt m₀ by rw [he1]; simp)
      refine ⟨⟨m₀, CutComponent.piece_atoms _ _, ?_⟩, m₀, CutComponent.piece_atoms _ _, e1,
        ⟨by rw [CutComponent.piece_atoms, he1atom]; simp, ?_⟩, he1atom,
        Or.inl ⟨r, t, hearlier, Or.inl hTimes⟩⟩
      · rw [CutComponent.degree_piece_singleton M hfull]; exact hm₀deg
      · exact (CutComponent.portForm_piece_singleton_eq_fixed_iff M hfull X he1atom).mpr he1fix
    · -- the `{2}` molecule
      refine ⟨k₀, ?_, htwoAt⟩
      rw [CutComponent.remainder_atoms, hatoms₀]
      ext x
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_singleton]
      constructor
      · rintro ⟨h | h, hx⟩
        · exact absurd h hx
        · exact h
      · intro h
        exact ⟨Or.inr h, fun h' => hmk₀ (h'.symm.trans h)⟩
  -- the atoms of the two segments other than `n`, `n′`
  set Tn := (M.segmentAtoms (M.portEdge p₂)).erase n with hTn
  set Tn' := (M.segmentAtoms (M.portEdge p₂')).erase n' with hTn'
  -- Case A: an atom of the segment from `n` towards `q₁` was cut earlier
  have caseA : (∃ k, k < i ∧ ∃ Y : M.CutComponent, mol[k]? = some Y ∧ ∃ a ∈ Tn, a ∈ Y.atoms) →
      ∃ r : M.Atom, (∃ t : M.Port, GoodnessContext.EarlierLivePort (mol.take i) r t) ∧
        M.Precedes r n ∧ (r = q₁ ∨ M.Precedes q₁ r) := by
    intro hex
    obtain ⟨hk₀i, Y, hY, r, hrT, hrY⟩ := Nat.find_spec hex
    have hmin : ∀ k < Nat.find hex,
        ¬ (k < i ∧ ∃ Y : M.CutComponent, mol[k]? = some Y ∧ ∃ a ∈ Tn, a ∈ Y.atoms) :=
      fun k hk => Nat.find_min hex hk
    have hrseg : r ∈ M.segmentAtoms (M.portEdge p₂) := Finset.mem_of_mem_erase hrT
    have hrn : r ≠ n := Finset.ne_of_mem_erase hrT
    have hnotdead : ¬ Y.dead (M.portEdge p₂) := by
      intro hdead
      obtain ⟨k', hk', Y', hY', a', ha'seg, ha'Y'⟩ := hsound.deadWitnessed _ Y hY _ hdead
      have ha'n : a' ≠ n := (hnotEarlier k' (by omega) Y' hY' a' ha'Y').1
      exact hmin k' hk' ⟨by omega, Y', hY', a', Finset.mem_erase.mpr ⟨ha'n, ha'seg⟩, ha'Y'⟩
    obtain ⟨t, htr, htsame⟩ := (M.mem_segmentAtoms _ _).mp hrseg
    have hlive : Y.IsLivePort t := by
      refine ⟨by rw [htr]; exact hrY, ?_⟩
      apply CutComponent.portForm_ne_fixed_of_not_dead M hfull Y
      intro hd
      exact hnotdead (Y.dead_congr (M.sameMaximalOvSegment_symm htsame) hd)
    have hYtake : Y ∈ mol.take i :=
      List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hk₀i]; exact hY)
    have hsees : M.SeesAtom p₂ r :=
      M.seesAtom_of_cAtom_bottom hpath hp₂side (by rw [hp₂n]; exact hnC) hrseg
        (by rw [hp₂n]; exact hrn)
    refine ⟨r, ⟨t, Y, hYtake, hrY, htr, hlive⟩, ?_,
      M.eq_or_precedes_of_seesAtom_bottom hpath hp₂side hsees hp₂sees hq₁C⟩
    have := M.precedes_of_seesAtom_bottom hpath hp₂side hsees
    rw [hp₂n] at this
    exact this
  -- Case B: an atom of the segment from `n′` towards `q_r` was cut earlier
  have caseB : (∃ k, k < i ∧ ∃ Y : M.CutComponent, mol[k]? = some Y ∧ ∃ a ∈ Tn', a ∈ Y.atoms) →
      ∃ r : M.Atom, (∃ t : M.Port, GoodnessContext.EarlierLivePort (mol.take i) r t) ∧
        M.Precedes n' r ∧ (r = qr ∨ M.Precedes r qr) := by
    intro hex
    obtain ⟨hk₀i, Y, hY, r, hrT, hrY⟩ := Nat.find_spec hex
    have hmin : ∀ k < Nat.find hex,
        ¬ (k < i ∧ ∃ Y : M.CutComponent, mol[k]? = some Y ∧ ∃ a ∈ Tn', a ∈ Y.atoms) :=
      fun k hk => Nat.find_min hex hk
    have hrseg : r ∈ M.segmentAtoms (M.portEdge p₂') := Finset.mem_of_mem_erase hrT
    have hrn : r ≠ n' := Finset.ne_of_mem_erase hrT
    have hnotdead : ¬ Y.dead (M.portEdge p₂') := by
      intro hdead
      obtain ⟨k', hk', Y', hY', a', ha'seg, ha'Y'⟩ := hsound.deadWitnessed _ Y hY _ hdead
      have ha'n : a' ≠ n' := (hnotEarlier k' (by omega) Y' hY' a' ha'Y').2
      exact hmin k' hk' ⟨by omega, Y', hY', a', Finset.mem_erase.mpr ⟨ha'n, ha'seg⟩, ha'Y'⟩
    obtain ⟨t, htr, htsame⟩ := (M.mem_segmentAtoms _ _).mp hrseg
    have hlive : Y.IsLivePort t := by
      refine ⟨by rw [htr]; exact hrY, ?_⟩
      apply CutComponent.portForm_ne_fixed_of_not_dead M hfull Y
      intro hd
      exact hnotdead (Y.dead_congr (M.sameMaximalOvSegment_symm htsame) hd)
    have hYtake : Y ∈ mol.take i :=
      List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hk₀i]; exact hY)
    have hsees : M.SeesAtom p₂' r :=
      M.seesAtom_of_cAtom_top hpath hp₂'side (by rw [hp₂'n']; exact hn'C) hrseg
        (by rw [hp₂'n']; exact hrn)
    refine ⟨r, ⟨t, Y, hYtake, hrY, htr, hlive⟩, ?_,
      M.eq_or_precedes_of_seesAtom_top hpath hp₂'side hsees hp₂'sees hqrC⟩
    have := M.precedes_of_seesAtom_top hpath hp₂'side hsees
    rw [hp₂'n'] at this
    exact this
  by_cases hA : ∃ k, k < i ∧ ∃ Y : M.CutComponent, mol[k]? = some Y ∧ ∃ a ∈ Tn, a ∈ Y.atoms
  · obtain ⟨r, ht, hrn, hrq⟩ := caseA hA
    refine conclude ⟨r, ht, fun z hz => ⟨?_, htime.le_of_precedes hz hrn⟩⟩
    rcases hrq with h | hrq
    · rw [h]; exact htime.le_of_precedes hz hn'q₁
    · exact (htime.le_of_precedes hz hn'q₁).trans (htime.le_of_precedes hz hrq)
  by_cases hB : ∃ k, k < i ∧ ∃ Y : M.CutComponent, mol[k]? = some Y ∧ ∃ a ∈ Tn', a ∈ Y.atoms
  · obtain ⟨r, ht, hn'r, hrq⟩ := caseB hB
    refine conclude ⟨r, ht, fun z hz => ⟨htime.le_of_precedes hz hn'r, ?_⟩⟩
    rcases hrq with h | hrq
    · rw [h]; exact htime.le_of_precedes hz hqrn
    · exact (htime.le_of_precedes hz hrq).trans (htime.le_of_precedes hz hqrn)
  -- Case C: neither segment was broken before; this contradicts the `{33A}` shape
  exfalso
  have hp₂notfixed : X.portForm p₂ ≠ .nonemptyEnd .fixed := by
    apply CutComponent.portForm_ne_fixed_of_not_dead M hfull X
    intro hdead
    obtain ⟨k, hk, Y, hY, a, haseg, haY⟩ := hsound.deadWitnessed i X hX _ hdead
    exact hA ⟨k, hk, Y, hY, a, Finset.mem_erase.mpr ⟨(hnotEarlier k hk Y hY a haY).1, haseg⟩, haY⟩
  have hp₂'notfixed : X.portForm p₂' ≠ .nonemptyEnd .fixed := by
    apply CutComponent.portForm_ne_fixed_of_not_dead M hfull X
    intro hdead
    obtain ⟨k, hk, Y, hY, a, haseg, haY⟩ := hsound.deadWitnessed i X hX _ hdead
    exact hB ⟨k, hk, Y, hY, a, Finset.mem_erase.mpr ⟨(hnotEarlier k hk Y hY a haY).2, haseg⟩, haY⟩
  -- the fixed end of `n` is a top end, the fixed end of `n′` a bottom end
  have hgtop : M.portSide g = .top := by
    cases hs : M.portSide g with
    | top => rfl
    | bottom =>
        exfalso
        have hsub : ({pb, p₂} : Finset M.Port) ⊆ M.bottomPortsAt n := by
          intro x hx
          rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact (M.mem_bottomPortsAt _ _).mpr ⟨hpbn, hpbside⟩
          · exact (M.mem_bottomPortsAt _ _).mpr ⟨hp₂n, hp₂side⟩
        have heq : ({pb, p₂} : Finset M.Port) = M.bottomPortsAt n :=
          Finset.eq_of_subset_of_card_le hsub
            (by rw [M.card_bottomPortsAt hbottom, Finset.card_pair (Ne.symm hp₂ne)])
        have hgb : g ∈ M.bottomPortsAt n := (M.mem_bottomPortsAt _ _).mpr ⟨hgatom, hs⟩
        rw [← heq, Finset.mem_insert, Finset.mem_singleton] at hgb
        rcases hgb with h | h
        · rw [h] at hgfix
          exact EdgeForm.noConfusion (hpbbond.symm.trans hgfix)
        · rw [h] at hgfix
          exact hp₂notfixed hgfix
  have hg'bottom : M.portSide g' = .bottom := by
    cases hs : M.portSide g' with
    | bottom => rfl
    | top =>
        exfalso
        have hsub : ({qb, p₂'} : Finset M.Port) ⊆ M.topPortsAt n' := by
          intro x hx
          rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact (M.mem_topPortsAt _ _).mpr ⟨hqbn', hqbside⟩
          · exact (M.mem_topPortsAt _ _).mpr ⟨hp₂'n', hp₂'side⟩
        have heq : ({qb, p₂'} : Finset M.Port) = M.topPortsAt n' :=
          Finset.eq_of_subset_of_card_le hsub
            (by rw [M.card_topPortsAt htop, Finset.card_pair (Ne.symm hp₂'ne)])
        have hgb : g' ∈ M.topPortsAt n' := (M.mem_topPortsAt _ _).mpr ⟨hg'atom, hs⟩
        rw [← heq, Finset.mem_insert, Finset.mem_singleton] at hgb
        rcases hgb with h | h
        · rw [h] at hg'fix
          exact EdgeForm.noConfusion (hqbbond.symm.trans hg'fix)
        · rw [h] at hg'fix
          exact hp₂'notfixed hg'fix
  -- the remaining atom after cutting one of them is not a `{2}` molecule
  have hmemfixR : ∀ (A : Finset M.Atom) {a : M.Atom} {p : M.Port},
      p ∈ (X.remainder A).fixedPortsAt a ↔
        M.portAtom p = a ∧ (X.remainder A).portForm p = .nonemptyEnd .fixed := by
    intro A a p
    unfold CutComponent.fixedPortsAt
    rw [Finset.mem_filter, M.mem_portsAtAtom]
  rcases pair_eq_cases hmk₀ (hatoms₀.symm.trans hatoms) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- `n′` remains after cutting `n`: its fixed ends `g′` (bottom) and `qb` (top)
    rw [h1, h2] at htwoAt
    obtain ⟨_, hCcl, _⟩ := htwoAt
    have hg'mem : g' ∈ (X.remainder {n}).fixedPortsAt n' :=
      (hmemfixR _).mpr ⟨hg'atom, CutComponent.portForm_remainder_of_fixed M hfull X {n} hg'fix⟩
    have hqbmem : qb ∈ (X.remainder {n}).fixedPortsAt n' :=
      (hmemfixR _).mpr ⟨hqbn', CutComponent.portForm_remainder_eq_fixed_of_seesAtom M X
        (Finset.mem_singleton_self n) hqbsees (by rw [hqbn']; exact hn'C)⟩
    rcases hCcl hn'C with hall | hall
    · have := hall g' hg'mem
      rw [hg'bottom] at this
      exact absurd this (by decide)
    · have := hall qb hqbmem
      rw [hqbside] at this
      exact absurd this (by decide)
  · -- `n` remains after cutting `n′`: its fixed ends `g` (top) and `pb` (bottom)
    rw [h1, h2] at htwoAt
    obtain ⟨_, hCcl, _⟩ := htwoAt
    have hgmem : g ∈ (X.remainder {n'}).fixedPortsAt n :=
      (hmemfixR _).mpr ⟨hgatom, CutComponent.portForm_remainder_of_fixed M hfull X {n'} hgfix⟩
    have hpbmem : pb ∈ (X.remainder {n'}).fixedPortsAt n :=
      (hmemfixR _).mpr ⟨hpbn, CutComponent.portForm_remainder_eq_fixed_of_seesAtom M X
        (Finset.mem_singleton_self n') hpbsees (by rw [hpbn]; exact hnC)⟩
    rcases hCcl hnC with hall | hall
    · have := hall pb hpbmem
      rw [hpbside] at this
      exact absurd this (by decide)
    · have := hall g hgmem
      rw [hgtop] at this
      exact absurd this (by decide)

/-- **Lemma 12.6**, existential form: some atom of the pair can be cut off. -/
theorem lemma_12_6 (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hfull : M.IsFull) {d : ℕ}
    (ctx : GoodnessContext d M) (htime : TimeMonotone M ctx.restriction)
    (h1043 : M.CycleEndsAreCAtoms ctx.layers) {mol : M.CutMolecule}
    (hsound : CutMolecule.Sound mol) {i : ℕ} {X : M.CutComponent} (hX : mol[i]? = some X)
    (h33A : X.IsThirtyThreeA) {n n' : M.Atom} (hatoms : X.atoms = {n, n'})
    (hparent : M.Parent n n') (hnotprim : ¬ M.PrimitivePair ctx.layers n n') :
    (ctx.TimesFar n n' → ctx.IsGoodThirtyThreeA X) ∧
    (ctx.TimesNear n n' → ctx.IsGoodThirtyThreeA X ∨
      ∃ m ∈ ({n, n'} : Finset M.Atom),
        ctx.IsGoodThree (mol.take i) (X.piece {m}) ∧ (X.remainder {m}).IsTwo) := by
  obtain ⟨h33, m₀, k₀, hmk₀, hatoms₀, htwoAt⟩ := h33A
  obtain ⟨hfar, hnear⟩ := M.lemma_12_6_of_witness hpath hacyclic htop hbottom hfull ctx htime h1043
    hsound hX h33 hmk₀ hatoms₀ htwoAt hatoms hparent hnotprim
  refine ⟨hfar, fun h => ?_⟩
  rcases hnear h with h' | ⟨h1, h2⟩
  · exact Or.inl h'
  · refine Or.inr ⟨m₀, ?_, h1, h2⟩
    have : m₀ ∈ X.atoms := by rw [hatoms₀]; simp
    rw [hatoms] at this
    exact this

end Boltzmann.Molecule.RawIncidence
