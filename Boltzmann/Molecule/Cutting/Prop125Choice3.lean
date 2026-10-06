module

public import Boltzmann.Molecule.Cutting.Prop125Choice1

/-!
# Proposition 12.5, Choice 3, on one component

Locked source: arXiv:2408.07818v3, proof of Proposition 12.5, Choice 3,
printed page 134:

> "Choice 3: in this choice we will gain from `A`.  For each component `Q′`
> of `Q`, we cut it as free using UP. ... we get
> `#{4} − (#{2} + #{33A}) = σ_init = |Q′| − #bond` (12.8) ...
> `(number of molecules that are not {3}) = #{4} + (#{2} + #{33A}) ≤ X + Γ·Y`.
> In particular, by excluding this many exceptions, we see that the number
> of pairs `{n_j, n′_j}` such that both `n_j` and `n′_j` are cut as `{3}`
> molecules is at least `L⁻¹·A − 2(X + Γ·Y)`.
> For each such pair `{n_j, n′_j}`, if `n_j` is cut before `n′_j`, since
> `{n′_j}` is cut as a `{3}` molecule, we know that `{n′_j}` must be good due
> to the restriction `|x_{e_j} − x_{e′_j}| ≤ ε^{1−υ}` and Definition 9.4.
> Here when `n′_j` is O-atom, the edge `e′_j` cannot be serial with the bonds
> between `n_j` and `n′_j`, otherwise `{n_j, n′_j}` will not be regular (and
> thus not a `{33A}` molecule) after turning `e′_j` into a fixed end.  In this
> way we get `#good ≥ L⁻¹·A − 2(X + Γ·Y)` and `#{4} ≤ X`."

As for Choice 1, one component `Q′` is taken as the whole full ov-connected
molecule.  Equation (12.8) is equation (12.1) (`UpSigma`); the number of
molecules that are not `{3}` is bounded by `2·#{4} + #bond − |Q′|`, with
`#{4} ≤ 1`: this is the printed `X + Γ·Y` for one component once
`#bond − |Q′| + 1 = ρ(Q′) = Σ_j ρ(Q_j) ≤ Γ·Y` (equation (12.9) and
Proposition 10.4(4)); the cluster decomposition (12.9) is not formalized,
the bound is stated with `#bond − |Q′|`.  The goodness of `{n′_j}` is
Definition 9.4(3a)(iii): the port `e′_j` is a free end of the piece `{n′_j}`
(it is not on the broken segment towards `n_j`, by the regularity clause of
Definition 12.4), and the first atom cut on the maximal ov-segment of `e_j`
lies in an earlier piece with a bond or free end on that segment, whose
variable is `x_{e_j}` (Definition 8.12, `SegmentConstant`).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

attribute [local instance] Classical.propDecidable

/-! ## Ports of one atom on one segment -/

/-- Two ports of the same atom on one maximal ov-segment are equal, or
serial at an O-atom. -/
theorem eq_or_serialPortsAt_of_sameMaximalOvSegment (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) {p q : M.Port}
    (hatom : M.portAtom p = M.portAtom q)
    (hsame : M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q)) :
    p = q ∨ (M.atomKind (M.portAtom p) = .O ∧ M.SerialPortsAt p q) := by
  have hline := M.lineOfEdge_eq_of_sameMaximalOvSegment hsame
  by_cases hside : M.portSide p = M.portSide q
  · exact Or.inl (M.port_eq_of_same_atom_side_line hpath hacyclic hatom hside hline)
  · right
    refine ⟨?_, hatom, hside, hline⟩
    cases hkind : M.atomKind (M.portAtom p) with
    | O => rfl
    | C =>
        exfalso
        cases hp : M.portSide p with
        | bottom =>
            cases hq : M.portSide q with
            | bottom => exact hside (hp.trans hq.symm)
            | top => exact M.not_both_sides_on_segment_of_cAtom hpath hacyclic hatom hkind hp hq hsame
        | top =>
            cases hq : M.portSide q with
            | bottom =>
                exact M.not_both_sides_on_segment_of_cAtom hpath hacyclic hatom.symm
                  (hatom ▸ hkind) hq hp (M.sameMaximalOvSegment_symm hsame)
            | top => exact hside (hp.trans hq.symm)

/-- A broken segment through a surviving atom leaves a fixed end at that atom
on the segment. -/
theorem exists_fixed_on_broken_segment (M : RawIncidence) (hpath : M.LinePathWellFormed)
    {S : Finset M.Atom} {b : M.Port} (hbroken : ¬ M.SegmentIntact S (M.portEdge b)) :
    ∃ f : M.Port, M.portAtom f = M.portAtom b ∧
      M.SameMaximalOvSegment (M.portEdge b) (M.portEdge f) ∧
      M.portForm S f = .nonemptyEnd .fixed := by
  cases hkind : M.atomKind (M.portAtom b) with
  | C => exact ⟨b, rfl, M.sameMaximalOvSegment_refl _, M.portForm_of_broken_cAtom hbroken hkind⟩
  | O =>
      cases hside : M.portSide b with
      | bottom =>
          exact ⟨b, rfl, M.sameMaximalOvSegment_refl _,
            M.portForm_of_broken_oAtom_bottom hbroken hkind hside⟩
      | top =>
          have hser := M.serialPortsAt_serialPartner hpath b
          have hsame := M.sameMaximalOvSegment_of_serialPortsAt hkind hser
          refine ⟨M.serialPartner hpath b, hser.1.symm, hsame, ?_⟩
          have hbroken' : ¬ M.SegmentIntact S (M.portEdge (M.serialPartner hpath b)) :=
            fun h => hbroken ((M.segmentIntact_congr S hsame).mpr h)
          have hside' : M.portSide (M.serialPartner hpath b) = .bottom := by
            have := hser.2.1
            cases h : M.portSide (M.serialPartner hpath b) with
            | bottom => rfl
            | top => rw [hside, h] at this; exact absurd rfl this
          exact M.portForm_of_broken_oAtom_bottom hbroken' (hser.1 ▸ hkind) hside'

/-- A non-fixed port of an atom is a free end of the one-atom piece. -/
theorem isFreePort_singleton_of_ne_fixed (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (hfull : M.IsFull) {S : Finset M.Atom}
    {a : M.Atom} {e : M.Port} (hea : M.portAtom e = a)
    (hne : M.portForm S e ≠ .nonemptyEnd .fixed) :
    ((CutComponent.remainderOf M S).piece {a}).IsFreePort e := by
  classical
  refine ⟨by rw [CutComponent.piece_atoms, hea]; simp, ?_⟩
  show ((CutComponent.remainderOf M S).piece {a}).portForm e = _
  rw [CutComponent.piece_remainderOf_portForm M hpath hacyclic hreg _ _ (by rw [hea]; simp)]
  by_cases hS : M.SegmentIntact S (M.portEdge e)
  · by_cases hA : M.SegmentIntact {a} (M.portEdge e)
    · rw [M.piecePortForm_of_inside hS hA]
      cases hform : M.edgeForm (M.portEdge e) with
      | bond =>
          exfalso
          -- a bond has an atom on each side; both lie on the segment
          obtain ⟨u, hu⟩ := Finset.card_eq_one.mp
            (hpath.bondOrientation.bottomPort_card _ hform)
          obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (hpath.bondOrientation.topPort_card _ hform)
          have hu' : u ∈ M.portsOfEdgeOnSide (M.portEdge e) .bottom := by rw [hu]; simp
          have hv' : v ∈ M.portsOfEdgeOnSide (M.portEdge e) .top := by rw [hv]; simp
          rw [M.mem_portsOfEdgeOnSide] at hu' hv'
          have hmemu : M.portAtom u ∈ M.segmentAtoms (M.portEdge e) :=
            hu'.1 ▸ M.portAtom_mem_segmentAtoms u
          have hmemv : M.portAtom v ∈ M.segmentAtoms (M.portEdge e) :=
            hv'.1 ▸ M.portAtom_mem_segmentAtoms v
          have hua := Finset.mem_singleton.mp (hA hmemu)
          have hva := Finset.mem_singleton.mp (hA hmemv)
          have hpar : M.Parent (M.portAtom u) (M.portAtom v) :=
            ⟨M.portEdge e, hform, ⟨u, by simp [hu'.2], hu'.1⟩, ⟨v, by simp [hv'.2], hv'.1⟩⟩
          exact hacyclic.parent_ne hpar (hua.trans hva.symm)
      | nonemptyEnd status =>
          cases status with
          | free => rfl
          | fixed => exact absurd hform ((M.isFull_iff_no_fixedEnd.mp hfull) _)
      | emptyEnd => exact absurd hform (M.edgeForm_portEdge_ne_emptyEnd hpath e)
    · rw [M.piecePortForm_eq_free hS hA]
      rintro ⟨t, ht, htne, _⟩
      rw [Finset.mem_singleton] at ht
      exact htne (ht.trans hea.symm)
  · rw [M.piecePortForm_of_broken hS]
    rcases M.portForm_of_broken hS with h | h
    · exact absurd h hne
    · exact h

/-- Actual symmetric port evidence consumed by Choice3. -/
def GoodnessContext.ChoiceThreePortPair {d : ℕ} (ctx : GoodnessContext d M)
    (n n' : M.Atom) : Prop :=
  n ≠ n' ∧ ∃ e e' : M.Port, M.portAtom e = n ∧ M.portAtom e' = n' ∧
    (M.pairPiece n n').IsFortyFour ∧
    (M.pairPiece n n').IsFreePort e ∧ (M.pairPiece n n').IsFreePort e' ∧
    (M.pairPiece n n').RegularAfterFixing e ∧ (M.pairPiece n n').RegularAfterFixing e' ∧
    ctx.PositionsNear (M.portEdge e) (M.portEdge e')

/-- The actual port certificate is symmetric. -/
theorem GoodnessContext.ChoiceThreePortPair.symm {d : ℕ} {ctx : GoodnessContext d M}
    {n n' : M.Atom} (h : ctx.ChoiceThreePortPair n n') : ctx.ChoiceThreePortPair n' n := by
  obtain ⟨different, e, e', owner, owner', four, free, free', regular, regular', near⟩ := h
  have piece : M.pairPiece n' n = M.pairPiece n n' := by
    simp only [pairPiece, Finset.pair_comm n' n]
  refine ⟨different.symm, e', e, owner', owner, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [piece]
  · rwa [piece]
  · rwa [piece]
  · rwa [piece]
  · rwa [piece]
  · exact near.symm

/-! ## The good `{3}` molecule of a pair -/

/-- **The later atom of a strongly degenerate pair, cut as a `{3}` molecule,
is good** (Definition 9.4(3a)(iii)), page 134. -/
theorem isGoodThree_of_pair_ports (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hfull : M.IsFull)
    (hnoTop : M.NoCTopFixedEnd) {d : ℕ} (ctx : GoodnessContext d M)
    (hconst : SegmentConstant M ctx.restriction) {n n' : M.Atom}
    (hsd : ctx.ChoiceThreePortPair n n') {fin : UpState M}
    {steps : List (UpState M × Finset M.Atom)} (hrun : M.ToyUpRun M.initialUpState steps fin)
    (hfin : fin.remaining = ∅) {pre' post' : List (UpState M × Finset M.Atom)} {st' : UpState M}
    (hsteps : steps = pre' ++ (st', {n'}) :: post') (hdeg : M.degreeIn st'.remaining n' = 3)
    (hn : n ∉ st'.remaining) :
    ctx.IsGoodThree (M.upRunPieces pre') ((CutComponent.remainderOf M st'.remaining).piece {n'}) := by
  classical
  obtain ⟨hne, e, e', hen, he'n', hfour, _, hfree', _, hreg', hpos⟩ := hsd
  have hinv₀ := M.toyUp_initial_invariant
  have hmono₀ := M.monoProperty_initialUpState hnoTop
  -- the run up to the cut of `n′`
  obtain ⟨mid, hrun₁, hrun₂⟩ := (ToyUpRun.append_iff M pre' _).mp (hsteps ▸ hrun)
  obtain ⟨hmid, st'', hstep, _⟩ := (ToyUpRun.cons_iff M _ _).mp hrun₂
  simp only at hmid
  subst hmid
  have hinv' := (hrun₁.final_invariant M hpath hacyclic hreg htop hbottom hinv₀ hmono₀).1
  have hn'st' : n' ∈ st'.remaining := hstep.cut_subset hinv' (by simp)
  -- the bond of the pair at `n′`
  obtain ⟨m, k, hmk, hatoms, hbond, _, _⟩ := hfour
  rw [pairPiece, CutComponent.piece_atoms] at hatoms
  have hbond' : (M.pairPiece n n').BondBetween n' n := by
    rcases pair_eq_cases hmk hatoms.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hbond
      obtain ⟨p, q, hp, hq, hpb, hqb, hps, hqs⟩ := hbond
      exact ⟨q, p, hq, hp, hqb, hpb, hqs, hps⟩
    · rw [h1, h2] at hbond
      exact hbond
  obtain ⟨qb, _, hqbn', _, hqbbond, _, hqbsees, _⟩ := hbond'
  -- the segment of `qb` is broken at `st′`
  have hnseg : n ∈ M.segmentAtoms (M.portEdge qb) := M.mem_segmentAtoms_of_seesAtom hqbsees
  have hbroken : ¬ M.SegmentIntact st'.remaining (M.portEdge qb) := fun h => hn (h hnseg)
  obtain ⟨f, hfn', hfsame, hffix⟩ := M.exists_fixed_on_broken_segment hpath hbroken
  rw [hqbn'] at hfn'
  -- the fixed ports of `n′` are exactly `f`
  have hcard : (M.fixedPortsIn st'.remaining n').card = 1 := by
    have := M.degreeIn_add_card_fixedPortsIn htop hbottom st'.remaining n'
    omega
  obtain ⟨f₀, hf₀⟩ := Finset.card_eq_one.mp hcard
  have hff₀ : f = f₀ := by
    have : f ∈ M.fixedPortsIn st'.remaining n' := (M.mem_fixedPortsIn _ _ _).mpr ⟨hfn', hffix⟩
    rw [hf₀, Finset.mem_singleton] at this
    exact this
  subst hff₀
  -- `e′` does not lie on the segment of `qb`
  have he'notσ : ¬ M.SameMaximalOvSegment (M.portEdge qb) (M.portEdge e') := by
    intro hsame
    rcases M.eq_or_serialPortsAt_of_sameMaximalOvSegment hpath hacyclic
      (hqbn'.trans he'n'.symm) hsame with h | ⟨hO, hser⟩
    · subst h
      exact EdgeForm.noConfusion (hqbbond.symm.trans hfree'.2)
    · have := hreg' (by rw [he'n', ← hqbn']; exact hO) qb (M.serialPortsAt_symm hser)
      rw [hqbbond] at this
      exact EdgeForm.noConfusion this
  have he'ne : M.portForm st'.remaining e' ≠ .nonemptyEnd .fixed := by
    intro hfix
    have : e' ∈ M.fixedPortsIn st'.remaining n' := (M.mem_fixedPortsIn _ _ _).mpr ⟨he'n', hfix⟩
    rw [hf₀, Finset.mem_singleton] at this
    subst this
    exact he'notσ hfsame
  have hfree'' := M.isFreePort_singleton_of_ne_fixed hpath hacyclic hreg hfull he'n' he'ne
  have hnotser : M.atomKind n' = .O → ¬ M.SerialPortsAt e' f := by
    intro hO hser
    apply he'notσ
    exact M.sameMaximalOvSegment_trans hfsame (M.sameMaximalOvSegment_symm
      (M.sameMaximalOvSegment_of_serialPortsAt (by rw [he'n']; exact hO) hser))
  -- the fixed end of the piece
  have hfixpiece : ((CutComponent.remainderOf M st'.remaining).piece {n'}).IsFixedPort f := by
    refine ⟨by rw [CutComponent.piece_atoms, hfn']; simp, ?_⟩
    show ((CutComponent.remainderOf M st'.remaining).piece {n'}).portForm f = _
    rw [CutComponent.piece_remainderOf_portForm M hpath hacyclic hreg _ _ (by rw [hfn']; simp),
      M.piecePortForm_of_broken (fun h => hbroken ((M.segmentIntact_congr _ hfsame).mpr h))]
    exact hffix
  -- the first atom cut on the segment of `e`
  have hnT : n ∈ M.segmentAtoms (M.portEdge e) := hen ▸ M.portAtom_mem_segmentAtoms e
  obtain ⟨pre, st, A, post, hs, hmeet, hdisj, _, hTst⟩ :=
    hrun.exists_first_touch M ⟨n, hnT, by rw [hfin]; exact Finset.notMem_empty n⟩
  obtain ⟨a, ha⟩ := hmeet
  rw [Finset.mem_inter] at ha
  obtain ⟨t, hta, htsame⟩ := (M.mem_segmentAtoms _ _).mp ha.2
  have hint : M.SegmentIntact st.remaining (M.portEdge t) :=
    (M.segmentIntact_congr _ htsame).mp hTst
  have hlive : ((CutComponent.remainderOf M st.remaining).piece A).IsLivePort t :=
    M.isLivePort_of_intact hfull hint (by rw [hta]; exact ha.1)
  -- that step precedes the cut of `n′`
  obtain ⟨pre₀, st₀, A₀, post₀, hpre', hmeet₀, _, _, _⟩ :=
    hrun₁.exists_first_touch M (T := {n}) ⟨n, Finset.mem_singleton_self n, hn⟩
  have hn₀ : n ∈ A₀ := by
    obtain ⟨x, hx⟩ := hmeet₀
    rw [Finset.mem_inter, Finset.mem_singleton] at hx
    exact hx.2 ▸ hx.1
  have hsteps₀ : steps = pre₀ ++ (st₀, A₀) :: (post₀ ++ (st', {n'}) :: post') := by
    rw [hsteps, hpre']; simp
  have hmempre' : (st, A) ∈ pre' := by
    rcases prefix_cases hs hsteps₀ with ⟨_, hEq⟩ | hmem | hmem
    · rw [hEq, hpre']
      exact List.mem_append_right _ List.mem_cons_self
    · rw [hpre']
      exact List.mem_append_left _ hmem
    · exfalso
      have := hdisj _ hmem
      exact Finset.disjoint_left.mp this hn₀ hnT
  have hYmem : (CutComponent.remainderOf M st.remaining).piece A ∈ M.upRunPieces pre' :=
    M.mem_upRunPieces_of_mem hmempre' (Finset.nonempty_iff_ne_empty.mp ⟨a, ha.1⟩)
  have hearlier : GoodnessContext.EarlierLivePort (M.upRunPieces pre') a t :=
    ⟨_, hYmem, by rw [CutComponent.piece_atoms]; exact ha.1, hta, hlive⟩
  -- the positions of `e′` and `t` are near: `t` carries the variable of `e`
  have hnear : ctx.PositionsNear (M.portEdge e') (M.portEdge t) := by
    intro z hz
    have h1 := hpos z hz
    rw [hconst z hz _ _ htsame] at h1
    rw [dist_comm]
    exact h1
  refine ⟨⟨n', CutComponent.piece_atoms _ _, ?_⟩, n', CutComponent.piece_atoms _ _, f, hfixpiece,
    hfn', Or.inl ⟨a, t, hearlier, Or.inr ⟨e', hfree'', he'n', hnotser, Or.inl hnear⟩⟩⟩
  rw [CutComponent.piece_remainderOf_degree M hpath hacyclic hreg _ _ (Finset.mem_singleton_self _),
    M.pieceDegree_singleton hpath hreg]
  exact hdeg

theorem isGoodThree_of_pair (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hfull : M.IsFull)
    (hnoTop : M.NoCTopFixedEnd) {d : ℕ} (ctx : GoodnessContext d M)
    (hconst : SegmentConstant M ctx.restriction) {n n' : M.Atom}
    (hsd : ctx.StronglyDegeneratePair n n') {fin : UpState M}
    {steps : List (UpState M × Finset M.Atom)} (hrun : M.ToyUpRun M.initialUpState steps fin)
    (hfin : fin.remaining = ∅) {pre' post' : List (UpState M × Finset M.Atom)} {st' : UpState M}
    (hsteps : steps = pre' ++ (st', {n'}) :: post') (hdeg : M.degreeIn st'.remaining n' = 3)
    (hn : n ∉ st'.remaining) :
    ctx.IsGoodThree (M.upRunPieces pre') ((CutComponent.remainderOf M st'.remaining).piece {n'}) := by
  obtain ⟨hne, _adjacent, _layer, e, e', owner, owner', four, free, free',
    _fixing, regular, regular', near, _velocity⟩ := hsd
  exact M.isGoodThree_of_pair_ports hpath hacyclic hreg htop hbottom hfull hnoTop ctx hconst
    ⟨hne, e, e', owner, owner', four, free, free', regular, regular', near⟩ hrun hfin hsteps hdeg hn

/-! ## Counting the atoms not cut as `{3}` molecules -/

/-- An atom cut as a `{3}` molecule along an execution. -/
def CutAsThree (M : RawIncidence) (steps : List (UpState M × Finset M.Atom)) (a : M.Atom) : Prop :=
  ∃ (pre : List (UpState M × Finset M.Atom)) (st : UpState M)
    (post : List (UpState M × Finset M.Atom)),
    steps = pre ++ (st, {a}) :: post ∧ M.degreeIn st.remaining a = 3

theorem mem_unionList' {l : List (Finset M.Atom)} {a : M.Atom} :
    a ∈ unionList l ↔ ∃ V ∈ l, a ∈ V := by
  induction l with
  | nil => simp [unionList_nil]
  | cons V l ih =>
      rw [unionList_cons, Finset.mem_union, ih]
      simp

theorem card_unionList_le (M : RawIncidence) (l : List (Finset M.Atom)) (c : ℕ)
    (hc : ∀ A ∈ l, A.card ≤ c) : (unionList l).card ≤ c * l.length := by
  induction l with
  | nil => simp [unionList_nil]
  | cons A l ih =>
      rw [unionList_cons, List.length_cons]
      calc (A ∪ unionList l).card ≤ A.card + (unionList l).card := Finset.card_union_le _ _
        _ ≤ c + c * l.length :=
          Nat.add_le_add (hc A List.mem_cons_self) (ih fun B hB => hc B (List.mem_cons_of_mem _ hB))
        _ = c * (l.length + 1) := by ring

theorem length_filter_le_three {α : Type} (l : List α) (P Q₁ Q₂ Q₃ : α → Prop)
    [DecidablePred P] [DecidablePred Q₁] [DecidablePred Q₂] [DecidablePred Q₃]
    (h : ∀ x ∈ l, P x → Q₁ x ∨ Q₂ x ∨ Q₃ x) :
    (l.filter fun x => P x).length ≤
      (l.filter fun x => Q₁ x).length + (l.filter fun x => Q₂ x).length +
        (l.filter fun x => Q₃ x).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
      have ih' := ih fun y hy => h y (List.mem_cons_of_mem x hy)
      by_cases hP : P x
      · rw [List.filter_cons_of_pos (by simpa using hP), List.length_cons]
        rcases h x List.mem_cons_self hP with hq | hq | hq
        · rw [List.filter_cons_of_pos (by simpa using hq), List.length_cons]
          simp only [List.filter_cons]
          split_ifs <;> simp <;> omega
        · simp only [List.filter_cons]
          split_ifs <;> simp_all <;> omega
        · simp only [List.filter_cons]
          split_ifs <;> simp_all <;> omega
      · rw [List.filter_cons_of_neg (by simpa using hP)]
        simp only [List.filter_cons]
        split_ifs <;> simp <;> omega

/-- The pieces of an execution of UP from the initial state are `{2}`, `{3}`,
`{4}` or `{33}` molecules. -/
theorem pieceShape_of_mem (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments) (hnoTop : M.NoCTopFixedEnd)
    {fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun M.initialUpState steps fin) {e : UpState M × Finset M.Atom}
    (he : e ∈ steps) (hne : e.2 ≠ ∅) :
    M.PieceIsTwo e.1.remaining e.2 ∨ M.PieceIsThree e.1.remaining e.2 ∨
      M.PieceIsFour e.1.remaining e.2 ∨ M.PieceIsThirtyThree e.1.remaining e.2 := by
  obtain ⟨hinv, hmono, _⟩ := hrun.entry_spec M hpath hacyclic hreg htop hbottom h104
    M.toyUp_initial_invariant (M.monoProperty_initialUpState hnoTop) e he
  obtain ⟨st', hstep⟩ := hrun.exists_step_of_mem_steps e he
  rcases M.upStep_pieceShape hpath hacyclic hreg htop hbottom h104 hstep hinv hmono
    (Finset.nonempty_iff_ne_empty.mpr hne) with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h.1))

/-- **The atoms not cut as `{3}` molecules are at most twice the number of
molecules that are not `{3}`.** -/
theorem card_not_cutAsThree_le (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments) (hnoTop : M.NoCTopFixedEnd)
    {fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun M.initialUpState steps fin) (hfin : fin.remaining = ∅) :
    (Finset.univ.filter fun a : M.Atom => ¬ M.CutAsThree steps a).card ≤
      2 * (M.toyUpCount M.PieceIsTwo steps + M.toyUpCount M.PieceIsThirtyThree steps +
        M.toyUpCount M.PieceIsFour steps) := by
  classical
  have hsub : (Finset.univ.filter fun a : M.Atom => ¬ M.CutAsThree steps a) ⊆
      unionList ((steps.filter fun e => e.2 ≠ ∅ ∧ ¬ M.PieceIsThree e.1.remaining e.2).map
        Prod.snd) := by
    intro a ha
    rw [Finset.mem_filter] at ha
    obtain ⟨pre, st, A, post, hs, hmeet, _, _, _⟩ :=
      hrun.exists_first_touch M (T := {a}) ⟨a, Finset.mem_singleton_self a,
        by rw [hfin]; exact Finset.notMem_empty a⟩
    have haA : a ∈ A := by
      obtain ⟨x, hx⟩ := hmeet
      rw [Finset.mem_inter, Finset.mem_singleton] at hx
      exact hx.2 ▸ hx.1
    have hmem : (st, A) ∈ steps := by rw [hs]; exact List.mem_append_right _ List.mem_cons_self
    have hnot3 : ¬ M.PieceIsThree st.remaining A := by
      intro h3
      apply ha.2
      have hA : A = {a} := by
        have hcard := M.card_eq_one_of_pieceIsThree h3
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
        rw [hx, Finset.mem_singleton] at haA
        rw [hx, haA]
      obtain ⟨x, hx, hdeg⟩ := h3
      rw [hA] at hx hdeg hs
      have hxa : x = a := (Finset.singleton_inj.mp hx).symm
      subst hxa
      rw [M.pieceDegree_singleton hpath hreg] at hdeg
      exact ⟨pre, st, post, hs, hdeg⟩
    rw [mem_unionList']
    refine ⟨A, ?_, haA⟩
    rw [List.mem_map]
    refine ⟨(st, A), ?_, rfl⟩
    rw [List.mem_filter]
    exact ⟨hmem, by simp only [decide_eq_true_eq]; exact ⟨Finset.nonempty_iff_ne_empty.mp ⟨a, haA⟩, hnot3⟩⟩
  refine (Finset.card_le_card hsub).trans ?_
  refine (M.card_unionList_le _ 2 ?_).trans ?_
  · intro A hA
    rw [List.mem_map] at hA
    obtain ⟨e, he, rfl⟩ := hA
    rw [List.mem_filter] at he
    simp only [decide_eq_true_eq] at he
    rcases M.pieceShape_of_mem hpath hacyclic hreg htop hbottom h104 hnoTop hrun he.1 he.2.1
      with h | h | h | h
    · rw [M.card_eq_one_of_pieceIsTwo h]; omega
    · exact absurd h he.2.2
    · rw [M.card_eq_one_of_pieceIsFour h]; omega
    · rw [M.card_eq_two_of_pieceIsThirtyThree h]
  · rw [List.length_map]
    refine Nat.mul_le_mul_left 2 ?_
    unfold toyUpCount
    refine length_filter_le_three steps (fun e => e.2 ≠ ∅ ∧ ¬ M.PieceIsThree e.1.remaining e.2)
      (fun e => M.PieceIsTwo e.1.remaining e.2) (fun e => M.PieceIsThirtyThree e.1.remaining e.2)
      (fun e => M.PieceIsFour e.1.remaining e.2) ?_
    intro e he ⟨hne, hnot3⟩
    rcases M.pieceShape_of_mem hpath hacyclic hreg htop hbottom h104 hnoTop hrun he hne
      with h | h | h | h
    · exact Or.inl h
    · exact absurd h hnot3
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)

/-! ## Choice 3 -/

/-- The atoms of a pair. -/
def pairAtoms (pr : M.Atom × M.Atom) : Finset M.Atom := {pr.1, pr.2}

/-- **Proposition 12.5, Choice 3, on one component.**  On a full ov-connected
molecule with a family of pairwise disjoint strongly degenerate pairs, the
complete execution of UP from the whole molecule is a legal cutting
sequence ending in elementary molecules with
`#pairs ≤ #good + 2·(#{2} + #{33} + #{4})`, `#{4} ≤ 1`, and
`#{4} − (#{2} + #{33}) = |M| − #bond` (equation (12.8)). -/
theorem prop125_choice3_ports (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments) (hfull : M.IsFull)
    (hnoTop : M.NoCTopFixedEnd) (hconn : M.IsOvConnected Finset.univ)
    (hne : (Finset.univ : Finset M.Atom).Nonempty) {d : ℕ} (epsilon : ℝ)
    (R₀ : Set (Definition94Variables d M)) (hconst : SegmentConstant M R₀)
    (links : InitialLinkData M) (layers : LayerData M) (pairs : Finset (M.Atom × M.Atom))
    (hsd : ∀ pr ∈ pairs, (GoodnessContext.mk epsilon R₀ links layers :
      GoodnessContext d M).ChoiceThreePortPair pr.1 pr.2)
    (hdisj : ∀ pr ∈ pairs, ∀ pr' ∈ pairs, pr ≠ pr' → Disjoint (pairAtoms pr) (pairAtoms pr')) :
    ∃ (steps : List (UpState M × Finset M.Atom)) (fin : UpState M),
      M.ToyUpRun M.initialUpState steps fin ∧ fin.remaining = ∅ ∧
      (OperationTree.branchOfCuts M (Definition94Variables d M) (M.upRunCuts steps) 0).Legal
        (baseState M R₀) ∧
      ((OperationTree.branchOfCuts M (Definition94Variables d M) (M.upRunCuts steps) 0).run
        (baseState M R₀)).molecule = M.upRunPieces steps ∧
      (∀ X ∈ M.upRunPieces steps, X.IsElementary) ∧
      pairs.card ≤ (GoodnessContext.mk epsilon R₀ links layers : GoodnessContext d M).goodCount
        (M.upRunPieces steps) +
        2 * (M.toyUpCount M.PieceIsTwo steps + M.toyUpCount M.PieceIsThirtyThree steps +
          M.toyUpCount M.PieceIsFour steps) ∧
      M.toyUpCount M.PieceIsFour steps ≤ 1 ∧
      GoodnessContext.fourCount (M.upRunPieces steps) ≤ M.toyUpCount M.PieceIsFour steps ∧
      (M.toyUpCount M.PieceIsFour steps : ℤ) -
        ((M.toyUpCount M.PieceIsTwo steps : ℤ) + (M.toyUpCount M.PieceIsThirtyThree steps : ℤ)) =
        ((Finset.univ : Finset M.Atom).card : ℤ) - (M.bondCount : ℤ) := by
  classical
  set ctx : GoodnessContext d M := ⟨epsilon, R₀, links, layers⟩ with hctx
  obtain ⟨fin, hreach, hfin⟩ := M.exists_terminal_upRun_initial hacyclic
  obtain ⟨steps, hrun⟩ := M.toyUpRun_of_upReaches hreach
  have hinv₀ := M.toyUp_initial_invariant
  have hmono₀ := M.monoProperty_initialUpState hnoTop
  have hdeg4 : ∀ a : M.Atom, M.degreeIn Finset.univ a = 4 := by
    intro a
    rw [M.degreeIn_univ_eq_degree hpath hacyclic]
    exact (M.forall_degree_eq_four_iff_isFull hpath hacyclic htop hbottom).mpr hfull a
  -- the cutting sequence
  have hwhole : ([CutComponent.whole M] : M.CutMolecule) =
      [] ++ CutMolecule.optional (CutComponent.remainderOf M M.initialUpState.remaining) := by
    rw [CutMolecule.optional_of_ne _ (Finset.nonempty_iff_ne_empty.mp hne)]
    rfl
  have hrunEq := hrun.run_ofCuts M (Definition94Variables d M) hinv₀ [] R₀
  have hlegal := hrun.legal_ofCuts M (Definition94Variables d M) hinv₀ [] R₀
  simp only [List.length_nil] at hrunEq hlegal
  have hfinal : CutMolecule.optional (CutComponent.remainderOf M fin.remaining) = [] :=
    CutMolecule.optional_of_eq _ hfin
  refine ⟨steps, fin, hrun, hfin, ?_, ?_, ?_, ?_, ?_, M.fourCount_upRunPieces_le hpath hacyclic hreg steps, ?_⟩
  · show (OperationTree.branchOfCuts M _ (M.upRunCuts steps) 0).Legal ⟨[CutComponent.whole M], R₀⟩
    rw [hwhole]; exact hlegal
  · show ((OperationTree.branchOfCuts M _ (M.upRunCuts steps) 0).run
      ⟨[CutComponent.whole M], R₀⟩).molecule = _
    rw [hwhole, hrunEq]
    simp [hfinal]
  · intro X hX
    obtain ⟨st, A, hmem, hA, rfl⟩ := M.exists_step_of_mem_upRunPieces steps hX
    have hspec := hrun.entry_spec M hpath hacyclic hreg htop hbottom h104 hinv₀ hmono₀ (st, A) hmem
    exact (CutComponent.piece_remainderOf_isElementary_iff M hpath hacyclic hreg _ _).mpr
      (hspec.2.2 (Finset.nonempty_iff_ne_empty.mpr hA))
  · -- the pairs and the good molecules
    have hbadcard := M.card_not_cutAsThree_le hpath hacyclic hreg htop hbottom h104 hnoTop hrun hfin
    -- pairs with an atom not cut as `{3}`
    have hbadpairs : (pairs.filter fun pr => ¬ (M.CutAsThree steps pr.1 ∧ M.CutAsThree steps pr.2)).card
        ≤ (Finset.univ.filter fun a : M.Atom => ¬ M.CutAsThree steps a).card := by
      refine Finset.card_le_card_of_forall_subsingleton (fun pr a => a ∈ pairAtoms pr) ?_ ?_
      · intro pr hpr
        rw [Finset.mem_filter, not_and_or] at hpr
        rcases hpr.2 with h | h
        · exact ⟨pr.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, by simp [pairAtoms]⟩
        · exact ⟨pr.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, by simp [pairAtoms]⟩
      · intro a _ pr hpr pr' hpr'
        by_contra hne'
        exact Finset.disjoint_left.mp (hdisj pr (Finset.mem_filter.mp hpr.1).1 pr'
          (Finset.mem_filter.mp hpr'.1).1 hne') hpr.2 hpr'.2
    -- pairs with both atoms cut as `{3}` give distinct good molecules
    have hgoodpairs : (pairs.filter fun pr => M.CutAsThree steps pr.1 ∧ M.CutAsThree steps pr.2).card
        ≤ ctx.goodCount (M.upRunPieces steps) := by
      rw [ctx.goodCount_eq_card_goodIndices]
      refine Finset.card_le_card_of_forall_subsingleton
        (fun pr i => ∃ X : M.CutComponent, (M.upRunPieces steps)[i]? = some X ∧
          ∃ a, X.atoms = {a} ∧ a ∈ pairAtoms pr) ?_ ?_
      · intro pr hpr
        obtain ⟨hprmem, h1, h2⟩ := Finset.mem_filter.mp hpr
        obtain ⟨pre₁, st₁, post₁, hs₁, hdeg₁⟩ := h1
        obtain ⟨pre₂, st₂, post₂, hs₂, hdeg₂⟩ := h2
        have hsd' := hsd pr hprmem
        -- which atom is cut first
        have hgood : ∃ (pre : List (UpState M × Finset M.Atom)) (st : UpState M)
            (post : List (UpState M × Finset M.Atom)) (a : M.Atom), a ∈ pairAtoms pr ∧
            steps = pre ++ (st, {a}) :: post ∧
            ctx.IsGoodThree (M.upRunPieces pre) ((CutComponent.remainderOf M st.remaining).piece {a}) := by
          by_cases hmem : pr.1 ∈ st₂.remaining
          · -- `pr.2` is cut first: then `pr.1` is cut later, after `pr.2`
            have hn2 : pr.2 ∉ st₁.remaining := by
              -- `pr.2`'s step lies before `pr.1`'s step
              have hmem₂ : (st₂, {pr.2}) ∈ pre₁ := by
                rcases prefix_cases hs₂ hs₁ with ⟨_, hEq⟩ | hmem₂ | hmem₁
                · exfalso
                  have := congrArg Prod.snd hEq
                  simp only at this
                  exact hsd'.1 (Finset.singleton_inj.mp this).symm
                · exact hmem₂
                · exfalso
                  -- `pr.1` cut before `pr.2`, but `pr.1` survives at `st₂`
                  obtain ⟨mid, hrunA, hrunB⟩ := (ToyUpRun.append_iff M pre₂ _).mp (hs₂ ▸ hrun)
                  obtain ⟨hmid, _⟩ := (ToyUpRun.cons_iff M _ _).mp hrunB
                  simp only at hmid
                  subst hmid
                  exact absurd hmem (hrunA.notMem_remaining_of_mem_cut M hmem₁ (by simp))
              obtain ⟨mid, hrunA, hrunB⟩ := (ToyUpRun.append_iff M pre₁ _).mp (hs₁ ▸ hrun)
              obtain ⟨hmid, _⟩ := (ToyUpRun.cons_iff M _ _).mp hrunB
              simp only at hmid
              subst hmid
              exact hrunA.notMem_remaining_of_mem_cut M hmem₂ (by simp)
            exact ⟨pre₁, st₁, post₁, pr.1, by simp [pairAtoms], hs₁,
              M.isGoodThree_of_pair_ports hpath hacyclic hreg htop hbottom hfull hnoTop ctx hconst
                hsd'.symm hrun hfin hs₁ hdeg₁ hn2⟩
          · exact ⟨pre₂, st₂, post₂, pr.2, by simp [pairAtoms], hs₂,
              M.isGoodThree_of_pair_ports hpath hacyclic hreg htop hbottom hfull hnoTop ctx hconst
                hsd' hrun hfin hs₂ hdeg₂ hmem⟩
        obtain ⟨pre, st, post, a, ha, hs, hgood⟩ := hgood
        have hdecomp : M.upRunPieces steps = M.upRunPieces pre ++
            (CutComponent.remainderOf M st.remaining).piece {a} :: M.upRunPieces post :=
          M.upRunPieces_eq_of_steps_eq hs (Finset.singleton_ne_empty a)
        obtain ⟨hi, hget⟩ := ctx.mem_goodIndices_of_decomposition hdecomp (Or.inl hgood)
        exact ⟨_, hi, _, hget, a, CutComponent.piece_atoms _ _, ha⟩
      · intro i _ pr hpr pr' hpr'
        obtain ⟨X, hX, a, hXa, ha⟩ := hpr.2
        obtain ⟨X', hX', a', hXa', ha'⟩ := hpr'.2
        rw [hX] at hX'
        obtain rfl := Option.some.inj hX'
        rw [hXa] at hXa'
        have haa : a' = a := (Finset.singleton_inj.mp hXa').symm
        subst haa
        by_contra hne'
        exact Finset.disjoint_left.mp (hdisj pr (Finset.mem_filter.mp hpr.1).1 pr'
          (Finset.mem_filter.mp hpr'.1).1 hne') ha ha'
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := pairs) (p := fun pr => M.CutAsThree steps pr.1 ∧ M.CutAsThree steps pr.2)
    omega
  · -- `#{4} ≤ 1`
    have h := hrun.countFourIn_le_one M hpath hacyclic hreg htop hbottom hconn hinv₀ hmono₀
    have hcongr : M.toyUpCount (fun S A => A ⊆ Finset.univ ∧ M.PieceIsFour S A) steps =
        M.toyUpCount M.PieceIsFour steps := by
      unfold toyUpCount
      congr 1
      exact List.filter_congr fun e _ => by simp
    rw [hcongr] at h
    exact h
  · -- equation (12.8)
    have h := M.toyUp_complete_equation_12_1 hpath hacyclic hreg htop hbottom h104 hnoTop
      (fun a => Or.inr (hdeg4 a)) hrun hfin
    have h3 : M.degreeThreeCount = 0 := by
      unfold degreeThreeCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a _ ha
      rw [hdeg4 a] at ha
      exact absurd ha (by decide)
    rw [h3] at h
    simpa using h

theorem prop125_choice3 (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments) (hfull : M.IsFull)
    (hnoTop : M.NoCTopFixedEnd) (hconn : M.IsOvConnected Finset.univ)
    (hne : (Finset.univ : Finset M.Atom).Nonempty) {d : ℕ} (epsilon : ℝ)
    (R₀ : Set (Definition94Variables d M)) (hconst : SegmentConstant M R₀)
    (links : InitialLinkData M) (layers : LayerData M) (pairs : Finset (M.Atom × M.Atom))
    (hsd : ∀ pr ∈ pairs, (GoodnessContext.mk epsilon R₀ links layers :
      GoodnessContext d M).StronglyDegeneratePair pr.1 pr.2)
    (hdisj : ∀ pr ∈ pairs, ∀ pr' ∈ pairs, pr ≠ pr' → Disjoint (pairAtoms pr) (pairAtoms pr')) :
    ∃ (steps : List (UpState M × Finset M.Atom)) (fin : UpState M),
      M.ToyUpRun M.initialUpState steps fin ∧ fin.remaining = ∅ ∧
      (OperationTree.branchOfCuts M (Definition94Variables d M) (M.upRunCuts steps) 0).Legal
        (baseState M R₀) ∧
      ((OperationTree.branchOfCuts M (Definition94Variables d M) (M.upRunCuts steps) 0).run
        (baseState M R₀)).molecule = M.upRunPieces steps ∧
      (∀ X ∈ M.upRunPieces steps, X.IsElementary) ∧
      pairs.card ≤ (GoodnessContext.mk epsilon R₀ links layers : GoodnessContext d M).goodCount
        (M.upRunPieces steps) +
        2 * (M.toyUpCount M.PieceIsTwo steps + M.toyUpCount M.PieceIsThirtyThree steps +
          M.toyUpCount M.PieceIsFour steps) ∧
      M.toyUpCount M.PieceIsFour steps ≤ 1 ∧
      GoodnessContext.fourCount (M.upRunPieces steps) ≤ M.toyUpCount M.PieceIsFour steps ∧
      (M.toyUpCount M.PieceIsFour steps : ℤ) -
        ((M.toyUpCount M.PieceIsTwo steps : ℤ) + (M.toyUpCount M.PieceIsThirtyThree steps : ℤ)) =
        ((Finset.univ : Finset M.Atom).card : ℤ) - (M.bondCount : ℤ) := by
  apply M.prop125_choice3_ports hpath hacyclic hreg htop hbottom h104 hfull hnoTop hconn
    hne epsilon R₀ hconst links layers pairs _ hdisj
  intro pr member
  obtain ⟨different, _adjacent, _layer, e, e', owner, owner', four, free, free',
    _fixing, regular, regular', near, _velocity⟩ := hsd pr member
  exact ⟨different, e, e', owner, owner', four, free, free', regular, regular', near⟩

end Boltzmann.Molecule.RawIncidence
