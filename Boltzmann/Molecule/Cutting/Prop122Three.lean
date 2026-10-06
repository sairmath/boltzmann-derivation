module

public import Boltzmann.Molecule.Cutting.UpSigma

/-!
# Proposition 12.2(3): the `{33A}` molecules of UP

Locked source: arXiv:2408.07818v3, Proposition 12.2(3), printed page 127,
and its proof, printed page 128:

> "In (3)–(4) below we assume `M` has no deg 2 atoms.
>  (3) If `M` contains a cycle or contains at least two deg 3 atoms, then
>      `#{33A} ≥ 1`.  If not (i.e. `M` is a tree and contains at most one deg 3
>      atom), then all the elementary molecules are `{3}` molecules with at
>      most one exception which might be a `{4}` molecule."

> "We claim that if `#{33A} = 0`, then necessarily also `#{2} = 0`.  Assume the
> contrary, consider the first atom `m` that has deg 2 when it is cut, and
> consider the cutting operation that turns `m` into deg 2, which must be
> cutting a single atom `p` (otherwise `p` would belong to a `{33A}` molecule).
> Note that `m` must have deg 3 at the time `p` is cut (because cutting `p`
> only generates one fixed end at `m`, see Proposition 10.4 (2)), and `p` also
> has deg 3 or 4 when it is cut (it cannot have deg 2 because `m` is the
> first).  If `p` has deg 4 when it is cut (so `{p}` is cut as a `{4}`
> molecule), then by the proof in (2) we know that all atoms must have deg 4
> initially, and `p` must the first atom cut; but that would imply that `m`
> has deg 4 at the time `p` is cut, contradiction.  We now know that `{p}` is
> cut as a `{3}` molecule, and both `p` and `m` have deg 3 at the time `p` is
> cut.  As `p` must be an ov-parent or ov-child of `m` at this time (because
> cutting `p` creates a fixed end at `m`), by Definition 12.1 (3), we know that
> we should have cut `p` together with another atom instead of cutting it
> alone as a `{3}` molecule, contradiction."

> "Since `M` is connected, we know `|M| − #bond ≤ 1`, with equality if and
> only if `M` is a tree.  Now, if `#{33A} = 0` (thus `#{2} = 0`), then we have
> `#{4} + |M3| = |M| − #bond` by (12.1), which is only possible when
> `|M| − #bond = 1` (so `M` is a tree) and `|M3| ≤ 1`; conversely, if `M` is a
> tree and has at most one deg 3 atom, then `|M| − #bond = 1` and
> `|M3| + #{4} = 1` by (2), so we get `#{2} = #{33A} = 0`.  This proves (3)."

The "first atom of degree 2" argument is organised as an invariant: from a
state without degree-2 atoms, a legal step of UP that does not cut a `{33}`
molecule leads to a state without degree-2 atoms.  "Cycle" and "tree" are
read through Definition 3.13's recollision number of the whole molecule,
`ρ = #bond − |M| + #comp`, whose nonnegativity is Remark 3.14; "connected" is
the ov-connectivity already used in Proposition 12.2(2), shown here to give a
single bond component.  Every `{33}` molecule cut by UP is a `{33A}` molecule
by Proposition 12.2(1), so the counts below are stated for `{33}` pieces.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

attribute [local instance] Classical.propDecidable

/-! ## Ports on one edge and one side coincide -/

/-- An edge carries at most one port on each local side. -/
theorem eq_of_portEdge_eq_of_portSide_eq (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {p q : M.Port}
    (hedge : M.portEdge p = M.portEdge q) (hside : M.portSide p = M.portSide q) :
    p = q := by
  classical
  cases hform : M.edgeForm (M.portEdge p) with
  | bond =>
      have hp := hpath.bondOrientation.eq_portOnSide ⟨M.portEdge p, hform⟩
        (M.portSide p) rfl rfl
      have hq := hpath.bondOrientation.eq_portOnSide ⟨M.portEdge p, hform⟩
        (M.portSide p) hedge.symm hside.symm
      exact hp.trans hq.symm
  | nonemptyEnd status =>
      exact M.nonemptyEnd_unique_port hpath hform rfl hedge.symm
  | emptyEnd =>
      exfalso
      have hzero := hpath.emptyEndArity _ hform
      have hmem : p ∈ M.portsOfEdge (M.portEdge p) := (M.mem_portsOfEdge _ _).mpr rfl
      have hpos := Finset.card_pos.mpr ⟨p, hmem⟩
      omega

/-! ## Ov-connectivity is bond connectivity -/

/-- An edge carried on the top side of one atom and on the bottom side of
another is a bond from the second to the first. -/
theorem parentVia_of_top_bottom (M : RawIncidence) (hpath : M.LinePathWellFormed)
    {e : M.Edge} {x y : M.Atom} (hx : M.EdgeAtAtomOnSide x .top e)
    (hy : M.EdgeAtAtomOnSide y .bottom e) : M.ParentVia e y x := by
  classical
  refine ⟨?_, hy, hx⟩
  obtain ⟨p, hpatom, hpside, hpedge⟩ := M.exists_port_of_edgeAtAtomOnSide hx
  obtain ⟨q, hqatom, hqside, hqedge⟩ := M.exists_port_of_edgeAtAtomOnSide hy
  cases hform : M.edgeForm e with
  | bond => rfl
  | nonemptyEnd status =>
      exfalso
      have hpq : p = q := M.nonemptyEnd_unique_port hpath hform hpedge hqedge
      rw [hpq, hqside] at hpside
      exact Side.noConfusion hpside
  | emptyEnd =>
      exfalso
      have hzero := hpath.emptyEndArity e hform
      have hmem : p ∈ M.portsOfEdge e := (M.mem_portsOfEdge _ _).mpr hpedge
      have hpos := Finset.card_pos.mpr ⟨p, hmem⟩
      omega

/-- Along a serial chain of edges the atoms carrying its ends are joined by
bonds through the intermediate O-atoms. -/
theorem sameBondComponent_univ_of_chain (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {f e : M.Edge}
    (hchain : Relation.ReflTransGen M.OSerialNext f e) :
    ∀ {x y : M.Atom}, M.EdgeAtAtomOnSide x .top f → M.EdgeAtAtomOnSide y .bottom e →
      M.SameBondComponentWithin Finset.univ ⟨x, Finset.mem_univ x⟩
        ⟨y, Finset.mem_univ y⟩ := by
  induction hchain using Relation.ReflTransGen.head_induction_on with
  | refl =>
      intro x y hx hy
      exact Relation.EqvGen.rel _ _ (Or.inr ⟨e, M.parentVia_of_top_bottom hpath hx hy⟩)
  | @head f g hstep _ ih =>
      intro x y hx hy
      obtain ⟨o, _, hserial⟩ := hstep
      have hxo : M.SameBondComponentWithin Finset.univ ⟨x, Finset.mem_univ x⟩
          ⟨o, Finset.mem_univ o⟩ :=
        Relation.EqvGen.rel _ _ (Or.inr ⟨f, M.parentVia_of_top_bottom hpath hx hserial.1⟩)
      exact Relation.EqvGen.trans _ _ _ hxo (ih hserial.2.1 hy)

/-- Ov-adjacent atoms lie in one bond component. -/
theorem sameBondComponent_univ_of_ovAdjacent (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {a b : M.Atom} (h : M.OvAdjacent a b) :
    M.SameBondComponentWithin Finset.univ ⟨a, Finset.mem_univ a⟩
      ⟨b, Finset.mem_univ b⟩ := by
  rcases h with ⟨upper, lower, hupper, hlower, hchain⟩ |
    ⟨upper, lower, hupper, hlower, hchain⟩
  · exact Relation.EqvGen.symm _ _
      (M.sameBondComponent_univ_of_chain hpath hchain hlower hupper)
  · exact M.sameBondComponent_univ_of_chain hpath hchain hlower hupper

/-- Ov-connected atoms lie in one bond component. -/
theorem sameBondComponent_univ_of_ovConnected (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {a b : M.Atom} (h : M.OvConnected a b) :
    M.SameBondComponentWithin Finset.univ ⟨a, Finset.mem_univ a⟩
      ⟨b, Finset.mem_univ b⟩ := by
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | tail _ hstep ih =>
      exact Relation.EqvGen.trans _ _ _ ih
        (M.sameBondComponent_univ_of_ovAdjacent hpath hstep)

/-- **Connectedness.**  An ov-connected molecule has at most one bond
component. -/
theorem bondComponentNumber_univ_le_one_of_isOvConnected (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hconn : M.IsOvConnected Finset.univ) :
    M.bondComponentNumber Finset.univ ≤ 1 := by
  classical
  unfold bondComponentNumber
  refine Fintype.card_le_one_iff_subsingleton.mpr ⟨fun c d => ?_⟩
  induction c using Quotient.inductionOn with
  | _ a =>
      induction d using Quotient.inductionOn with
      | _ b =>
          apply Quotient.sound
          have h := M.sameBondComponent_univ_of_ovConnected hpath
            (hconn a.1 (Finset.mem_univ _) b.1 (Finset.mem_univ _))
          exact h

/-- A nonempty molecule has at least one bond component. -/
theorem one_le_bondComponentNumber_univ (M : RawIncidence)
    (hne : (Finset.univ : Finset M.Atom).Nonempty) :
    1 ≤ M.bondComponentNumber Finset.univ := by
  classical
  obtain ⟨a, _⟩ := hne
  unfold bondComponentNumber
  exact Fintype.card_pos_iff.mpr ⟨Quotient.mk _ ⟨a, Finset.mem_univ a⟩⟩

/-- Definition 3.13's bond count of the whole molecule is the number of
bonds. -/
theorem bondNumberWithin_univ (M : RawIncidence)
    (h : M.BondOrientationWellFormed) :
    M.bondNumberWithin h Finset.univ = M.bondCount := by
  classical
  unfold bondNumberWithin bondCount
  have hall : M.bondsWithin h Finset.univ = Finset.univ := by
    ext bond
    simp [mem_bondsWithin]
  rw [hall, Finset.card_univ, Fintype.card_subtype]
  rfl

/-- **Remark 3.14 for a connected molecule: `|M| − #bond ≤ 1`.** -/
theorem card_atoms_le_bondCount_add_one (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hconn : M.IsOvConnected Finset.univ) :
    (Finset.univ : Finset M.Atom).card ≤ M.bondCount + 1 := by
  have h := M.atomCard_le_bondNumber_add_componentNumber hpath.bondOrientation
    Finset.univ
  rw [M.bondNumberWithin_univ] at h
  have hcomp := M.bondComponentNumber_univ_le_one_of_isOvConnected hpath hconn
  omega

/-- **Definition 3.13 for a connected molecule.**  The molecule is cyclic
exactly when `#bond ≥ |M|`. -/
theorem isRecollisional_univ_iff (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hconn : M.IsOvConnected Finset.univ)
    (hne : (Finset.univ : Finset M.Atom).Nonempty) :
    M.IsRecollisional hpath.bondOrientation Finset.univ ↔
      (Finset.univ : Finset M.Atom).card ≤ M.bondCount := by
  have hcomp : M.bondComponentNumber Finset.univ = 1 :=
    le_antisymm (M.bondComponentNumber_univ_le_one_of_isOvConnected hpath hconn)
      (M.one_le_bondComponentNumber_univ hne)
  unfold IsRecollisional recollisionNumber
  rw [M.bondNumberWithin_univ, hcomp]
  push_cast
  omega

/-! ## Two atoms of an intact segment are ov-adjacent in the state -/

/-- Every other atom of the maximal ov-segment carried by a bottom port lies
below that port's atom, or above it and is then seen from the serial top port
of the same segment at that atom. -/
theorem seesAtom_or_serial_of_bottom (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {p : M.Port} (hside : M.portSide p = .bottom)
    {b : M.Atom} (hb : b ∈ M.segmentAtoms (M.portEdge p))
    (hne : b ≠ M.portAtom p) :
    M.SeesAtom p b ∨ ∃ p' : M.Port, M.portAtom p' = M.portAtom p ∧
      M.portSide p' = .top ∧
      M.SameMaximalOvSegment (M.portEdge p) (M.portEdge p') ∧ M.SeesAtom p' b := by
  classical
  cases hkind : M.atomKind (M.portAtom p) with
  | C => exact Or.inl (M.seesAtom_of_cAtom_bottom hpath hside hkind hb hne)
  | O =>
      obtain ⟨r, hratom, hrsame⟩ := (M.mem_segmentAtoms _ _).mp hb
      have hinc : M.EdgeAtAtomOnSide (M.portAtom p) .bottom (M.portEdge p) :=
        (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, hside, rfl⟩
      obtain ⟨u, hu⟩ := M.exists_serialAt_upper hpath hinc
      have hpu : M.OSerialNext (M.portEdge p) u := ⟨M.portAtom p, hkind, hu⟩
      obtain ⟨p', hp'atom, hp'side, hp'edge⟩ := M.exists_port_of_edgeAtAtomOnSide hu.2.1
      have hrp : M.portEdge r ≠ M.portEdge p ∨ M.portSide r = .top := by
        by_cases hedge : M.portEdge r = M.portEdge p
        · right
          by_contra hrtop
          have hrbottom : M.portSide r = .bottom := by
            cases h : M.portSide r with
            | bottom => rfl
            | top => exact absurd h hrtop
          have := M.eq_of_portEdge_eq_of_portSide_eq hpath hedge
            (hrbottom.trans hside.symm)
          exact hne (hratom.symm.trans (congrArg M.portAtom this))
        · exact Or.inl hedge
      rcases M.reflTransGen_oSerialNext_total hpath hrsame with hforward | hbackward
      · -- the edge of `p` lies at or below the edge of `r`
        by_cases hedge : M.portEdge r = M.portEdge p
        · have hrtop : M.portSide r = .top := by
            rcases hrp with h | h
            · exact absurd hedge h
            · exact h
          refine Or.inl (Or.inl ⟨hside, M.portEdge r, ?_, ?_⟩)
          · exact (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨r, hratom, hrtop, rfl⟩
          · rw [hedge]
        · rcases Relation.ReflTransGen.cases_head hforward with hEq | ⟨g, hg, hgr⟩
          · exact absurd hEq.symm hedge
          · have hgu : g = u := hpath.oSerialNext_right_unique hg hpu
            subst hgu
            refine Or.inr ⟨p', hp'atom, hp'side, ?_, ?_⟩
            · rw [hp'edge]
              exact M.sameMaximalOvSegment_of_oSerialNext hpu
            · cases hrside : M.portSide r with
              | bottom =>
                  refine Or.inr ⟨hp'side, M.portEdge r, ?_, ?_⟩
                  · exact (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨r, hratom, hrside, rfl⟩
                  · rw [hp'edge]; exact hgr
              | top =>
                  have hrinc : M.EdgeAtAtomOnSide b .top (M.portEdge r) :=
                    (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨r, hratom, hrside, rfl⟩
                  by_cases hur : g = M.portEdge r
                  · exfalso
                    have := M.eq_of_portEdge_eq_of_portSide_eq hpath
                      (hp'edge.trans hur) (hp'side.trans hrside.symm)
                    exact hne (hratom.symm.trans (congrArg M.portAtom this).symm
                      |>.trans hp'atom)
                  · rcases Relation.ReflTransGen.cases_tail hgr with hEq | ⟨g', hg', hstep⟩
                    · exact absurd hEq.symm hur
                    · cases hbkind : M.atomKind b with
                      | O =>
                          obtain ⟨l, hl⟩ := M.exists_serialAt_lower hpath hrinc
                          have hlr : M.OSerialNext l (M.portEdge r) := ⟨b, hbkind, hl⟩
                          have hgl : g' = l := hpath.oSerialNext_left_unique hstep hlr
                          subst hgl
                          refine Or.inr ⟨hp'side, g', hl.1, ?_⟩
                          rw [hp'edge]; exact hg'
                      | C =>
                          exfalso
                          have hall := M.reflTransGen_oSerialNext_of_cAtom_top hpath
                            hrinc hbkind ((M.sameMaximalOvSegment_symm hrsame).trans
                              (M.sameMaximalOvSegment_of_oSerialNext hpu))
                          exact hpath.edgePrecedes_asymm
                            (M.edgePrecedes_of_reflTransGen_oSerialNext hgr hur)
                            (M.edgePrecedes_of_reflTransGen_oSerialNext hall
                              (Ne.symm hur))
      · -- the edge of `r` lies at or below the edge of `p`
        cases hrside : M.portSide r with
        | top =>
            refine Or.inl (Or.inl ⟨hside, M.portEdge r, ?_, hbackward⟩)
            exact (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨r, hratom, hrside, rfl⟩
        | bottom =>
            have hrinc : M.EdgeAtAtomOnSide b .bottom (M.portEdge r) :=
              (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨r, hratom, hrside, rfl⟩
            have hedge : M.portEdge r ≠ M.portEdge p := by
              rcases hrp with h | h
              · exact h
              · rw [h] at hrside; exact absurd hrside (fun hEq => Side.noConfusion hEq)
            rcases Relation.ReflTransGen.cases_head hbackward with hEq | ⟨g, hg, hgp⟩
            · exact absurd hEq hedge
            · cases hbkind : M.atomKind b with
              | O =>
                  obtain ⟨ub, hub⟩ := M.exists_serialAt_upper hpath hrinc
                  have hrub : M.OSerialNext (M.portEdge r) ub := ⟨b, hbkind, hub⟩
                  have hgub : g = ub := hpath.oSerialNext_right_unique hg hrub
                  subst hgub
                  exact Or.inl (Or.inl ⟨hside, g, hub.2.1, hgp⟩)
              | C =>
                  exfalso
                  have hall := M.reflTransGen_oSerialNext_of_cAtom_bottom hpath hrinc
                    hbkind (M.sameMaximalOvSegment_symm hrsame)
                  exact hpath.edgePrecedes_asymm
                    (M.edgePrecedes_of_reflTransGen_oSerialNext hbackward hedge)
                    (M.edgePrecedes_of_reflTransGen_oSerialNext hall (Ne.symm hedge))

/-- **Definition 8.4(1) in a state.**  Two distinct atoms of an intact maximal
ov-segment, one of which carries a bottom port of it, are ov-adjacent in the
state. -/
theorem ovParentIn_or_of_bottom_port (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {S : Finset M.Atom} {p : M.Port}
    (hside : M.portSide p = .bottom) (hint : M.SegmentIntact S (M.portEdge p))
    {b : M.Atom} (hb : b ∈ M.segmentAtoms (M.portEdge p))
    (hne : b ≠ M.portAtom p) :
    M.OvParentIn S (M.portAtom p) b ∨ M.OvParentIn S b (M.portAtom p) := by
  rcases M.seesAtom_or_serial_of_bottom hpath hside hb hne with hsees |
    ⟨p', hp'atom, hp'side, hp'same, hp'sees⟩
  · exact Or.inl ⟨p, rfl, hside, hint, hne, hsees⟩
  · obtain ⟨q, hqatom, hqside, hqsame, hqsees⟩ :=
      M.exists_bottom_port_of_seesAtom_top hp'side hp'sees
    refine Or.inr ⟨q, hqatom, hqside, ?_, Ne.symm hne, ?_⟩
    · exact (M.segmentIntact_congr S (hp'same.trans hqsame)).mp hint
    · rw [hp'atom] at hqsees
      exact hqsees

/-! ## No degree-2 atom appears unless a `{33}` molecule is cut -/

/-- **The "first atom of degree 2" argument.**  From a state without
degree-2 atoms, a legal step of UP that does not cut a `{33}` molecule leads
to a state without degree-2 atoms. -/
theorem noDegreeTwo_step (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (h104 : M.NoTwoOvSegments) (hconn : M.IsOvConnected Finset.univ)
    {st st' : UpState M} {A : Finset M.Atom} (hstep : M.UpStep st A st')
    (hinv : M.UpInvariant st) (hmono : M.MonoProperty st)
    (hnot33 : ¬ M.PieceIsThirtyThree st.remaining A)
    (hno2 : ∀ a ∈ st.remaining, M.degreeIn st.remaining a ≠ 2) :
    ∀ a ∈ st'.remaining, M.degreeIn st'.remaining a ≠ 2 := by
  classical
  cases hstep with
  | @degTwo n _ hn hdeg => exact absurd hdeg (hno2 n hn)
  | chooseDegThree _ _ _ => exact hno2
  | chooseAny _ _ _ _ => exact hno2
  | @cutSingle m hhigh hpair =>
      intro k hk hk2
      change k ∈ st.remaining.erase m at hk
      change M.degreeIn (st.remaining.erase m) k = 2 at hk2
      have hm : m ∈ st.remaining := hinv.focus_subset hhigh.1
      obtain ⟨hkm, hkS⟩ := Finset.mem_erase.mp hk
      -- `k` had degree 3 and received exactly one new fixed end
      have hbounds := M.degreeIn_erase_bounds hpath hacyclic hreg h104
        (S := st.remaining) (b := m) (n := k) hkm hk
      have hk3 : M.degreeIn st.remaining k = 3 := by
        have := hno2 k hkS
        omega
      have hlaw := M.degreeIn_add_card_newlyFixedPortsAt hpath hreg
        (Finset.erase_subset m st.remaining) hk
      have hcard : (M.newlyFixedPortsAt st.remaining (st.remaining.erase m) k).card = 1 := by
        omega
      obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega :
        0 < (M.newlyFixedPortsAt st.remaining (st.remaining.erase m) k).card)
      obtain ⟨hqint, hqbroken, hmq⟩ := M.mem_segmentAtoms_of_mem_newlyFixedPortsAt_erase hq
      rw [mem_newlyFixedPortsAt] at hq
      obtain ⟨hqatom, hqold, hqnew⟩ := hq
      -- `m` and `k` are ov-adjacent in the pre-cut state
      have hov : M.OvParentIn st.remaining k m ∨ M.OvParentIn st.remaining m k := by
        cases hqside : M.portSide q with
        | bottom =>
            have := M.ovParentIn_or_of_bottom_port hpath hqside hqint hmq
              (by rw [hqatom]; exact Ne.symm hkm)
            rwa [hqatom] at this
        | top =>
            have hC : M.atomKind (M.portAtom q) = .C := by
              by_contra hnotC
              have hO : M.atomKind (M.portAtom q) = .O := by
                cases h : M.atomKind (M.portAtom q) with
                | C => exact absurd h hnotC
                | O => rfl
              have := M.portForm_of_broken_oAtom_top hqbroken hO hqside
              rw [this] at hqnew
              exact EndStatus.noConfusion (EdgeForm.nonemptyEnd.inj hqnew)
            obtain ⟨b, _, hbT, hbparent, _, _, _⟩ :=
              M.exists_cut_ovParent_of_newlyFixed_top hpath
                (Finset.erase_subset m st.remaining) hC hqside (hqatom ▸ hk) hqold hqnew
            have hbm : b = m := by
              by_contra hne
              exact hbT (Finset.mem_erase.mpr ⟨hne, M.mem_of_ovParentIn hbparent |>.1⟩)
            rw [hbm, hqatom] at hbparent
            exact Or.inr hbparent
      -- `m` had degree 3 or 4 when cut
      have hm2 := M.two_le_degreeIn_of_monoProperty hpath hacyclic hreg htop hbottom
        hmono hm
      have hm4 := M.degreeIn_add_card_fixedPortsIn htop hbottom st.remaining m
      have hmne := hno2 m hm
      by_cases hm3 : M.degreeIn st.remaining m = 3
      · exact hpair ⟨hm3, k, hkS, hkm, hk3, hov⟩
      · have hmfour : M.degreeIn st.remaining m = 4 := by omega
        have hfour : M.PieceIsFour st.remaining {m} :=
          M.pieceIsFour_of_degreeIn_eq_four hpath hreg hmfour
        have hfull := M.isFull_of_pieceIsFour hpath hacyclic hreg htop hbottom hconn
          (UpStep.cutSingle hhigh hpair) hinv hmono hfour
        have huniv := M.remaining_eq_univ_of_pieceIsFour hpath hacyclic hreg htop
          hbottom hconn (UpStep.cutSingle hhigh hpair) hinv hmono hfour
        have hk4 : M.degreeIn st.remaining k = 4 := by
          rw [huniv, M.degreeIn_univ_eq_degree hpath hacyclic]
          exact (M.forall_degree_eq_four_iff_isFull hpath hacyclic htop hbottom).mpr
            hfull k
        omega
  | @cutPair m k hhigh hdegm hk hkm hdegk hov =>
      exfalso
      apply hnot33
      have hshape := M.upStep_pieceShape hpath hacyclic hreg htop hbottom h104
        (UpStep.cutPair hhigh hdegm hk hkm hdegk hov) hinv hmono ⟨m, by simp⟩
      have hcard : ({m, k} : Finset M.Atom).card = 2 := Finset.card_pair (Ne.symm hkm)
      rcases hshape with h | h | h | h
      · have := M.card_eq_one_of_pieceIsTwo h; omega
      · have := M.card_eq_one_of_pieceIsThree h; omega
      · have := M.card_eq_one_of_pieceIsFour h; omega
      · exact h.1

/-- A recorded execution that cuts no `{33}` molecule, started without
degree-2 atoms, cuts no `{2}` molecule. -/
theorem ToyUpRun.countTwo_eq_zero_of_countThirtyThree_eq_zero (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hconn : M.IsOvConnected Finset.univ) {st fin : UpState M}
    {steps : List (UpState M × Finset M.Atom)} (hrun : M.ToyUpRun st steps fin)
    (hinv : M.UpInvariant st) (hmono : M.MonoProperty st)
    (hno2 : ∀ a ∈ st.remaining, M.degreeIn st.remaining a ≠ 2)
    (hnot33 : M.toyUpCount M.PieceIsThirtyThree steps = 0) :
    M.toyUpCount M.PieceIsTwo steps = 0 := by
  classical
  induction hrun with
  | nil => simp [toyUpCount]
  | @cons st st' fin A steps hstep _ ih =>
      rw [toyUpCount_cons] at hnot33 ⊢
      have hhead : ¬ M.PieceIsThirtyThree st.remaining A := by
        intro h
        rw [ite_eq_left h] at hnot33
        omega
      have htail : M.toyUpCount M.PieceIsThirtyThree steps = 0 := by
        rw [ite_eq_right hhead] at hnot33
        omega
      have hnot2 : ¬ M.PieceIsTwo st.remaining A := by
        rintro ⟨n, hAeq, hnTwo⟩
        have hn : n ∈ st.remaining := hstep.cut_subset hinv (by rw [hAeq]; simp)
        have hdeg : M.degreeIn st.remaining n = 2 := by
          rw [← M.pieceDegree_singleton hpath hreg, ← hAeq]
          exact hnTwo.1
        exact hno2 n hn hdeg
      rw [ite_eq_right hnot2, Nat.add_zero]
      exact ih (hstep.upInvariant hinv)
        (M.monoProperty_step hpath hacyclic hreg htop hbottom hstep hinv hmono)
        (M.noDegreeTwo_step hpath hacyclic hreg htop hbottom h104 hconn hstep hinv
          hmono hhead hno2) htail

/-! ## Proposition 12.2(3) -/

/-- Under (MONO) and the absence of degree-2 atoms every atom has degree 3
or 4. -/
theorem degreeIn_univ_three_or_four (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTop : M.NoCTopFixedEnd)
    (hno2 : ∀ a : M.Atom, M.degreeIn Finset.univ a ≠ 2) (a : M.Atom) :
    M.degreeIn Finset.univ a = 3 ∨ M.degreeIn Finset.univ a = 4 := by
  have h2 := M.two_le_degreeIn_of_monoProperty hpath hacyclic hreg htop hbottom
    (M.monoProperty_initialUpState hnoTop) (a := a) (Finset.mem_univ a)
  have h4 := M.degreeIn_add_card_fixedPortsIn htop hbottom Finset.univ a
  have hne := hno2 a
  change 2 ≤ M.degreeIn Finset.univ a at h2
  omega

/-- No degree-3 atom means every atom has degree 4, i.e. the molecule is full.
-/
theorem isFull_of_degreeThreeCount_eq_zero (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (hdeg : ∀ a : M.Atom, M.degreeIn Finset.univ a = 3 ∨
      M.degreeIn Finset.univ a = 4)
    (hzero : M.degreeThreeCount = 0) : M.IsFull := by
  classical
  refine (M.forall_degree_eq_four_iff_isFull hpath hacyclic htop hbottom).mp fun a => ?_
  rw [← M.degreeIn_univ_eq_degree hpath hacyclic]
  rcases hdeg a with h | h
  · exfalso
    unfold degreeThreeCount at hzero
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hzero
    exact hzero (Finset.mem_univ a) h
  · exact h

/-- A degree-3 atom means the molecule is not full. -/
theorem not_isFull_of_degreeThreeCount_pos (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (hpos : 0 < M.degreeThreeCount) : ¬ M.IsFull := by
  classical
  intro hfull
  unfold degreeThreeCount at hpos
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  have h3 := (Finset.mem_filter.mp ha).2
  have h4 := (M.forall_degree_eq_four_iff_isFull hpath hacyclic htop hbottom).mpr hfull a
  rw [← M.degreeIn_univ_eq_degree hpath hacyclic] at h4
  omega

/-- **Proposition 12.2(3), first sentence.**  On a connected molecule without
degree-2 atoms, if the molecule is cyclic (Definition 3.13) or has at least
two degree-3 atoms, then every complete execution of UP cuts a `{33}`
molecule, which by Proposition 12.2(1) is a `{33A}` molecule. -/
theorem prop122_three_thirtyThree (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hconn : M.IsOvConnected Finset.univ)
    (hne : (Finset.univ : Finset M.Atom).Nonempty) (hnoTop : M.NoCTopFixedEnd)
    (hno2 : ∀ a : M.Atom, M.degreeIn Finset.univ a ≠ 2)
    (hcase : M.IsRecollisional hpath.bondOrientation Finset.univ ∨
      2 ≤ M.degreeThreeCount)
    {fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun M.initialUpState steps fin) (hfin : fin.remaining = ∅) :
    1 ≤ M.toyUpCount M.PieceIsThirtyThree steps := by
  classical
  by_contra hlt
  have h33 : M.toyUpCount M.PieceIsThirtyThree steps = 0 := by omega
  have hdeg := M.degreeIn_univ_three_or_four hpath hacyclic hreg htop hbottom hnoTop hno2
  have hinv := M.toyUp_initial_invariant
  have hmono := M.monoProperty_initialUpState hnoTop
  have h2 := hrun.countTwo_eq_zero_of_countThirtyThree_eq_zero M hpath hacyclic hreg
    htop hbottom h104 hconn hinv hmono (fun a _ => hno2 a) h33
  have hid := M.toyUp_complete_equation_12_1 hpath hacyclic hreg htop hbottom h104 hnoTop
    hdeg hrun hfin
  rw [h2, h33] at hid
  have hbound := M.card_atoms_le_bondCount_add_one hpath hconn
  have hfourLe := M.upTrace_count_le_one hpath hacyclic hreg htop hbottom hconn
    hrun.upTrace hinv hmono
  rcases hcase with hcyc | htwo
  · have hcyc' := (M.isRecollisional_univ_iff hpath hconn hne).mp hcyc
    have hfourZero : M.toyUpCount M.PieceIsFour steps = 0 := by omega
    have hthreeZero : M.degreeThreeCount = 0 := by omega
    have hfull := M.isFull_of_degreeThreeCount_eq_zero hpath hacyclic htop hbottom hdeg
      hthreeZero
    have hone := M.upTrace_count_eq_one_of_isFull hpath hacyclic hreg htop hbottom hconn
      hfull hne hnoTop hrun.upTrace hfin
    omega
  · omega

/-- **Proposition 12.2(3), second sentence.**  On a connected molecule without
degree-2 atoms that is a tree with at most one degree-3 atom, every complete
execution of UP cuts no `{2}` and no `{33}` molecule and at most one `{4}`
molecule; hence, by Proposition 12.2(1), every other piece is a `{3}`
molecule. -/
theorem prop122_three_tree (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hconn : M.IsOvConnected Finset.univ)
    (hne : (Finset.univ : Finset M.Atom).Nonempty) (hnoTop : M.NoCTopFixedEnd)
    (hno2 : ∀ a : M.Atom, M.degreeIn Finset.univ a ≠ 2)
    (htree : ¬ M.IsRecollisional hpath.bondOrientation Finset.univ)
    (hthree : M.degreeThreeCount ≤ 1)
    {fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun M.initialUpState steps fin) (hfin : fin.remaining = ∅) :
    M.toyUpCount M.PieceIsTwo steps = 0 ∧
      M.toyUpCount M.PieceIsThirtyThree steps = 0 ∧
      M.toyUpCount M.PieceIsFour steps ≤ 1 := by
  classical
  have hdeg := M.degreeIn_univ_three_or_four hpath hacyclic hreg htop hbottom hnoTop hno2
  have hinv := M.toyUp_initial_invariant
  have hmono := M.monoProperty_initialUpState hnoTop
  have hid := M.toyUp_complete_equation_12_1 hpath hacyclic hreg htop hbottom h104 hnoTop
    hdeg hrun hfin
  have hbound := M.card_atoms_le_bondCount_add_one hpath hconn
  have hacyc : ¬ (Finset.univ : Finset M.Atom).card ≤ M.bondCount := by
    intro h
    exact htree ((M.isRecollisional_univ_iff hpath hconn hne).mpr h)
  have hfourLe := M.upTrace_count_le_one hpath hacyclic hreg htop hbottom hconn
    hrun.upTrace hinv hmono
  -- `|M3| + #{4} = 1` by Proposition 12.2(2)
  have hfour : M.toyUpCount M.PieceIsFour steps + M.degreeThreeCount = 1 := by
    by_cases hzero : M.degreeThreeCount = 0
    · have hfull := M.isFull_of_degreeThreeCount_eq_zero hpath hacyclic htop hbottom
        hdeg hzero
      have hone := M.upTrace_count_eq_one_of_isFull hpath hacyclic hreg htop hbottom
        hconn hfull hne hnoTop hrun.upTrace hfin
      omega
    · have hpos : 0 < M.degreeThreeCount := Nat.pos_of_ne_zero hzero
      have hnotFull := M.not_isFull_of_degreeThreeCount_pos hpath hacyclic htop hbottom
        hpos
      have hfourZero : M.toyUpCount M.PieceIsFour steps = 0 := by
        by_contra hnz
        exact hnotFull (hrun.isFull_of_countFour_pos M hpath hacyclic hreg htop hbottom
          hconn hinv hmono (Nat.pos_of_ne_zero hnz))
      omega
  refine ⟨?_, ?_, hfourLe⟩ <;> omega

end Boltzmann.Molecule.RawIncidence
