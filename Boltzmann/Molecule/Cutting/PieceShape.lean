module

public import Boltzmann.Molecule.Cutting.Mono

/-!
# The shape of a piece cut off as free

Definition 8.3(2a) never draws a fixed end on the free side, and it never
removes one either: a port of a cut atom keeps its fixed end when its maximal
ov-segment was already destroyed or lies entirely inside the cut set, and
otherwise becomes a bond or a free end.  Hence the degree of every atom of a
piece equals the degree it had in the state it was cut from, which is what
Definition 8.11 measures.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## A cut piece has the degrees of the state it came from -/

/-- The non-fixed ports of an atom are the same in a piece and in the state it
was cut from. -/
theorem nonFixedPiecePortsIn_eq (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hreg : M.IsRegular) {S A : Finset M.Atom} {n : M.Atom} (hn : n ∈ A) :
    M.nonFixedPiecePortsIn S A n = M.nonFixedPortsIn S n := by
  classical
  ext p
  rw [mem_nonFixedPiecePortsIn, mem_nonFixedPortsIn]
  refine and_congr_right fun hatom => ?_
  by_cases hS : M.SegmentIntact S (M.portEdge p)
  · by_cases hAseg : M.SegmentIntact A (M.portEdge p)
    · rw [M.piecePortForm_of_inside hS hAseg, M.portForm_of_intact hS]
    · constructor
      · intro _
        rw [M.portForm_of_intact hS]
        intro hfix
        obtain ⟨c, hc, hcn⟩ := M.exists_removed_atom_of_not_segmentIntact hAseg
        refine M.edgeForm_ne_fixed_of_two_atoms hpath hreg
          (a := M.portAtom p) (b := c) (M.portAtom_mem_segmentAtoms p) hc ?_
          (M.sameMaximalOvSegment_refl _) hfix
        intro hEq
        exact hcn (by rw [← hEq, hatom]; exact hn)
      · intro _
        exact M.piecePortForm_ne_fixed_of_affected hS hAseg
  · rw [M.piecePortForm_of_broken hS]

/-- **Definition 8.11 reads the degrees of the state.**  Cutting a set as free
preserves the degree of every atom it contains. -/
theorem pieceDegree_eq_degreeIn (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hreg : M.IsRegular) {S A : Finset M.Atom} {n : M.Atom} (hn : n ∈ A) :
    M.pieceDegree S A n = M.degreeIn S n := by
  unfold pieceDegree degreeIn
  rw [M.nonFixedPiecePortsIn_eq hpath hreg hn]

/-- The fixed ends of an atom are the same in a piece and in the state it was
cut from. -/
theorem fixedPiecePortsAt_eq (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hreg : M.IsRegular) {S A : Finset M.Atom} {n : M.Atom} (hn : n ∈ A) :
    M.fixedPiecePortsAt S A n = M.fixedPortsIn S n := by
  classical
  ext p
  rw [mem_fixedPiecePortsAt, mem_fixedPortsIn]
  refine and_congr_right fun hatom => ?_
  have h1 : p ∈ M.nonFixedPiecePortsIn S A n ↔ p ∈ M.nonFixedPortsIn S n := by
    rw [M.nonFixedPiecePortsIn_eq hpath hreg hn]
  rw [mem_nonFixedPiecePortsIn, mem_nonFixedPortsIn] at h1
  have key : (M.piecePortForm S A p ≠ .nonemptyEnd .fixed) ↔
      (M.portForm S p ≠ .nonemptyEnd .fixed) := by
    constructor
    · intro h
      exact (h1.mp ⟨hatom, h⟩).2
    · intro h
      exact (h1.mpr ⟨hatom, h⟩).2
  exact not_iff_not.mp key


/-! ## Definition 8.3(2a) draws a bond towards the next cut atom -/

/-- An edge that lets a port see another atom has ports on both sides, so it is
a bond. -/
theorem edgeForm_eq_bond_of_seesAtom (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {p : M.Port} {b : M.Atom}
    (h : M.SeesAtom p b) : M.edgeForm (M.portEdge p) = .bond := by
  rcases h with ⟨hside, low, hlow, hchain⟩ | ⟨hside, high, hhigh, hchain⟩
  · have hbot : M.EdgeAtAtomOnSide (M.portAtom p) .bottom (M.portEdge p) :=
      (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, hside, rfl⟩
    rcases Relation.ReflTransGen.cases_tail hchain with hEq | ⟨x, _, hstep⟩
    · rw [← hEq] at hlow
      exact (M.parentVia_of_edgeAtAtomOnSide hpath hbot hlow).1
    · obtain ⟨o, _, hs⟩ := hstep
      exact (M.parentVia_of_edgeAtAtomOnSide hpath hbot hs.2.1).1
  · have htop : M.EdgeAtAtomOnSide (M.portAtom p) .top (M.portEdge p) :=
      (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, hside, rfl⟩
    rcases Relation.ReflTransGen.cases_head hchain with hEq | ⟨y, hstep, _⟩
    · rw [← hEq] at hhigh
      exact (M.parentVia_of_edgeAtAtomOnSide hpath hhigh htop).1
    · obtain ⟨o, _, hs⟩ := hstep
      exact (M.parentVia_of_edgeAtAtomOnSide hpath hs.1 htop).1

/-- **Definition 8.3(2a).**  A port of a cut atom that sees another cut atom
along its maximal ov-segment carries a bond in the piece. -/
theorem piecePortForm_eq_bond_of_seesAtom (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {S A : Finset M.Atom} {p : M.Port}
    (hS : M.SegmentIntact S (M.portEdge p)) {b : M.Atom} (hb : b ∈ A)
    (hbne : b ≠ M.portAtom p) (hsees : M.SeesAtom p b) :
    M.piecePortForm S A p = .bond := by
  classical
  by_cases hA : M.SegmentIntact A (M.portEdge p)
  · rw [M.piecePortForm_of_inside hS hA]
    exact M.edgeForm_eq_bond_of_seesAtom hpath hsees
  · exact M.piecePortForm_eq_bond hS hA ⟨b, hb, hbne, hsees⟩

/-! ## Definition 8.11(1) from a degree-2 atom -/

/-- A degree-2 atom whose fixed ends sit on one side at a C-atom is a `{2}`
molecule; at an O-atom regularity already forbids two serial fixed ends. -/
theorem pieceIsTwoAt_of_degreeIn_two (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) {T : Finset M.Atom} {k : M.Atom} (hk : k ∈ T)
    (hdeg : M.degreeIn T k = 2)
    (hsides : M.atomKind k = .C → ∃ s : Side, ∀ p : M.Port, M.portAtom p = k →
      M.portForm T p = .nonemptyEnd .fixed → M.portSide p = s) :
    M.PieceIsTwoAt T {k} k := by
  classical
  have hmem : k ∈ ({k} : Finset M.Atom) := Finset.mem_singleton_self k
  refine ⟨?_, ?_, ?_⟩
  · rw [M.pieceDegree_eq_degreeIn hpath hreg hmem]
    exact hdeg
  · intro hC
    obtain ⟨s, hs⟩ := hsides hC
    cases s with
    | top =>
        left
        intro p hp
        rw [M.fixedPiecePortsAt_eq hpath hreg hmem, mem_fixedPortsIn] at hp
        exact hs p hp.1 hp.2
    | bottom =>
        right
        intro p hp
        rw [M.fixedPiecePortsAt_eq hpath hreg hmem, mem_fixedPortsIn] at hp
        exact hs p hp.1 hp.2
  · intro hO p hp q hq hne hserial
    rw [M.fixedPiecePortsAt_eq hpath hreg hmem, mem_fixedPortsIn] at hp hq
    obtain ⟨q', hq'serial, hq'free⟩ :=
      M.isRegularIn hpath hreg T p (hp.1 ▸ hk) (hp.1 ▸ hO) hp.2
    have hEq : q' = q :=
      M.serialPartner_unique hpath hacyclic hq'serial hserial
    rw [hEq, hq.2] at hq'free
    exact EndStatus.noConfusion (EdgeForm.nonemptyEnd.inj hq'free)

/-! ## Proposition 12.2(1): the shape of a single-atom cut -/

/-- **Proposition 12.2(1).**  Under (MONO) a single-atom cut is a `{2}`, `{3}`
or `{4}` molecule. -/
theorem pieceShape_singleton (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {st : UpState M} (hmono : M.MonoProperty st) {n : M.Atom}
    (hn : n ∈ st.remaining) :
    M.PieceIsTwo st.remaining {n} ∨ M.PieceIsThree st.remaining {n} ∨
      M.PieceIsFour st.remaining {n} := by
  classical
  have hlow := M.two_le_degreeIn_of_monoProperty hpath hacyclic hreg htop
    hbottom hmono hn
  have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom st.remaining n
  rcases Nat.lt_or_ge (M.degreeIn st.remaining n) 3 with h3 | h3
  · have hdeg : M.degreeIn st.remaining n = 2 := by omega
    left
    refine ⟨n, rfl, M.pieceIsTwoAt_of_degreeIn_two hpath hacyclic hreg hn hdeg
      ?_⟩
    intro hC
    by_cases hD : n ∈ st.focus \ st.anchor
    · refine ⟨.top, fun p hp hfix => ?_⟩
      cases hs : M.portSide p with
      | top => rfl
      | bottom =>
          exact absurd hfix (hmono.1 p (hp ▸ hD) (hp ▸ hC) hs)
    · refine ⟨.bottom, fun p hp hfix => ?_⟩
      cases hs : M.portSide p with
      | bottom => rfl
      | top =>
          exact absurd hfix
            (hmono.2 p (hp ▸ Finset.mem_sdiff.mpr ⟨hn, hD⟩) (hp ▸ hC) hs)
  · rcases Nat.lt_or_ge (M.degreeIn st.remaining n) 4 with h4 | h4
    · have hdeg : M.degreeIn st.remaining n = 3 := by omega
      exact Or.inr (Or.inl (M.pieceIsThree_of_degreeIn_eq_three hpath hreg hdeg))
    · have hdeg : M.degreeIn st.remaining n = 4 := by omega
      exact Or.inr (Or.inr (M.pieceIsFour_of_degreeIn_eq_four hpath hreg hdeg))



/-! ## A cut along a live segment creates a fixed end -/

/-- Cutting away an atom of an intact maximal ov-segment creates a new fixed end
at every other atom of that segment; at a C-atom it lands on the very port that
faces the cut atom. -/
theorem exists_mem_newlyFixedPortsAt_of_live (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular) {S T : Finset M.Atom}
    {k : M.Atom} {r : M.Port} (hratom : M.portAtom r = k)
    (hintact : M.SegmentIntact S (M.portEdge r)) {b : M.Atom}
    (hb : b ∈ M.segmentAtoms (M.portEdge r)) (hbk : b ≠ k) (hbT : b ∉ T) :
    ∃ r' : M.Port, M.portAtom r' = k ∧ r' ∈ M.newlyFixedPortsAt S T k ∧
      M.SameMaximalOvSegment (M.portEdge r) (M.portEdge r') ∧
      (M.atomKind k = .C → r' = r) := by
  classical
  have hbroken : ¬ M.SegmentIntact T (M.portEdge r) := fun hint => hbT (hint hb)
  have hrlive : M.portForm S r ≠ .nonemptyEnd .fixed :=
    M.portForm_ne_fixed_on_segment hpath hreg hintact
      (M.portAtom_mem_segmentAtoms r) hb (by rw [hratom]; exact Ne.symm hbk)
      (M.sameMaximalOvSegment_refl _)
  cases hkind : M.atomKind k with
  | C =>
      refine ⟨r, hratom, ?_, M.sameMaximalOvSegment_refl _, fun _ => rfl⟩
      exact (M.mem_newlyFixedPortsAt S T k r).mpr ⟨hratom, hrlive,
        M.portForm_of_broken_cAtom hbroken (hratom ▸ hkind)⟩
  | O =>
      cases hside : M.portSide r with
      | bottom =>
          refine ⟨r, hratom, ?_, M.sameMaximalOvSegment_refl _,
            fun hC => AtomKind.noConfusion hC⟩
          exact (M.mem_newlyFixedPortsAt S T k r).mpr ⟨hratom, hrlive,
            M.portForm_of_broken_oAtom_bottom hbroken (hratom ▸ hkind) hside⟩
      | top =>
          set w := M.serialPartner hpath r with hw
          have hwserial : M.SerialPortsAt r w :=
            M.serialPortsAt_serialPartner hpath r
          have hwatom : M.portAtom w = k := hwserial.1.symm.trans hratom
          have hwside : M.portSide w = .bottom :=
            Side.eq_of_ne_of_ne hwserial.2.1 (by
              rw [hside]; exact fun h => Side.noConfusion h)
          have hwsame : M.SameMaximalOvSegment (M.portEdge r) (M.portEdge w) :=
            M.sameMaximalOvSegment_of_serialPortsAt (hratom ▸ hkind) hwserial
          have hwbroken : ¬ M.SegmentIntact T (M.portEdge w) := fun hint =>
            hbroken ((M.segmentIntact_congr T hwsame).mpr hint)
          have hwlive : M.portForm S w ≠ .nonemptyEnd .fixed :=
            M.portForm_ne_fixed_on_segment hpath hreg hintact
              (M.portAtom_mem_segmentAtoms r) hb
              (by rw [hratom]; exact Ne.symm hbk) hwsame
          refine ⟨w, hwatom, ?_, hwsame, fun hC => AtomKind.noConfusion hC⟩
          exact (M.mem_newlyFixedPortsAt S T k w).mpr ⟨hwatom, hwlive,
            M.portForm_of_broken_oAtom_bottom hwbroken (hwatom ▸ hkind) hwside⟩

/-! ## Proposition 12.2(1): the shape of a pair cut -/

/-- **Proposition 12.2(1).**  Every pair cut of Definition 12.1(3) produces a
`{33A}` molecule: both atoms have degree 3 and are joined by a bond, and cutting
the highest of the two as free turns the other into a `{2}` molecule, because
(MONO) puts its fixed end on the side that faces the atom just cut. -/
theorem pieceShape_pair (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (h104 : M.NoTwoOvSegments) {st : UpState M} (hinv : M.UpInvariant st)
    (hmono : M.MonoProperty st) {m k : M.Atom}
    (hhigh : M.IsHighestIn st.focus m) (hdegm : M.degreeIn st.remaining m = 3)
    (hk : k ∈ st.remaining) (hkm : k ≠ m)
    (hdegk : M.degreeIn st.remaining k = 3)
    (hov : M.OvParentIn st.remaining k m ∨ M.OvParentIn st.remaining m k) :
    M.PieceIsThirtyThreeA st.remaining {m, k} := by
  classical
  obtain ⟨n, hanchor, hfocusEq⟩ : ∃ n : M.Atom, st.anchor = {n} ∧
      st.focus = M.descendantsIn st.remaining n := by
    rcases hinv.anchor_spec with ⟨_, hfocus⟩ | h
    · exact absurd (hfocus ▸ hhigh.1) (Finset.notMem_empty m)
    · exact h
  have hmrem : m ∈ st.remaining := hinv.focus_subset hhigh.1
  have hmdesc : m ∈ M.descendantsIn st.remaining n := by
    rw [← hfocusEq]; exact hhigh.1
  have hmmem : m ∈ ({m, k} : Finset M.Atom) := by simp
  have hkmem : k ∈ ({m, k} : Finset M.Atom) := by simp
  -- the port of `k` that faces `m`, and the port of `m` that faces `k`
  obtain ⟨q, hqatom, hqside, hqintact, hqne, hqsees, p, hpatom, hpside,
      hpsame, hpsees, hkside⟩ :
      ∃ q : M.Port, M.portAtom q = k ∧
        (M.portSide q = .bottom ∨ M.portSide q = .top) ∧
        M.SegmentIntact st.remaining (M.portEdge q) ∧ m ≠ k ∧
        M.SeesAtom q m ∧
        ∃ p : M.Port, M.portAtom p = m ∧
          (M.portSide p = .bottom ∨ M.portSide p = .top) ∧
          M.SameMaximalOvSegment (M.portEdge q) (M.portEdge p) ∧
          M.SeesAtom p k ∧
          (M.atomKind k = .C →
            ∀ z : M.Port, M.portAtom z = k →
              M.portForm st.remaining z = .nonemptyEnd .fixed →
                M.portSide z = M.portSide q) := by
    rcases hov with hkm' | hmk'
    · have hkmcopy := hkm'
      obtain ⟨q, hqatom, hqside, hqintact, hqne, hqsees⟩ := hkm'
      obtain ⟨p, hpatom, hpside, hpsame, hpsees⟩ :=
        M.exists_top_port_of_seesAtom_bottom hqside hqsees
      refine ⟨q, hqatom, Or.inl hqside, hqintact, hqne, hqsees, p, hpatom,
        Or.inr hpside, hpsame, by rw [← hqatom]; exact hpsees, ?_⟩
      intro hC z hzatom hzfix
      have hknotfocus : k ∉ st.focus := fun hkfocus =>
        hhigh.2 k hkfocus (M.precedes_of_ovParent hpath
          (M.ovParent_of_ovParentIn hkmcopy))
      have hkU : k ∈ st.remaining \ (st.focus \ st.anchor) :=
        Finset.mem_sdiff.mpr ⟨hk, fun hmem =>
          hknotfocus (Finset.mem_sdiff.mp hmem).1⟩
      rw [hqside]
      cases hs : M.portSide z with
      | bottom => rfl
      | top => exact absurd hzfix (hmono.2 z (hzatom ▸ hkU) (hzatom ▸ hC) hs)
    · have hmkcopy := hmk'
      obtain ⟨p, hpatom, hpside, hpintact, hpne, hpsees⟩ := hmk'
      obtain ⟨q, hqatom, hqside, hqsame, hqsees⟩ :=
        M.exists_top_port_of_seesAtom_bottom hpside hpsees
      have hkD : k ∈ st.focus \ st.anchor := by
        obtain ⟨hdesc, hneN⟩ := M.mem_descendantsIn_of_ovParent hpath hacyclic
          hmdesc (M.ovParent_of_ovParentIn hmkcopy) hk
        exact Finset.mem_sdiff.mpr ⟨by rw [hfocusEq]; exact hdesc,
          by rw [hanchor, Finset.mem_singleton]; exact hneN⟩
      refine ⟨q, hqatom, Or.inr hqside,
        (M.segmentIntact_congr st.remaining hqsame).mp hpintact,
        Ne.symm hpne, by rw [← hpatom]; exact hqsees, p, hpatom,
        Or.inl hpside, M.sameMaximalOvSegment_symm hqsame, hpsees, ?_⟩
      intro hC z hzatom hzfix
      rw [hqside]
      cases hs : M.portSide z with
      | top => rfl
      | bottom => exact absurd hzfix (hmono.1 z (hzatom ▸ hkD) (hzatom ▸ hC) hs)
  -- the two atoms of the piece are joined by a bond
  have hpintact : M.SegmentIntact st.remaining (M.portEdge p) :=
    (M.segmentIntact_congr st.remaining hpsame).mp hqintact
  have hbond : M.PieceBondBetween st.remaining {m, k} m k := by
    refine ⟨p, q, hpatom, hqatom, ?_, ?_, ?_, ?_⟩
    · exact M.piecePortForm_eq_bond_of_seesAtom hpath hpintact hkmem
        (by rw [hpatom]; exact Ne.symm hqne) hpsees
    · exact M.piecePortForm_eq_bond_of_seesAtom hpath hqintact hmmem
        (by rw [hqatom]; exact hqne) hqsees
    · exact hpsees
    · exact hqsees
  have hthirty : M.PieceIsThirtyThree st.remaining {m, k} := by
    refine ⟨m, k, Ne.symm hkm, rfl, hbond, ?_, ?_⟩
    · rw [M.pieceDegree_eq_degreeIn hpath hreg hmmem]; exact hdegm
    · rw [M.pieceDegree_eq_degreeIn hpath hreg hkmem]; exact hdegk
  -- cutting `m` as free leaves a `{2}` molecule at the other atom
  refine ⟨hthirty, m, k, Ne.symm hkm, rfl, ?_⟩
  have hkerase : k ∈ st.remaining.erase m := Finset.mem_erase.mpr ⟨hkm, hk⟩
  obtain ⟨r, hratom, hrmem, _, hrC⟩ :=
    M.exists_mem_newlyFixedPortsAt_of_live hpath hreg (T := st.remaining.erase m)
      hqatom hqintact (M.mem_segmentAtoms_of_seesAtom hqsees)
      (by exact hqne) (by simp)
  have hcard : (M.newlyFixedPortsAt st.remaining (st.remaining.erase m) k).card
      ≤ 1 := M.card_newlyFixedPortsAt_erase_le_one hpath hacyclic h104 hkm
  have hlaw := M.degreeIn_add_card_newlyFixedPortsAt hpath hreg
    (Finset.erase_subset m st.remaining) hkerase
  have hpos : 1 ≤ (M.newlyFixedPortsAt st.remaining
      (st.remaining.erase m) k).card := Finset.card_pos.mpr ⟨r, hrmem⟩
  have hdeg2 : M.degreeIn (st.remaining.erase m) k = 2 := by omega
  refine M.pieceIsTwoAt_of_degreeIn_two hpath hacyclic hreg hkerase hdeg2 ?_
  intro hC
  refine ⟨M.portSide q, fun z hzatom hzfix => ?_⟩
  by_cases hold : M.portForm st.remaining z = .nonemptyEnd .fixed
  · exact hkside hC z hzatom hold
  · have hzmem : z ∈ M.newlyFixedPortsAt st.remaining
        (st.remaining.erase m) k :=
      (M.mem_newlyFixedPortsAt _ _ _ _).mpr ⟨hzatom, hold, hzfix⟩
    have hzr : z = r := Finset.card_le_one.mp hcard z hzmem r hrmem
    rw [hzr, hrC hC]


/-! ## The partner of a pair cut loses exactly one degree -/

/-- Two atoms that are ov-adjacent in a state face each other across one intact
maximal ov-segment. -/
theorem exists_port_facing_of_ovAdjacentIn (M : RawIncidence)
    {S : Finset M.Atom} {m k : M.Atom}
    (hov : M.OvParentIn S k m ∨ M.OvParentIn S m k) :
    ∃ r : M.Port, M.portAtom r = k ∧ M.SegmentIntact S (M.portEdge r) ∧
      m ∈ M.segmentAtoms (M.portEdge r) := by
  rcases hov with hkm | hmk
  · obtain ⟨r, hratom, _, hrintact, _, hrsees⟩ := hkm
    exact ⟨r, hratom, hrintact, M.mem_segmentAtoms_of_seesAtom hrsees⟩
  · obtain ⟨r, hratom, _, hrintact, hrmem, _⟩ :=
      M.exists_top_port_of_ovParentIn hmk
    exact ⟨r, hratom, hrintact, hrmem⟩

/-- **The degree drop of a pair cut.**  Cutting one atom of an ov-adjacent pair
as free lowers the other one's degree by exactly one. -/
theorem degreeIn_erase_of_ovAdjacentIn (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (h104 : M.NoTwoOvSegments) {S : Finset M.Atom}
    {m k : M.Atom} (hk : k ∈ S) (hkm : k ≠ m)
    (hov : M.OvParentIn S k m ∨ M.OvParentIn S m k) :
    M.degreeIn (S.erase m) k + 1 = M.degreeIn S k := by
  classical
  obtain ⟨r, hratom, hrintact, hrmem⟩ := M.exists_port_facing_of_ovAdjacentIn hov
  obtain ⟨r', _, hr'mem, _, _⟩ :=
    M.exists_mem_newlyFixedPortsAt_of_live hpath hreg (T := S.erase m) hratom
      hrintact hrmem (Ne.symm hkm) (by simp)
  have hlaw := M.degreeIn_add_card_newlyFixedPortsAt hpath hreg
    (Finset.erase_subset m S) (Finset.mem_erase.mpr ⟨hkm, hk⟩)
  have hle := M.card_newlyFixedPortsAt_erase_le_one hpath hacyclic h104
    (S := S) (b := m) hkm
  have hpos : 1 ≤ (M.newlyFixedPortsAt S (S.erase m) k).card :=
    Finset.card_pos.mpr ⟨r', hr'mem⟩
  omega


end RawIncidence

end Boltzmann.Molecule
