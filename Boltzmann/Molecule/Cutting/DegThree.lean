module

public import Boltzmann.Molecule.Cutting.OvOrder

/-!
# Remark 8.7(ii): a degree-3 atom has one live direction

Locked source: arXiv:2408.07818v3, Remark 8.7, printed page 70:

> "(ii) for any O-atom `n` of deg 3, it can be connected to other atoms along
> one ov-segment.  All ov-parents and ov-children of `n` (if any) must belong to
> the same (maximal) ov-segment and are ov-adjacent to each other."

The proof of Proposition 12.2(1) uses the same statement one side at a time, and
also for C-atoms, where the hypothesis that supplies it is the absence of a
C-fixed end on the opposite side.  Both are proved here: a degree-3 atom has at
most one bottom port and at most one top port whose maximal ov-segment is intact
and carries another atom.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-- The two local sides are distinguished by inequality. -/
theorem Side.eq_of_ne_of_ne {a b c : Side} (hab : a ≠ b) (hac : a ≠ c) :
    b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- Two members of a two-element port set that both differ from a third member
of it are equal. -/
theorem eq_of_mem_card_two {s : Finset M.Port} (hcard : s.card = 2)
    {q q' z : M.Port} (hq : q ∈ s) (hq' : q' ∈ s) (hz : z ∈ s)
    (h1 : q ≠ z) (h2 : q' ≠ z) : q = q' := by
  classical
  have hcard' : (s.erase z).card = 1 := by
    rw [Finset.card_erase_of_mem hz, hcard]
  have hq1 : q ∈ s.erase z := Finset.mem_erase.mpr ⟨h1, hq⟩
  have hq2 : q' ∈ s.erase z := Finset.mem_erase.mpr ⟨h2, hq'⟩
  exact Finset.card_le_one.mp (le_of_eq hcard') q hq1 q' hq2

/-- A live port: its maximal ov-segment is intact and carries another atom. -/
def LivePortIn (M : RawIncidence) (S : Finset M.Atom) (p : M.Port) : Prop :=
  M.SegmentIntact S (M.portEdge p) ∧
    ∃ x ∈ M.segmentAtoms (M.portEdge p), x ≠ M.portAtom p

theorem portForm_ne_fixed_of_livePortIn (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular) {S : Finset M.Atom}
    {p : M.Port} (h : M.LivePortIn S p) :
    M.portForm S p ≠ .nonemptyEnd .fixed := by
  obtain ⟨hintact, x, hx, hxne⟩ := h
  exact M.portForm_ne_fixed_on_segment hpath hreg hintact
    (M.portAtom_mem_segmentAtoms p) hx (Ne.symm hxne)
    (M.sameMaximalOvSegment_refl _)

/-- The serial partner of a live port at an O-atom is live as well, hence not
fixed. -/
theorem portForm_ne_fixed_of_serialPartner_of_livePortIn (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular) {S : Finset M.Atom}
    {p q : M.Port} (hO : M.atomKind (M.portAtom p) = .O)
    (hserial : M.SerialPortsAt p q) (h : M.LivePortIn S p) :
    M.portForm S q ≠ .nonemptyEnd .fixed := by
  obtain ⟨hintact, x, hx, hxne⟩ := h
  exact M.portForm_ne_fixed_on_segment hpath hreg hintact
    (M.portAtom_mem_segmentAtoms p) hx (Ne.symm hxne)
    (M.sameMaximalOvSegment_of_serialPortsAt hO hserial)

/-- A degree-3 atom carries a port on each side that is not live: the fixed end
it has, or the free half of the inert simple pair at an O-atom. -/
theorem exists_not_livePortIn_on_side (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {S : Finset M.Atom} {k : M.Atom}
    (hk : k ∈ S) (hdeg : M.degreeIn S k = 3) (side : Side)
    (hC : M.atomKind k = .C → ∀ p : M.Port, M.portAtom p = k →
      M.portSide p ≠ side → M.portForm S p ≠ .nonemptyEnd .fixed) :
    ∃ z : M.Port, M.portAtom z = k ∧ M.portSide z = side ∧
      ¬ M.LivePortIn S z := by
  classical
  have hcard : (M.fixedPortsIn S k).card = 1 := by
    have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom S k
    omega
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
  have hzmem : z ∈ M.fixedPortsIn S k := by rw [hz]; simp
  rw [mem_fixedPortsIn] at hzmem
  cases hkind : M.atomKind k with
  | C =>
      -- the only fixed port must be on the given side
      have hzside : M.portSide z = side := by
        by_contra hne
        exact hC hkind z hzmem.1 hne hzmem.2
      refine ⟨z, hzmem.1, hzside, ?_⟩
      intro hlive
      exact M.portForm_ne_fixed_of_livePortIn hpath hreg hlive hzmem.2
  | O =>
      obtain ⟨w, hwserial, _⟩ :=
        M.isRegularIn hpath hreg S z (hzmem.1 ▸ hk) (hzmem.1 ▸ hkind) hzmem.2
      by_cases hzside : M.portSide z = side
      · refine ⟨z, hzmem.1, hzside, ?_⟩
        intro hlive
        exact M.portForm_ne_fixed_of_livePortIn hpath hreg hlive hzmem.2
      · refine ⟨w, hwserial.1.symm.trans hzmem.1,
          Side.eq_of_ne_of_ne hwserial.2.1 hzside, ?_⟩
        intro hlive
        refine M.portForm_ne_fixed_of_serialPartner_of_livePortIn hpath hreg
          (p := w) (q := z) ?_ (M.serialPortsAt_symm hwserial) hlive hzmem.2
        rw [hwserial.1.symm.trans hzmem.1]
        exact hkind

/-- **Remark 8.7(ii), one side at a time.**  A degree-3 atom has at most one
live port on each side: all its ov-parents lie on one maximal ov-segment, and so
do all its ov-children. -/
theorem livePortIn_unique_on_side (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {S : Finset M.Atom} {k : M.Atom}
    (hk : k ∈ S) (hdeg : M.degreeIn S k = 3) {side : Side}
    (hC : M.atomKind k = .C → ∀ p : M.Port, M.portAtom p = k →
      M.portSide p ≠ side → M.portForm S p ≠ .nonemptyEnd .fixed)
    {q q' : M.Port} (hq : M.portAtom q = k) (hqs : M.portSide q = side)
    (hqlive : M.LivePortIn S q) (hq' : M.portAtom q' = k)
    (hq's : M.portSide q' = side) (hq'live : M.LivePortIn S q') : q = q' := by
  classical
  obtain ⟨z, hzatom, hzside, hznotlive⟩ :=
    M.exists_not_livePortIn_on_side hpath hreg htop hbottom hk hdeg side hC
  have hset : (M.portsAtAtomOnSide k side).card = 2 := by
    cases side with
    | bottom => exact M.card_bottomPortsAt hbottom k
    | top => exact M.card_topPortsAt htop k
  refine M.eq_of_mem_card_two hset (z := z)
    ((M.mem_portsAtAtomOnSide k side q).mpr ⟨hq, hqs⟩)
    ((M.mem_portsAtAtomOnSide k side q').mpr ⟨hq', hq's⟩)
    ((M.mem_portsAtAtomOnSide k side z).mpr ⟨hzatom, hzside⟩)
    (fun hEq => hznotlive (hEq ▸ hqlive))
    (fun hEq => hznotlive (hEq ▸ hq'live))


/-! ## All ov-parents, and all ov-children, of a degree-3 atom share a segment -/

/-- A port whose maximal ov-segment is intact and carries a further atom is
live. -/
theorem livePortIn_of_mem_segmentAtoms (M : RawIncidence) {S : Finset M.Atom}
    {q : M.Port} (hintact : M.SegmentIntact S (M.portEdge q)) {x : M.Atom}
    (hx : x ∈ M.segmentAtoms (M.portEdge q)) (hne : x ≠ M.portAtom q) :
    M.LivePortIn S q :=
  ⟨hintact, x, hx, hne⟩

/-- **Remark 8.7(ii), upward.**  Every ov-parent of a degree-3 atom lies on the
maximal ov-segment of any bottom port that already sees it. -/
theorem mem_segmentAtoms_of_two_ovParentIn (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S : Finset M.Atom} {k x y : M.Atom} (hk : k ∈ S)
    (hdeg : M.degreeIn S k = 3)
    (hC : M.atomKind k = .C → ∀ q : M.Port, M.portAtom q = k →
      M.portSide q = .bottom → M.portForm S q ≠ .nonemptyEnd .fixed)
    {p : M.Port} (hpatom : M.portAtom p = x) (hpside : M.portSide p = .bottom)
    (hpintact : M.SegmentIntact S (M.portEdge p)) (hpsees : M.SeesAtom p k)
    (hkx : k ≠ x) (hy : M.OvParentIn S y k) :
    y ∈ M.segmentAtoms (M.portEdge p) := by
  classical
  obtain ⟨qx, hqxatom, hqxside, hqxsame, hqxsees⟩ :=
    M.exists_top_port_of_seesAtom_bottom hpside hpsees
  obtain ⟨qy, hqyatom, hqyside, hqyintact, hqymem, hqyne⟩ :=
    M.exists_top_port_of_ovParentIn hy
  have hqxintact : M.SegmentIntact S (M.portEdge qx) :=
    (M.segmentIntact_congr S hqxsame).mp hpintact
  have hxmem : x ∈ M.segmentAtoms (M.portEdge qx) := by
    rw [← hpatom]
    exact M.mem_segmentAtoms_of_seesAtom hqxsees
  have hC' : M.atomKind k = .C → ∀ q : M.Port, M.portAtom q = k →
      M.portSide q ≠ .top → M.portForm S q ≠ .nonemptyEnd .fixed := by
    intro hkind q hqatom hqside
    refine hC hkind q hqatom ?_
    cases hs : M.portSide q with
    | bottom => rfl
    | top => exact absurd hs hqside
  have hEq : qx = qy :=
    M.livePortIn_unique_on_side hpath hreg htop hbottom hk hdeg hC'
      hqxatom hqxside
      (M.livePortIn_of_mem_segmentAtoms hqxintact hxmem
        (by rw [hqxatom]; exact fun hEq => hkx hEq.symm))
      hqyatom hqyside
      (M.livePortIn_of_mem_segmentAtoms hqyintact hqymem (hqyatom ▸ hqyne))
  rw [M.segmentAtoms_congr hqxsame, hEq]
  exact hqymem

/-- **Remark 8.7(ii), downward.**  Every ov-child of a degree-3 atom lies on the
maximal ov-segment of any top port that already sees it. -/
theorem mem_segmentAtoms_of_two_ovChildIn (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S : Finset M.Atom} {k x y : M.Atom} (hk : k ∈ S)
    (hdeg : M.degreeIn S k = 3)
    (hC : M.atomKind k = .C → ∀ q : M.Port, M.portAtom q = k →
      M.portSide q = .top → M.portForm S q ≠ .nonemptyEnd .fixed)
    {p : M.Port} (hpatom : M.portAtom p = x) (hpside : M.portSide p = .top)
    (hpintact : M.SegmentIntact S (M.portEdge p)) (hpsees : M.SeesAtom p k)
    (hkx : k ≠ x) (hy : M.OvParentIn S k y) :
    y ∈ M.segmentAtoms (M.portEdge p) := by
  classical
  obtain ⟨qx, hqxatom, hqxside, hqxsame, hqxsees⟩ :=
    M.exists_bottom_port_of_seesAtom_top hpside hpsees
  obtain ⟨qy, hqyatom, hqyside, hqyintact, hqymem, hqyne⟩ :=
    M.exists_bottom_port_of_ovParentIn hy
  have hqxintact : M.SegmentIntact S (M.portEdge qx) :=
    (M.segmentIntact_congr S hqxsame).mp hpintact
  have hxmem : x ∈ M.segmentAtoms (M.portEdge qx) := by
    rw [← hpatom]
    exact M.mem_segmentAtoms_of_seesAtom hqxsees
  have hC' : M.atomKind k = .C → ∀ q : M.Port, M.portAtom q = k →
      M.portSide q ≠ .bottom → M.portForm S q ≠ .nonemptyEnd .fixed := by
    intro hkind q hqatom hqside
    refine hC hkind q hqatom ?_
    cases hs : M.portSide q with
    | bottom => exact absurd hs hqside
    | top => rfl
  have hEq : qx = qy :=
    M.livePortIn_unique_on_side hpath hreg htop hbottom hk hdeg hC'
      hqxatom hqxside
      (M.livePortIn_of_mem_segmentAtoms hqxintact hxmem
        (by rw [hqxatom]; exact fun hEq => hkx hEq.symm))
      hqyatom hqyside
      (M.livePortIn_of_mem_segmentAtoms hqyintact hqymem (hqyatom ▸ hqyne))
  rw [M.segmentAtoms_congr hqxsame, hEq]
  exact hqymem

end RawIncidence

end Boltzmann.Molecule
