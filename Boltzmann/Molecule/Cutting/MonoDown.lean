module

public import Boltzmann.Molecule.Cutting.Mono
public import Boltzmann.Molecule.Cutting.Down

/-!
# Proposition 12.2(1) for the dual algorithm DOWN

Locked source: arXiv:2408.07818v3, Definition 12.1, printed page 127:

> "We also define the dual algorithm DOWN, by reversing the notions of
> parent/child, lowest/highest, top/bottom etc. It applies to any molecule
> that has no C-bottom fixed end."

Locked source: arXiv:2408.07818v3, Proposition 12.2, printed page 127:

> "Proposition 12.2. Let M be any molecule as in Definition 12.1. We may
> assume M is connected (otherwise consider each component of M). Then after
> applying algorithm UP to M (and same for DOWN):
>     (1) We have the following monotonicity property (MONO): throughout the
>         process of UP, the set `Sn\{n}` will not have any C-bottom fixed
>         end, and `(M\Sn) ∪ {n}` will not have any C-top fixed end (in
>         particular, when all atoms in `Sn` have been cut and before the next
>         `n` is chosen in Definition 12.1 (2), there is no C-top fixed end in
>         whole `M`)."

Locked source: arXiv:2408.07818v3, proof of Proposition 12.2(1), printed
pages 127-128:

> "Proof of (1). We first prove (MONO). Note that this statement is true
> initially, as M has no C-top fixed end. Moreover at each time of choosing n
> in Definition 12.1 (2), there is also no C-bottom fixed end in `Sn\{n}`,
> because all atoms in `Sn\{n}` must have deg 4 (since n is the lowest deg 3
> atom). Therefore, it suffices to show that (MONO) is preserved. For this,
> first note that if n has deg 2 as in Definition 12.1 (1), and has no C-top
> fixed end, then cutting n as free will only generate bottom fixed ends at
> its ov-parents (cf. Remark 8.7), so the absence of C-top fixed end in the
> whole molecule is preserved.
>    Next, suppose n is chosen as in Definition 12.1 (2), and m is a highest
> remaining atom in `Sn` as in Definition 12.1 (3). If we cut m as free, this
> does not create any C-bottom fixed end in `Sn\{n}` (because m is a highest
> remaining atom, so any ov-parent of m in `Sn\{n}` has already been cut), and
> does not create any C-top fixed end in `(M\Sn) ∪ {n}` (because any ov-child
> atom of m must again be in `Sn\{n}`), so (MONO) is preserved.
>    The same can be proved for the operation of cutting `{m, m+}` or
> `{m, m−}`; let us consider `{m, m+}` as the other case is similar. Here,
> cutting `{m, m+}` may create bottom fixed ends at ov-parents of m and `m+`,
> but none of them belong to `Sn\{n}` (so (MONO) is not affected), because m
> is a highest remaining atom (so no ov-parent of m still remains in `Sn`, in
> particular `m+ ∉ Sn` and no ov-parent of `m+` can be in `Sn`). Moreover,
> cutting `{m, m+}` may create top fixed ends at ov-children of m and `m+`,
> but they all have to be in `Sn\{n}` (so again (MONO) is not affected)."

This module is the mirror image of `Boltzmann.Molecule.Cutting.Mono` for the
algorithm DOWN of `Boltzmann.Molecule.Cutting.Down`, obtained by the
substitution of Definition 12.1: top for bottom, ov-parent for ov-child,
ancestors for descendants, lowest for highest.  So the dual set `Sn\{n}`
carries no C-*top* fixed end and its complement carries no C-*bottom* fixed
end, and the input condition is `NoCBottomFixedEnd`.

The supporting facts of `Mono` are stated in an undirected or explicitly
two-sided form, so they are reused verbatim; only the two order lemmas for
`ancestorsIn` are new here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## The order lemmas for the dual set `Sn` of Definition 12.1(2) -/

/-- A surviving strict ancestor of an atom of an ancestor set is again in that
set, and is never its anchor.  This is the dual of
`mem_descendantsIn_of_precedes`. -/
theorem mem_ancestorsIn_of_precedes (M : RawIncidence)
    (hacyclic : M.ParentAcyclic) {S : Finset M.Atom} {n m a : M.Atom}
    (hm : m ∈ M.ancestorsIn S n) (hprec : M.Precedes m a) (ha : a ∈ S) :
    a ∈ M.ancestorsIn S n ∧ a ≠ n := by
  classical
  rw [mem_ancestorsIn] at hm
  have han : M.Precedes n a := by
    rcases hm.2 with hEq | hnm
    · exact hEq ▸ hprec
    · exact Relation.TransGen.trans hprec hnm
  refine ⟨(M.mem_ancestorsIn S n a).mpr ⟨ha, Or.inr han⟩, ?_⟩
  intro hEq
  subst hEq
  exact hacyclic a han

/-- An ov-parent is an ancestor, so it belongs to every ancestor set that
contains its ov-child, and it is never the anchor of that set.  This is the
dual of `mem_descendantsIn_of_ovParent`. -/
theorem mem_ancestorsIn_of_ovParent (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    {S : Finset M.Atom} {n m a : M.Atom} (hm : m ∈ M.ancestorsIn S n)
    (h : M.OvParent a m) (ha : a ∈ S) :
    a ∈ M.ancestorsIn S n ∧ a ≠ n :=
  M.mem_ancestorsIn_of_precedes hacyclic hm (M.precedes_of_ovParent hpath h) ha

/-! ## Definition 12.1(1) dualised: cutting a degree-2 atom -/

/-- **Proposition 12.2(1) for DOWN, the step of Definition 12.1(1).**  Cutting
a degree-2 atom as free out of a state with no C-bottom fixed end leaves a
state with no C-bottom fixed end.  Dually to the paper's reason, Remark 8.7:
such an atom has no ov-parent, so the cut only creates top fixed ends at its
ov-children. -/
theorem noCBottomFixedEndIn_erase_of_degreeIn_two (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {S : Finset M.Atom} {n : M.Atom}
    (hn : n ∈ S) (hdeg : M.degreeIn S n = 2)
    (hmono : M.NoCBottomFixedEndIn S S) :
    M.NoCBottomFixedEndIn (S.erase n) (S.erase n) := by
  classical
  intro p hmem hC hside hfix
  have haS : M.portAtom p ∈ S := Finset.mem_of_mem_erase hmem
  have hold : M.portForm S p ≠ .nonemptyEnd .fixed := hmono p haS hC hside
  obtain ⟨b, hbS, hbT, _, hintact, hb, _⟩ :=
    M.exists_cut_ovChild_of_newlyFixed_bottom hpath (Finset.erase_subset n S)
      hC hside hmem hold hfix
  have hbn : b = n := by
    by_contra hne
    exact hbT (Finset.mem_erase.mpr ⟨hne, hbS⟩)
  subst hbn
  have hane : b ≠ M.portAtom p := by
    intro hEq
    exact (Finset.mem_erase.mp hmem).1 hEq.symm
  -- a port of the cut atom on the same maximal ov-segment
  obtain ⟨r, hratom, hrsame⟩ := (M.mem_segmentAtoms _ _).mp hb
  have hrnonfix : M.portForm S r ≠ .nonemptyEnd .fixed :=
    M.portForm_ne_fixed_on_segment hpath hreg hintact
      (M.portAtom_mem_segmentAtoms p) hb (Ne.symm hane) hrsame
  cases hkind : M.atomKind b with
  | C =>
      -- the cut atom is an endpoint of the segment, reached from above
      have hrtop : M.portSide r = .top := by
        cases hsr : M.portSide r with
        | top => rfl
        | bottom =>
            exfalso
            have hincA :
                M.EdgeAtAtomOnSide (M.portAtom p) .bottom (M.portEdge p) :=
              (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, hside, rfl⟩
            have hincN : M.EdgeAtAtomOnSide b .bottom (M.portEdge r) :=
              (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨r, hratom, hsr, rfl⟩
            by_cases hEq : M.portEdge p = M.portEdge r
            · rw [hEq] at hincA
              exact hane (hpath.eq_atom_of_edgeAtAtomOnSide hincN hincA)
            · have h1 := M.reflTransGen_oSerialNext_of_cAtom_bottom hpath
                hincA hC hrsame
              have h2 := M.reflTransGen_oSerialNext_of_cAtom_bottom hpath
                hincN (hratom ▸ hkind) (M.sameMaximalOvSegment_symm hrsame)
              exact hpath.edgePrecedes_asymm
                (M.edgePrecedes_of_reflTransGen_oSerialNext h1 (Ne.symm hEq))
                (M.edgePrecedes_of_reflTransGen_oSerialNext h2 hEq)
      -- a degree-2 C-atom with no bottom fixed end has both top ports fixed
      have hcard : (M.fixedPortsIn S b).card = 2 := by
        have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom S b
        omega
      have hsubports : M.fixedPortsIn S b ⊆ M.topPortsAt b := by
        intro x hx
        rw [mem_fixedPortsIn] at hx
        refine (M.mem_topPortsAt b x).mpr ⟨hx.1, ?_⟩
        cases hsx : M.portSide x with
        | top => rfl
        | bottom =>
            exact absurd hx.2
              (hmono x (hx.1 ▸ hbS) (hx.1 ▸ hkind) hsx)
      have heqports : M.fixedPortsIn S b = M.topPortsAt b := by
        refine Finset.eq_of_subset_of_card_le hsubports ?_
        rw [hcard, M.card_topPortsAt htop b]
      have hrmem : r ∈ M.topPortsAt b :=
        (M.mem_topPortsAt b r).mpr ⟨hratom, hrtop⟩
      rw [← heqports, mem_fixedPortsIn] at hrmem
      exact hrnonfix hrmem.2
  | O =>
      -- Remark 8.7(i): the simple pair at a degree-2 O-atom is inert
      obtain ⟨q, hqserial, hqfix⟩ :=
        M.serialPartner_fixed_of_degreeIn_two hpath hacyclic hreg htop hbottom
          hbS hkind (by rw [← hdeg]) hratom hrnonfix
      have hqsame : M.SameMaximalOvSegment (M.portEdge r) (M.portEdge q) :=
        M.sameMaximalOvSegment_of_serialPortsAt (hratom ▸ hkind) hqserial
      exact M.portForm_ne_fixed_on_segment hpath hreg hintact
        (M.portAtom_mem_segmentAtoms p) hb (Ne.symm hane)
        (hrsame.trans hqsame) hqfix

/-! ## (MONO) for DOWN as a property of a configuration -/

/-- **(MONO) of Proposition 12.2(1), dualised to DOWN.**  The set `Sn \ {n}`
carries no C-top fixed end, and its complement carries no C-bottom fixed
end. -/
def MonoDownProperty (M : RawIncidence) (st : DownState M) : Prop :=
  M.NoCTopFixedEndIn st.remaining (st.focus \ st.anchor) ∧
    M.NoCBottomFixedEndIn st.remaining (st.remaining \ (st.focus \ st.anchor))

/-- Under (MONO) for DOWN every surviving atom has degree at least two: its
fixed ends all sit on one side at a C-atom, and pair off with free ends at an
O-atom.  This is `two_le_degreeIn_of_monoProperty` restated for
`MonoDownProperty`. -/
theorem two_le_degreeIn_of_monoDownProperty (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {st : DownState M}
    (hmono : M.MonoDownProperty st) {a : M.Atom} (ha : a ∈ st.remaining) :
    2 ≤ M.degreeIn st.remaining a := by
  classical
  have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom st.remaining a
  have hle : (M.fixedPortsIn st.remaining a).card ≤ 2 := by
    cases hkind : M.atomKind a with
    | C =>
        by_cases hD : a ∈ st.focus \ st.anchor
        · have hsub : M.fixedPortsIn st.remaining a ⊆ M.bottomPortsAt a := by
            intro x hx
            rw [mem_fixedPortsIn] at hx
            refine (M.mem_bottomPortsAt a x).mpr ⟨hx.1, ?_⟩
            cases hsx : M.portSide x with
            | bottom => rfl
            | top =>
                exact absurd hx.2
                  (hmono.1 x (hx.1 ▸ hD) (hx.1 ▸ hkind) hsx)
          calc (M.fixedPortsIn st.remaining a).card
              ≤ (M.bottomPortsAt a).card := Finset.card_le_card hsub
            _ = 2 := M.card_bottomPortsAt hbottom a
        · have hmemU : a ∈ st.remaining \ (st.focus \ st.anchor) :=
            Finset.mem_sdiff.mpr ⟨ha, hD⟩
          have hsub : M.fixedPortsIn st.remaining a ⊆ M.topPortsAt a := by
            intro x hx
            rw [mem_fixedPortsIn] at hx
            refine (M.mem_topPortsAt a x).mpr ⟨hx.1, ?_⟩
            cases hsx : M.portSide x with
            | top => rfl
            | bottom =>
                exact absurd hx.2
                  (hmono.2 x (hx.1 ▸ hmemU) (hx.1 ▸ hkind) hsx)
          calc (M.fixedPortsIn st.remaining a).card
              ≤ (M.topPortsAt a).card := Finset.card_le_card hsub
            _ = 2 := M.card_topPortsAt htop a
    | O =>
        have himage :
            (M.fixedPortsIn st.remaining a).image (M.serialPartner hpath) ⊆
              M.nonFixedPortsIn st.remaining a := by
          intro x hx
          rw [Finset.mem_image] at hx
          obtain ⟨y, hy, rfl⟩ := hx
          rw [mem_fixedPortsIn] at hy
          rw [mem_nonFixedPortsIn]
          refine ⟨?_, ?_⟩
          · exact (M.serialPortsAt_serialPartner hpath y).1.symm.trans hy.1
          · exact M.portForm_serialPartner_ne_fixed hpath hacyclic hreg
              (hy.1 ▸ ha) (hy.1 ▸ hkind) hy.2
        have hcardimage :
            ((M.fixedPortsIn st.remaining a).image
              (M.serialPartner hpath)).card =
                (M.fixedPortsIn st.remaining a).card :=
          Finset.card_image_of_injOn fun x _ y _ hEq =>
            M.serialPartner_injective hpath hacyclic hEq
        have hle' : (M.fixedPortsIn st.remaining a).card ≤
            M.degreeIn st.remaining a := by
          rw [← hcardimage]
          exact Finset.card_le_card himage
        omega
  omega

/-! ## Definition 12.1(2) dualised: choosing the next anchor -/

/-- **Proposition 12.2(1) for DOWN, the step of Definition 12.1(2).**  Choosing
the next anchor preserves (MONO): every strict ancestor of a highest degree-3
atom has degree 4, hence no fixed end at all. -/
theorem monoDownProperty_choose (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {st : DownState M}
    (hfocus : st.focus = ∅) (hmono : M.MonoDownProperty st)
    (hdeg2 : ∀ m ∈ st.remaining, M.degreeIn st.remaining m ≠ 2) {n : M.Atom}
    (hdeg3 : ∀ a ∈ st.remaining, M.Precedes n a →
      M.degreeIn st.remaining a ≠ 3) :
    M.MonoDownProperty ⟨st.remaining, M.ancestorsIn st.remaining n, {n}⟩ := by
  classical
  have hDempty : st.focus \ st.anchor = ∅ := by rw [hfocus]; simp
  constructor
  · intro p hmemA _ _
    rw [Finset.mem_sdiff, mem_ancestorsIn, Finset.mem_singleton] at hmemA
    obtain ⟨⟨hrem, hanc⟩, hne⟩ := hmemA
    have hprec : M.Precedes n (M.portAtom p) := by
      rcases hanc with hEq | hprec
      · exact absurd hEq hne
      · exact hprec
    have hdeg : M.degreeIn st.remaining (M.portAtom p) = 4 := by
      have hlow := M.two_le_degreeIn_of_monoDownProperty hpath hacyclic hreg
        htop hbottom hmono hrem
      have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom st.remaining
        (M.portAtom p)
      have h2 := hdeg2 _ hrem
      have h3 := hdeg3 _ hrem hprec
      omega
    have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom st.remaining
      (M.portAtom p)
    have hzero : (M.fixedPortsIn st.remaining (M.portAtom p)).card = 0 := by
      omega
    intro hfix
    have : p ∈ M.fixedPortsIn st.remaining (M.portAtom p) :=
      (M.mem_fixedPortsIn _ _ _).mpr ⟨rfl, hfix⟩
    rw [Finset.card_eq_zero] at hzero
    rw [hzero] at this
    exact Finset.notMem_empty p this
  · refine hmono.2.mono ?_
    rw [hDempty]
    exact fun x hx => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1,
      Finset.notMem_empty x⟩

/-! ## Definition 12.1(1) dualised: the degree-2 step preserves (MONO) -/

/-- **Proposition 12.2(1) for DOWN, the step of Definition 12.1(1).** -/
theorem monoDownProperty_degTwo (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {st : DownState M}
    (hfocus : st.focus = ∅) (hmono : M.MonoDownProperty st) {n : M.Atom}
    (hn : n ∈ st.remaining) (hdeg : M.degreeIn st.remaining n = 2) :
    M.MonoDownProperty ⟨st.remaining.erase n, ∅, ∅⟩ := by
  classical
  have hDempty : st.focus \ st.anchor = ∅ := by rw [hfocus]; simp
  have hall : M.NoCBottomFixedEndIn st.remaining st.remaining := by
    refine hmono.2.mono ?_
    rw [hDempty]
    exact fun x hx => Finset.mem_sdiff.mpr ⟨hx, Finset.notMem_empty x⟩
  refine ⟨fun p hp => absurd hp (by simp), ?_⟩
  have hstep := M.noCBottomFixedEndIn_erase_of_degreeIn_two hpath hacyclic hreg
    htop hbottom hn hdeg hall
  refine hstep.mono ?_
  simp

/-! ## Definition 12.1(3) dualised: the cutting steps preserve (MONO) -/

/-- **Proposition 12.2(1) for DOWN, the single cut of Definition 12.1(3).**
Cutting a lowest remaining atom of `Sn` as free preserves (MONO): it creates no
C-top fixed end inside `Sn \ {n}` because every ov-child of a lowest atom has
already been cut, and no C-bottom fixed end outside because every ov-parent of
an atom of `Sn` is again in `Sn \ {n}`. -/
theorem monoDownProperty_cutSingle (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    {st : DownState M} (hinv : M.DownInvariant st)
    (hmono : M.MonoDownProperty st) {m : M.Atom}
    (hlow : M.IsLowestIn st.focus m) :
    M.MonoDownProperty
      ⟨st.remaining.erase m, st.focus.erase m, st.anchor⟩ := by
  classical
  obtain ⟨n, hanchor, hfocusEq⟩ : ∃ n : M.Atom, st.anchor = {n} ∧
      st.focus = M.ancestorsIn st.remaining n := by
    rcases hinv.anchor_spec with ⟨_, hfocus⟩ | h
    · exact absurd (hfocus ▸ hlow.1) (Finset.notMem_empty m)
    · exact h
  constructor
  · intro p hpA hC hside hfix
    rw [Finset.mem_sdiff, Finset.mem_erase] at hpA
    obtain ⟨⟨hne, hfocusMem⟩, hnotAnchor⟩ := hpA
    have hD : M.portAtom p ∈ st.focus \ st.anchor :=
      Finset.mem_sdiff.mpr ⟨hfocusMem, hnotAnchor⟩
    have hold := hmono.1 p hD hC hside
    obtain ⟨b, hbS, hbT, hov, _, _, _⟩ :=
      M.exists_cut_ovParent_of_newlyFixed_top hpath
        (Finset.erase_subset m st.remaining) hC hside
        (Finset.mem_erase.mpr ⟨hne, hinv.focus_subset hfocusMem⟩) hold hfix
    have hbm : b = m := by
      by_contra hcon
      exact hbT (Finset.mem_erase.mpr ⟨hcon, hbS⟩)
    subst hbm
    exact hlow.2 (M.portAtom p) hfocusMem
      (M.precedes_of_ovParent hpath (M.ovParent_of_ovParentIn hov))
  · intro p hpU hC hside hfix
    rw [Finset.mem_sdiff, Finset.mem_erase] at hpU
    obtain ⟨⟨hne, hrem⟩, hnotA'⟩ := hpU
    have hnotD : M.portAtom p ∉ st.focus \ st.anchor := by
      intro hD
      rw [Finset.mem_sdiff] at hD
      exact hnotA'
        (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hne, hD.1⟩, hD.2⟩)
    have hold := hmono.2 p (Finset.mem_sdiff.mpr ⟨hrem, hnotD⟩) hC hside
    obtain ⟨b, hbS, hbT, hov, _, _, _⟩ :=
      M.exists_cut_ovChild_of_newlyFixed_bottom hpath
        (Finset.erase_subset m st.remaining) hC hside
        (Finset.mem_erase.mpr ⟨hne, hrem⟩) hold hfix
    have hbm : b = m := by
      by_contra hcon
      exact hbT (Finset.mem_erase.mpr ⟨hcon, hbS⟩)
    subst hbm
    have hmanc : b ∈ M.ancestorsIn st.remaining n := by
      rw [← hfocusEq]; exact hlow.1
    obtain ⟨hmemAnc, hneN⟩ := M.mem_ancestorsIn_of_ovParent hpath hacyclic
      hmanc (M.ovParent_of_ovParentIn hov) hrem
    refine hnotD (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)
    · rw [hfocusEq]; exact hmemAnc
    · rw [hanchor, Finset.mem_singleton]; exact hneN

/-- **Proposition 12.2(1) for DOWN, the pair cut of Definition 12.1(3).**
Cutting `{m, m+}` or `{m, m−}` as free preserves (MONO).  Remark 8.7(ii) is
what makes the second atom harmless: it has degree 3, so all of its ov-parents
share one maximal ov-segment, and so do all of its ov-children. -/
theorem monoDownProperty_cutPair (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {st : DownState M}
    (hinv : M.DownInvariant st) (hmono : M.MonoDownProperty st)
    {m k : M.Atom} (hlow : M.IsLowestIn st.focus m)
    (hk : k ∈ st.remaining) (hdegk : M.degreeIn st.remaining k = 3)
    (hov : M.OvParentIn st.remaining k m ∨ M.OvParentIn st.remaining m k) :
    M.MonoDownProperty
      ⟨st.remaining \ {m, k}, st.focus \ {m, k}, st.anchor⟩ := by
  classical
  obtain ⟨n, hanchor, hfocusEq⟩ : ∃ n : M.Atom, st.anchor = {n} ∧
      st.focus = M.ancestorsIn st.remaining n := by
    rcases hinv.anchor_spec with ⟨_, hfocus⟩ | h
    · exact absurd (hfocus ▸ hlow.1) (Finset.notMem_empty m)
    · exact h
  have hmanc : m ∈ M.ancestorsIn st.remaining n := by
    rw [← hfocusEq]; exact hlow.1
  have hsubset : st.remaining \ {m, k} ⊆ st.remaining := Finset.sdiff_subset
  -- the second atom is below `m` only in the ov-child case
  have hknotfocus : M.OvParentIn st.remaining m k → k ∉ st.focus := by
    intro hmk hkfocus
    exact hlow.2 k hkfocus
      (M.precedes_of_ovParent hpath (M.ovParent_of_ovParentIn hmk))
  have hkanc : M.OvParentIn st.remaining k m →
      k ∈ M.ancestorsIn st.remaining n ∧ k ≠ n := fun hkm =>
    M.mem_ancestorsIn_of_ovParent hpath hacyclic hmanc
      (M.ovParent_of_ovParentIn hkm) hk
  constructor
  · intro p hpA hC hside hfix
    rw [Finset.mem_sdiff, Finset.mem_sdiff] at hpA
    obtain ⟨⟨hfocusMem, hnotPair⟩, hnotAnchor⟩ := hpA
    have hanem : M.portAtom p ≠ m := fun hEq => hnotPair (by simp [hEq])
    have hanek : M.portAtom p ≠ k := fun hEq => hnotPair (by simp [hEq])
    have hD : M.portAtom p ∈ st.focus \ st.anchor :=
      Finset.mem_sdiff.mpr ⟨hfocusMem, hnotAnchor⟩
    have hold := hmono.1 p hD hC hside
    have hmemT : M.portAtom p ∈ st.remaining \ {m, k} :=
      Finset.mem_sdiff.mpr ⟨hinv.focus_subset hfocusMem, hnotPair⟩
    obtain ⟨b, hbS, hbT, hovb, hintact, _, hsees⟩ :=
      M.exists_cut_ovParent_of_newlyFixed_top hpath hsubset hC hside hmemT
        hold hfix
    have hbpair : b = m ∨ b = k := by
      by_contra hcon
      exact hbT (Finset.mem_sdiff.mpr
        ⟨hbS, by simp [not_or] at hcon ⊢; exact hcon⟩)
    have hfinal : M.Precedes (M.portAtom p) m := by
      rcases hbpair with rfl | rfl
      · exact M.precedes_of_ovParent hpath (M.ovParent_of_ovParentIn hovb)
      · rcases hov with hkm | hmk
        · -- the cut partner is an ov-parent of `m`; both `m` and `a` are its
          -- ov-children, so they share one maximal ov-segment
          have hkD : b ∈ st.focus \ st.anchor := by
            obtain ⟨hanc, hneN⟩ := hkanc hkm
            exact Finset.mem_sdiff.mpr ⟨by rw [hfocusEq]; exact hanc,
              by rw [hanchor, Finset.mem_singleton]; exact hneN⟩
          have hCk : M.atomKind b = .C → ∀ q : M.Port, M.portAtom q = b →
              M.portSide q = .top → M.portForm st.remaining q ≠
                .nonemptyEnd .fixed := by
            intro hkind q hqatom hqside
            exact hmono.1 q (hqatom ▸ hkD) (hqatom ▸ hkind) hqside
          have hmmem : m ∈ M.segmentAtoms (M.portEdge p) :=
            M.mem_segmentAtoms_of_two_ovChildIn hpath hreg htop hbottom hk
              hdegk hCk rfl hside hintact hsees (Ne.symm hanek) hkm
          exact M.precedes_of_ovParent hpath
            (M.ovParent_of_seesAtom_top hside
              (M.seesAtom_of_cAtom_top hpath hside hC hmmem (Ne.symm hanem)))
        · exact Relation.TransGen.trans
            (M.precedes_of_ovParent hpath (M.ovParent_of_ovParentIn hmk))
            (M.precedes_of_ovParent hpath (M.ovParent_of_ovParentIn hovb))
    exact hlow.2 (M.portAtom p) hfocusMem hfinal
  · intro p hpU hC hside hfix
    rw [Finset.mem_sdiff, Finset.mem_sdiff] at hpU
    obtain ⟨⟨hrem, hnotPair⟩, hnotA'⟩ := hpU
    have hanem : M.portAtom p ≠ m := fun hEq => hnotPair (by simp [hEq])
    have hanek : M.portAtom p ≠ k := fun hEq => hnotPair (by simp [hEq])
    have hnotD : M.portAtom p ∉ st.focus \ st.anchor := by
      intro hD
      rw [Finset.mem_sdiff] at hD
      exact hnotA' (Finset.mem_sdiff.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hD.1, hnotPair⟩, hD.2⟩)
    have hold := hmono.2 p (Finset.mem_sdiff.mpr ⟨hrem, hnotD⟩) hC hside
    have hmemT : M.portAtom p ∈ st.remaining \ {m, k} :=
      Finset.mem_sdiff.mpr ⟨hrem, hnotPair⟩
    obtain ⟨b, hbS, hbT, hovb, hintact, _, hsees⟩ :=
      M.exists_cut_ovChild_of_newlyFixed_bottom hpath hsubset hC hside hmemT
        hold hfix
    have hbpair : b = m ∨ b = k := by
      by_contra hcon
      exact hbT (Finset.mem_sdiff.mpr
        ⟨hbS, by simp [not_or] at hcon ⊢; exact hcon⟩)
    have hfinal : M.Precedes m (M.portAtom p) := by
      rcases hbpair with rfl | rfl
      · exact M.precedes_of_ovParent hpath (M.ovParent_of_ovParentIn hovb)
      · rcases hov with hkm | hmk
        · exact Relation.TransGen.trans
            (M.precedes_of_ovParent hpath (M.ovParent_of_ovParentIn hovb))
            (M.precedes_of_ovParent hpath (M.ovParent_of_ovParentIn hkm))
        · -- the cut partner is an ov-child of `m`; both `m` and `a` are its
          -- ov-parents, so they share one maximal ov-segment
          have hkU : b ∈ st.remaining \ (st.focus \ st.anchor) :=
            Finset.mem_sdiff.mpr ⟨hk, fun hmem =>
              hknotfocus hmk (Finset.mem_sdiff.mp hmem).1⟩
          have hCk : M.atomKind b = .C → ∀ q : M.Port, M.portAtom q = b →
              M.portSide q = .bottom → M.portForm st.remaining q ≠
                .nonemptyEnd .fixed := by
            intro hkind q hqatom hqside
            exact hmono.2 q (hqatom ▸ hkU) (hqatom ▸ hkind) hqside
          have hmmem : m ∈ M.segmentAtoms (M.portEdge p) :=
            M.mem_segmentAtoms_of_two_ovParentIn hpath hreg htop hbottom hk
              hdegk hCk rfl hside hintact hsees (Ne.symm hanek) hmk
          exact M.precedes_of_ovParent hpath
            (M.ovParent_of_seesAtom_bottom hside
              (M.seesAtom_of_cAtom_bottom hpath hside hC hmmem
                (Ne.symm hanem)))
    obtain ⟨hmemAnc, hneN⟩ :=
      M.mem_ancestorsIn_of_precedes hacyclic hmanc hfinal hrem
    refine hnotD (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)
    · rw [hfocusEq]; exact hmemAnc
    · rw [hanchor, Finset.mem_singleton]; exact hneN

/-! ## (MONO) holds throughout any execution of DOWN -/

/-- **Proposition 12.2(1) for DOWN, (MONO).**  Every legal step of DOWN
preserves the monotonicity property. -/
theorem monoDownProperty_step (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {st : DownState M}
    {A : Finset M.Atom} {st' : DownState M} (hstep : M.DownStep st A st')
    (hinv : M.DownInvariant st) (hmono : M.MonoDownProperty st) :
    M.MonoDownProperty st' := by
  cases hstep with
  | @degTwo _ hfocus hn hdeg =>
      exact M.monoDownProperty_degTwo hpath hacyclic hreg htop hbottom hfocus
        hmono hn hdeg
  | @chooseDegThree _ hfocus hdeg2 hhigh =>
      refine M.monoDownProperty_choose hpath hacyclic hreg htop hbottom hfocus
        hmono hdeg2 ?_
      intro a ha hprec hdeg3
      exact hhigh.2 a (Finset.mem_filter.mpr ⟨ha, hdeg3⟩) hprec
  | @chooseAny _ hfocus hdeg2 hdeg3 _ =>
      exact M.monoDownProperty_choose hpath hacyclic hreg htop hbottom hfocus
        hmono hdeg2 (fun a ha _ => hdeg3 a ha)
  | @cutSingle _ hlow _ =>
      exact M.monoDownProperty_cutSingle hpath hacyclic hinv hmono hlow
  | @cutPair _ _ hlow _ hk _ hdegk hov =>
      exact M.monoDownProperty_cutPair hpath hacyclic hreg htop hbottom hinv
        hmono hlow hk hdegk hov

/-- (MONO) and the structural invariant of DOWN are preserved along any
execution. -/
theorem monoDownProperty_downReaches (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {st st' : DownState M}
    (hreach : M.DownReaches st st') (hinv : M.DownInvariant st)
    (hmono : M.MonoDownProperty st) :
    M.DownInvariant st' ∧ M.MonoDownProperty st' := by
  induction hreach with
  | refl => exact ⟨hinv, hmono⟩
  | tail _ hstep ih =>
      obtain ⟨hinv', hmono'⟩ := ih
      obtain ⟨A, hA⟩ := hstep
      exact ⟨hA.downInvariant hinv',
        M.monoDownProperty_step hpath hacyclic hreg htop hbottom hA hinv'
          hmono'⟩

/-- The initial configuration of an admissible input of DOWN satisfies
(MONO). -/
theorem monoDownProperty_initialDownState (M : RawIncidence)
    (h : M.NoCBottomFixedEnd) : M.MonoDownProperty (M.initialDownState) := by
  classical
  constructor
  · intro p hp
    simp only [initialDownState, Finset.empty_sdiff] at hp
    exact absurd hp (Finset.notMem_empty _)
  · intro p _ hC hside
    show M.portForm Finset.univ p ≠ _
    rw [M.portForm_univ p]
    exact h p hC hside

/-- **Proposition 12.2(1) for DOWN, (MONO), for an execution on the whole
molecule.** -/
theorem monoDownProperty_of_downReaches_initial (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h : M.NoCBottomFixedEnd)
    {fin : DownState M} (hreach : M.DownReaches (M.initialDownState) fin) :
    M.MonoDownProperty fin :=
  (M.monoDownProperty_downReaches hpath hacyclic hreg htop hbottom hreach
    ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
      fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩
    (M.monoDownProperty_initialDownState h)).2


end RawIncidence

end Boltzmann.Molecule
