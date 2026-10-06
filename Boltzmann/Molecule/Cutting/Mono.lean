module

public import Boltzmann.Molecule.Cutting.DegThree

/-!
# Proposition 12.2(1): the monotonicity property (MONO)

Locked source: arXiv:2408.07818v3, Proposition 12.2(1), printed page 127:

> "We have the following monotonicity property (MONO): throughout the process
> of UP, the set `Sn\{n}` will not have any C-bottom fixed end, and
> `(M\Sn) ∪ {n}` will not have any C-top fixed end (in particular, when all
> atoms in `Sn` have been cut and before the next `n` is chosen in Definition
> 12.1 (2), there is no C-top fixed end in whole `M`)."

This module defines the property and supplies the transfer lemmas that drive
its proof: a cut creates a new fixed end at a C-atom only along a maximal
ov-segment that was intact, and the side of the new fixed end records whether
the cut atom lay below or above.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## C-top and C-bottom fixed ends -/

/-- No C-atom of the given set carries a top fixed end in the given state. -/
def NoCTopFixedEndIn (M : RawIncidence) (S X : Finset M.Atom) : Prop :=
  ∀ p : M.Port, M.portAtom p ∈ X → M.atomKind (M.portAtom p) = .C →
    M.portSide p = .top → M.portForm S p ≠ .nonemptyEnd .fixed

/-- No C-atom of the given set carries a bottom fixed end in the given state. -/
def NoCBottomFixedEndIn (M : RawIncidence) (S X : Finset M.Atom) : Prop :=
  ∀ p : M.Port, M.portAtom p ∈ X → M.atomKind (M.portAtom p) = .C →
    M.portSide p = .bottom → M.portForm S p ≠ .nonemptyEnd .fixed

theorem NoCTopFixedEndIn.mono {S X Y : Finset M.Atom}
    (h : M.NoCTopFixedEndIn S X) (hsub : Y ⊆ X) : M.NoCTopFixedEndIn S Y :=
  fun p hp => h p (hsub hp)

theorem NoCBottomFixedEndIn.mono {S X Y : Finset M.Atom}
    (h : M.NoCBottomFixedEndIn S X) (hsub : Y ⊆ X) :
    M.NoCBottomFixedEndIn S Y :=
  fun p hp => h p (hsub hp)

/-! ## Transfer: which atom created a new fixed end, and on which side -/

/-- A new fixed end on a bottom port of a C-atom is created by a cut atom that
the C-atom is an ov-parent of, along a segment intact before the cut. -/
theorem exists_cut_ovChild_of_newlyFixed_bottom (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {S T : Finset M.Atom} (hsub : T ⊆ S)
    {p : M.Port} (hC : M.atomKind (M.portAtom p) = .C)
    (hside : M.portSide p = .bottom) (hmemT : M.portAtom p ∈ T)
    (hold : M.portForm S p ≠ .nonemptyEnd .fixed)
    (hnew : M.portForm T p = .nonemptyEnd .fixed) :
    ∃ b : M.Atom, b ∈ S ∧ b ∉ T ∧ M.OvParentIn S (M.portAtom p) b ∧
      M.SegmentIntact S (M.portEdge p) ∧
      b ∈ M.segmentAtoms (M.portEdge p) ∧ M.SeesAtom p b := by
  classical
  have hp : p ∈ M.newlyFixedPortsAt S T (M.portAtom p) :=
    (M.mem_newlyFixedPortsAt _ _ _ _).mpr ⟨rfl, hold, hnew⟩
  obtain ⟨hintact, _, b, hb, hbS, hbT⟩ :=
    M.exists_cut_atom_of_mem_newlyFixedPortsAt hsub hp
  have hne : b ≠ M.portAtom p := by
    intro hEq
    exact hbT (hEq ▸ hmemT)
  have hsees := M.seesAtom_of_cAtom_bottom hpath hside hC hb hne
  exact ⟨b, hbS, hbT, ⟨p, rfl, hside, hintact, hne, hsees⟩, hintact, hb, hsees⟩

/-- A new fixed end on a top port of a C-atom is created by a cut atom that is
an ov-parent of the C-atom, along a segment intact before the cut. -/
theorem exists_cut_ovParent_of_newlyFixed_top (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {S T : Finset M.Atom} (hsub : T ⊆ S)
    {p : M.Port} (hC : M.atomKind (M.portAtom p) = .C)
    (hside : M.portSide p = .top) (hmemT : M.portAtom p ∈ T)
    (hold : M.portForm S p ≠ .nonemptyEnd .fixed)
    (hnew : M.portForm T p = .nonemptyEnd .fixed) :
    ∃ b : M.Atom, b ∈ S ∧ b ∉ T ∧ M.OvParentIn S b (M.portAtom p) ∧
      M.SegmentIntact S (M.portEdge p) ∧
      b ∈ M.segmentAtoms (M.portEdge p) ∧ M.SeesAtom p b := by
  classical
  have hp : p ∈ M.newlyFixedPortsAt S T (M.portAtom p) :=
    (M.mem_newlyFixedPortsAt _ _ _ _).mpr ⟨rfl, hold, hnew⟩
  obtain ⟨hintact, _, b, hb, hbS, hbT⟩ :=
    M.exists_cut_atom_of_mem_newlyFixedPortsAt hsub hp
  have hne : b ≠ M.portAtom p := by
    intro hEq
    exact hbT (hEq ▸ hmemT)
  have hsees := M.seesAtom_of_cAtom_top hpath hside hC hb hne
  rcases hsees with ⟨hbot, _⟩ | ⟨hstop, high, hhigh, hchain⟩
  · exact absurd (hside ▸ hbot) (fun hEq => Side.noConfusion hEq)
  · obtain ⟨q, hqatom, hqside, hqedge⟩ :=
      M.exists_port_of_edgeAtAtomOnSide hhigh
    refine ⟨b, hbS, hbT, ⟨q, hqatom, hqside, ?_, Ne.symm hne, ?_⟩, hintact, hb,
      Or.inr ⟨hstop, high, hhigh, hchain⟩⟩
    · refine (M.segmentIntact_congr S ?_).mp hintact
      rw [hqedge]
      exact Relation.ReflTransGen.mono (fun _ _ hstep => Or.inl hstep) _ _ hchain
    · refine Or.inl ⟨hqside, M.portEdge p, ?_, ?_⟩
      · exact (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, hside, rfl⟩
      · rw [hqedge]; exact hchain


/-! ## Definition 12.1(1): cutting a degree-2 atom -/

/-- **Proposition 12.2(1), the step of Definition 12.1(1).**  Cutting a degree-2
atom as free out of a state with no C-top fixed end leaves a state with no C-top
fixed end.  The paper's reason is Remark 8.7: such an atom has no ov-child, so
the cut only creates bottom fixed ends at its ov-parents. -/
theorem noCTopFixedEndIn_erase_of_degreeIn_two (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {S : Finset M.Atom} {n : M.Atom}
    (hn : n ∈ S) (hdeg : M.degreeIn S n = 2)
    (hmono : M.NoCTopFixedEndIn S S) :
    M.NoCTopFixedEndIn (S.erase n) (S.erase n) := by
  classical
  intro p hmem hC hside hfix
  have haS : M.portAtom p ∈ S := Finset.mem_of_mem_erase hmem
  have hold : M.portForm S p ≠ .nonemptyEnd .fixed := hmono p haS hC hside
  obtain ⟨b, hbS, hbT, _, hintact, hb, _⟩ :=
    M.exists_cut_ovParent_of_newlyFixed_top hpath (Finset.erase_subset n S)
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
      -- the cut atom is an endpoint of the segment, reached from below
      have hrbottom : M.portSide r = .bottom := by
        cases hsr : M.portSide r with
        | bottom => rfl
        | top =>
            exfalso
            have hincA : M.EdgeAtAtomOnSide (M.portAtom p) .top (M.portEdge p) :=
              (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, hside, rfl⟩
            have hincN : M.EdgeAtAtomOnSide b .top (M.portEdge r) :=
              (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨r, hratom, hsr, rfl⟩
            by_cases hEq : M.portEdge p = M.portEdge r
            · rw [hEq] at hincA
              exact hane (hpath.eq_atom_of_edgeAtAtomOnSide hincN hincA)
            · have h1 := M.reflTransGen_oSerialNext_of_cAtom_top hpath hincA hC
                hrsame
              have h2 := M.reflTransGen_oSerialNext_of_cAtom_top hpath hincN
                (hratom ▸ hkind) (M.sameMaximalOvSegment_symm hrsame)
              exact hpath.edgePrecedes_asymm
                (M.edgePrecedes_of_reflTransGen_oSerialNext h1 hEq)
                (M.edgePrecedes_of_reflTransGen_oSerialNext h2 (Ne.symm hEq))
      -- a degree-2 C-atom with no top fixed end has both bottom ports fixed
      have hcard : (M.fixedPortsIn S b).card = 2 := by
        have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom S b
        omega
      have hsubports : M.fixedPortsIn S b ⊆ M.bottomPortsAt b := by
        intro x hx
        rw [mem_fixedPortsIn] at hx
        refine (M.mem_bottomPortsAt b x).mpr ⟨hx.1, ?_⟩
        cases hsx : M.portSide x with
        | bottom => rfl
        | top =>
            exact absurd hx.2
              (hmono x (hx.1 ▸ hbS) (hx.1 ▸ hkind) hsx)
      have heqports : M.fixedPortsIn S b = M.bottomPortsAt b := by
        refine Finset.eq_of_subset_of_card_le hsubports ?_
        rw [hcard, M.card_bottomPortsAt hbottom b]
      have hrmem : r ∈ M.bottomPortsAt b :=
        (M.mem_bottomPortsAt b r).mpr ⟨hratom, hrbottom⟩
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



/-! ## (MONO) as a property of a configuration -/

/-- **(MONO) of Proposition 12.2(1).**  The set `Sn \ {n}` carries no C-bottom
fixed end, and its complement carries no C-top fixed end. -/
def MonoProperty (M : RawIncidence) (st : UpState M) : Prop :=
  M.NoCBottomFixedEndIn st.remaining (st.focus \ st.anchor) ∧
    M.NoCTopFixedEndIn st.remaining (st.remaining \ (st.focus \ st.anchor))

/-- Under (MONO) every surviving atom has degree at least two: its fixed ends
all sit on one side at a C-atom, and pair off with free ends at an O-atom. -/
theorem two_le_degreeIn_of_monoProperty (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {st : UpState M}
    (hmono : M.MonoProperty st) {a : M.Atom} (ha : a ∈ st.remaining) :
    2 ≤ M.degreeIn st.remaining a := by
  classical
  have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom st.remaining a
  have hle : (M.fixedPortsIn st.remaining a).card ≤ 2 := by
    cases hkind : M.atomKind a with
    | C =>
        by_cases hD : a ∈ st.focus \ st.anchor
        · have hsub : M.fixedPortsIn st.remaining a ⊆ M.topPortsAt a := by
            intro x hx
            rw [mem_fixedPortsIn] at hx
            refine (M.mem_topPortsAt a x).mpr ⟨hx.1, ?_⟩
            cases hsx : M.portSide x with
            | top => rfl
            | bottom =>
                exact absurd hx.2
                  (hmono.1 x (hx.1 ▸ hD) (hx.1 ▸ hkind) hsx)
          calc (M.fixedPortsIn st.remaining a).card
              ≤ (M.topPortsAt a).card := Finset.card_le_card hsub
            _ = 2 := M.card_topPortsAt htop a
        · have hmemU : a ∈ st.remaining \ (st.focus \ st.anchor) :=
            Finset.mem_sdiff.mpr ⟨ha, hD⟩
          have hsub : M.fixedPortsIn st.remaining a ⊆ M.bottomPortsAt a := by
            intro x hx
            rw [mem_fixedPortsIn] at hx
            refine (M.mem_bottomPortsAt a x).mpr ⟨hx.1, ?_⟩
            cases hsx : M.portSide x with
            | bottom => rfl
            | top =>
                exact absurd hx.2
                  (hmono.2 x (hx.1 ▸ hmemU) (hx.1 ▸ hkind) hsx)
          calc (M.fixedPortsIn st.remaining a).card
              ≤ (M.bottomPortsAt a).card := Finset.card_le_card hsub
            _ = 2 := M.card_bottomPortsAt hbottom a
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

/-! ## Definition 12.1(2): choosing the next anchor -/

/-- **Proposition 12.2(1), the step of Definition 12.1(2).**  Choosing the next
anchor preserves (MONO): every strict descendant of a lowest degree-3 atom has
degree 4, hence no fixed end at all. -/
theorem monoProperty_choose (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {st : UpState M} (hfocus : st.focus = ∅) (hmono : M.MonoProperty st)
    (hdeg2 : ∀ m ∈ st.remaining, M.degreeIn st.remaining m ≠ 2) {n : M.Atom}
    (hdeg3 : ∀ a ∈ st.remaining, M.Precedes a n →
      M.degreeIn st.remaining a ≠ 3) :
    M.MonoProperty ⟨st.remaining, M.descendantsIn st.remaining n, {n}⟩ := by
  classical
  have hDempty : st.focus \ st.anchor = ∅ := by rw [hfocus]; simp
  constructor
  · intro p hmemD _ _
    rw [Finset.mem_sdiff, mem_descendantsIn, Finset.mem_singleton] at hmemD
    obtain ⟨⟨hrem, hdesc⟩, hne⟩ := hmemD
    have hprec : M.Precedes (M.portAtom p) n := by
      rcases hdesc with hEq | hprec
      · exact absurd hEq hne
      · exact hprec
    have hdeg : M.degreeIn st.remaining (M.portAtom p) = 4 := by
      have hlow := M.two_le_degreeIn_of_monoProperty hpath hacyclic hreg htop
        hbottom hmono hrem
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

/-! ## Definition 12.1(1): the degree-2 step preserves (MONO) -/

/-- **Proposition 12.2(1), the step of Definition 12.1(1).** -/
theorem monoProperty_degTwo (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {st : UpState M} (hfocus : st.focus = ∅) (hmono : M.MonoProperty st)
    {n : M.Atom} (hn : n ∈ st.remaining)
    (hdeg : M.degreeIn st.remaining n = 2) :
    M.MonoProperty ⟨st.remaining.erase n, ∅, ∅⟩ := by
  classical
  have hDempty : st.focus \ st.anchor = ∅ := by rw [hfocus]; simp
  have hall : M.NoCTopFixedEndIn st.remaining st.remaining := by
    refine hmono.2.mono ?_
    rw [hDempty]
    exact fun x hx => Finset.mem_sdiff.mpr ⟨hx, Finset.notMem_empty x⟩
  refine ⟨fun p hp => absurd hp (by simp), ?_⟩
  have hstep := M.noCTopFixedEndIn_erase_of_degreeIn_two hpath hacyclic hreg
    htop hbottom hn hdeg hall
  refine hstep.mono ?_
  simp



/-! ## Definition 12.1(3): the cutting steps preserve (MONO) -/

/-- **Proposition 12.2(1), the single cut of Definition 12.1(3).**  Cutting a
highest remaining atom of `Sn` as free preserves (MONO): it creates no C-bottom
fixed end inside `Sn \ {n}` because every ov-parent of a highest atom has
already been cut, and no C-top fixed end outside because every ov-child of an
atom of `Sn` is again in `Sn \ {n}`. -/
theorem monoProperty_cutSingle (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) {st : UpState M} (hinv : M.UpInvariant st)
    (hmono : M.MonoProperty st) {m : M.Atom}
    (hhigh : M.IsHighestIn st.focus m) :
    M.MonoProperty ⟨st.remaining.erase m, st.focus.erase m, st.anchor⟩ := by
  classical
  obtain ⟨n, hanchor, hfocusEq⟩ : ∃ n : M.Atom, st.anchor = {n} ∧
      st.focus = M.descendantsIn st.remaining n := by
    rcases hinv.anchor_spec with ⟨_, hfocus⟩ | h
    · exact absurd (hfocus ▸ hhigh.1) (Finset.notMem_empty m)
    · exact h
  constructor
  · intro p hpD hC hside hfix
    rw [Finset.mem_sdiff, Finset.mem_erase] at hpD
    obtain ⟨⟨hne, hfocusMem⟩, hnotAnchor⟩ := hpD
    have hD : M.portAtom p ∈ st.focus \ st.anchor :=
      Finset.mem_sdiff.mpr ⟨hfocusMem, hnotAnchor⟩
    have hold := hmono.1 p hD hC hside
    obtain ⟨b, hbS, hbT, hov, _, _, _⟩ :=
      M.exists_cut_ovChild_of_newlyFixed_bottom hpath
        (Finset.erase_subset m st.remaining) hC hside
        (Finset.mem_erase.mpr ⟨hne, hinv.focus_subset hfocusMem⟩) hold hfix
    have hbm : b = m := by
      by_contra hcon
      exact hbT (Finset.mem_erase.mpr ⟨hcon, hbS⟩)
    subst hbm
    exact hhigh.2 (M.portAtom p) hfocusMem
      (M.precedes_of_ovParent hpath (M.ovParent_of_ovParentIn hov))
  · intro p hpU hC hside hfix
    rw [Finset.mem_sdiff, Finset.mem_erase] at hpU
    obtain ⟨⟨hne, hrem⟩, hnotD'⟩ := hpU
    have hnotD : M.portAtom p ∉ st.focus \ st.anchor := by
      intro hD
      rw [Finset.mem_sdiff] at hD
      exact hnotD'
        (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hne, hD.1⟩, hD.2⟩)
    have hold := hmono.2 p (Finset.mem_sdiff.mpr ⟨hrem, hnotD⟩) hC hside
    obtain ⟨b, hbS, hbT, hov, _, _, _⟩ :=
      M.exists_cut_ovParent_of_newlyFixed_top hpath
        (Finset.erase_subset m st.remaining) hC hside
        (Finset.mem_erase.mpr ⟨hne, hrem⟩) hold hfix
    have hbm : b = m := by
      by_contra hcon
      exact hbT (Finset.mem_erase.mpr ⟨hcon, hbS⟩)
    subst hbm
    have hmdesc : b ∈ M.descendantsIn st.remaining n := by
      rw [← hfocusEq]; exact hhigh.1
    obtain ⟨hmemDesc, hneN⟩ := M.mem_descendantsIn_of_ovParent hpath hacyclic
      hmdesc (M.ovParent_of_ovParentIn hov) hrem
    refine hnotD (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)
    · rw [hfocusEq]; exact hmemDesc
    · rw [hanchor, Finset.mem_singleton]; exact hneN

/-- **Proposition 12.2(1), the pair cut of Definition 12.1(3).**  Cutting
`{m, m+}` or `{m, m−}` as free preserves (MONO).  Remark 8.7(ii) is what makes
the second atom harmless: it has degree 3, so all of its ov-parents share one
maximal ov-segment, and so do all of its ov-children. -/
theorem monoProperty_cutPair (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {st : UpState M} (hinv : M.UpInvariant st) (hmono : M.MonoProperty st)
    {m k : M.Atom} (hhigh : M.IsHighestIn st.focus m)
    (hk : k ∈ st.remaining) (hdegk : M.degreeIn st.remaining k = 3)
    (hov : M.OvParentIn st.remaining k m ∨ M.OvParentIn st.remaining m k) :
    M.MonoProperty
      ⟨st.remaining \ {m, k}, st.focus \ {m, k}, st.anchor⟩ := by
  classical
  obtain ⟨n, hanchor, hfocusEq⟩ : ∃ n : M.Atom, st.anchor = {n} ∧
      st.focus = M.descendantsIn st.remaining n := by
    rcases hinv.anchor_spec with ⟨_, hfocus⟩ | h
    · exact absurd (hfocus ▸ hhigh.1) (Finset.notMem_empty m)
    · exact h
  have hmdesc : m ∈ M.descendantsIn st.remaining n := by
    rw [← hfocusEq]; exact hhigh.1
  have hmrem : m ∈ st.remaining := hinv.focus_subset hhigh.1
  have hsubset : st.remaining \ {m, k} ⊆ st.remaining := Finset.sdiff_subset
  -- the second atom is above `m` only in the ov-parent case
  have hknotfocus : M.OvParentIn st.remaining k m → k ∉ st.focus := by
    intro hkm hkfocus
    exact hhigh.2 k hkfocus
      (M.precedes_of_ovParent hpath (M.ovParent_of_ovParentIn hkm))
  have hkdesc : M.OvParentIn st.remaining m k →
      k ∈ M.descendantsIn st.remaining n ∧ k ≠ n := fun hmk =>
    M.mem_descendantsIn_of_ovParent hpath hacyclic hmdesc
      (M.ovParent_of_ovParentIn hmk) hk
  constructor
  · intro p hpD hC hside hfix
    rw [Finset.mem_sdiff, Finset.mem_sdiff] at hpD
    obtain ⟨⟨hfocusMem, hnotPair⟩, hnotAnchor⟩ := hpD
    have hanem : M.portAtom p ≠ m := fun hEq => hnotPair (by simp [hEq])
    have hanek : M.portAtom p ≠ k := fun hEq => hnotPair (by simp [hEq])
    have hD : M.portAtom p ∈ st.focus \ st.anchor :=
      Finset.mem_sdiff.mpr ⟨hfocusMem, hnotAnchor⟩
    have hold := hmono.1 p hD hC hside
    have hmemT : M.portAtom p ∈ st.remaining \ {m, k} :=
      Finset.mem_sdiff.mpr ⟨hinv.focus_subset hfocusMem, hnotPair⟩
    obtain ⟨b, hbS, hbT, hovb, hintact, hbmem, hsees⟩ :=
      M.exists_cut_ovChild_of_newlyFixed_bottom hpath hsubset hC hside hmemT
        hold hfix
    have hbpair : b = m ∨ b = k := by
      by_contra hcon
      exact hbT (Finset.mem_sdiff.mpr ⟨hbS, by simp [not_or] at hcon ⊢; exact hcon⟩)
    have hfinal : M.Precedes m (M.portAtom p) := by
      rcases hbpair with rfl | rfl
      · exact M.precedes_of_ovParent hpath (M.ovParent_of_ovParentIn hovb)
      · rcases hov with hkm | hmk
        · exact Relation.TransGen.trans
            (M.precedes_of_ovParent hpath (M.ovParent_of_ovParentIn hovb))
            (M.precedes_of_ovParent hpath (M.ovParent_of_ovParentIn hkm))
        · -- both `m` and the cut atom are ov-parents of `b`
          have hkD : b ∈ st.focus \ st.anchor := by
            obtain ⟨hdesc, hneN⟩ := hkdesc hmk
            exact Finset.mem_sdiff.mpr ⟨by rw [hfocusEq]; exact hdesc,
              by rw [hanchor, Finset.mem_singleton]; exact hneN⟩
          have hCk : M.atomKind b = .C → ∀ q : M.Port, M.portAtom q = b →
              M.portSide q = .bottom → M.portForm st.remaining q ≠
                .nonemptyEnd .fixed := by
            intro hkind q hqatom hqside
            exact hmono.1 q (hqatom ▸ hkD) (hqatom ▸ hkind) hqside
          have hmmem : m ∈ M.segmentAtoms (M.portEdge p) :=
            M.mem_segmentAtoms_of_two_ovParentIn hpath hreg htop hbottom hk
              hdegk hCk rfl hside hintact hsees (Ne.symm hanek) hmk
          exact M.precedes_of_ovParent hpath
            (M.ovParent_of_seesAtom_bottom hside
              (M.seesAtom_of_cAtom_bottom hpath hside hC hmmem
                (Ne.symm hanem)))
    exact hhigh.2 (M.portAtom p) hfocusMem hfinal
  · intro p hpU hC hside hfix
    rw [Finset.mem_sdiff, Finset.mem_sdiff] at hpU
    obtain ⟨⟨hrem, hnotPair⟩, hnotD'⟩ := hpU
    have hanem : M.portAtom p ≠ m := fun hEq => hnotPair (by simp [hEq])
    have hanek : M.portAtom p ≠ k := fun hEq => hnotPair (by simp [hEq])
    have hnotD : M.portAtom p ∉ st.focus \ st.anchor := by
      intro hD
      rw [Finset.mem_sdiff] at hD
      exact hnotD' (Finset.mem_sdiff.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hD.1, hnotPair⟩, hD.2⟩)
    have hold := hmono.2 p (Finset.mem_sdiff.mpr ⟨hrem, hnotD⟩) hC hside
    have hmemT : M.portAtom p ∈ st.remaining \ {m, k} :=
      Finset.mem_sdiff.mpr ⟨hrem, hnotPair⟩
    obtain ⟨b, hbS, hbT, hovb, hintact, hbmem, hsees⟩ :=
      M.exists_cut_ovParent_of_newlyFixed_top hpath hsubset hC hside hmemT
        hold hfix
    have hbpair : b = m ∨ b = k := by
      by_contra hcon
      exact hbT (Finset.mem_sdiff.mpr ⟨hbS, by simp [not_or] at hcon ⊢; exact hcon⟩)
    have hfinal : M.Precedes (M.portAtom p) m := by
      rcases hbpair with rfl | rfl
      · exact M.precedes_of_ovParent hpath (M.ovParent_of_ovParentIn hovb)
      · rcases hov with hkm | hmk
        · -- the cut partner is an ov-parent of `m`; both `m` and `a` are its
          -- ov-children, so they share one maximal ov-segment
          have hkU : b ∈ st.remaining \ (st.focus \ st.anchor) :=
            Finset.mem_sdiff.mpr ⟨hk, fun hmem =>
              hknotfocus hkm (Finset.mem_sdiff.mp hmem).1⟩
          have hCk : M.atomKind b = .C → ∀ q : M.Port, M.portAtom q = b →
              M.portSide q = .top → M.portForm st.remaining q ≠
                .nonemptyEnd .fixed := by
            intro hkind q hqatom hqside
            exact hmono.2 q (hqatom ▸ hkU) (hqatom ▸ hkind) hqside
          have hmmem : m ∈ M.segmentAtoms (M.portEdge p) :=
            M.mem_segmentAtoms_of_two_ovChildIn hpath hreg htop hbottom hk
              hdegk hCk rfl hside hintact hsees (Ne.symm hanek) hkm
          exact M.precedes_of_ovParent hpath
            (M.ovParent_of_seesAtom_top hside
              (M.seesAtom_of_cAtom_top hpath hside hC hmmem (Ne.symm hanem)))
        · exact Relation.TransGen.trans
            (M.precedes_of_ovParent hpath (M.ovParent_of_ovParentIn hmk))
            (M.precedes_of_ovParent hpath (M.ovParent_of_ovParentIn hovb))
    obtain ⟨hmemDesc, hneN⟩ :=
      M.mem_descendantsIn_of_precedes hacyclic hmdesc hfinal hrem
    refine hnotD (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)
    · rw [hfocusEq]; exact hmemDesc
    · rw [hanchor, Finset.mem_singleton]; exact hneN



/-! ## (MONO) holds throughout any execution of UP -/

/-- **Proposition 12.2(1), (MONO).**  Every legal step of UP preserves the
monotonicity property. -/
theorem monoProperty_step (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {st : UpState M} {A : Finset M.Atom} {st' : UpState M}
    (hstep : M.UpStep st A st') (hinv : M.UpInvariant st)
    (hmono : M.MonoProperty st) : M.MonoProperty st' := by
  cases hstep with
  | @degTwo n hfocus hn hdeg =>
      exact M.monoProperty_degTwo hpath hacyclic hreg htop hbottom hfocus hmono
        hn hdeg
  | @chooseDegThree n hfocus hdeg2 hlow =>
      refine M.monoProperty_choose hpath hacyclic hreg htop hbottom hfocus hmono
        hdeg2 ?_
      intro a ha hprec hdeg3
      exact hlow.2 a (Finset.mem_filter.mpr ⟨ha, hdeg3⟩) hprec
  | @chooseAny n hfocus hdeg2 hdeg3 hlow =>
      exact M.monoProperty_choose hpath hacyclic hreg htop hbottom hfocus hmono
        hdeg2 (fun a ha _ => hdeg3 a ha)
  | @cutSingle m hhigh _ =>
      exact M.monoProperty_cutSingle hpath hacyclic hinv hmono hhigh
  | @cutPair m k hhigh _ hk _ hdegk hov =>
      exact M.monoProperty_cutPair hpath hacyclic hreg htop hbottom hinv hmono
        hhigh hk hdegk hov

/-- (MONO) and the structural invariant are preserved along any execution. -/
theorem monoProperty_upReaches (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {st st' : UpState M}
    (hreach : M.UpReaches st st') (hinv : M.UpInvariant st)
    (hmono : M.MonoProperty st) :
    M.UpInvariant st' ∧ M.MonoProperty st' := by
  induction hreach with
  | refl => exact ⟨hinv, hmono⟩
  | tail _ hstep ih =>
      obtain ⟨hinv', hmono'⟩ := ih
      obtain ⟨A, hA⟩ := hstep
      exact ⟨hA.upInvariant hinv',
        M.monoProperty_step hpath hacyclic hreg htop hbottom hA hinv' hmono'⟩

/-- The hypothesis of Definition 12.1 on the input molecule: no C-atom carries a
top fixed end. -/
def NoCTopFixedEnd (M : RawIncidence) : Prop :=
  ∀ p : M.Port, M.atomKind (M.portAtom p) = .C → M.portSide p = .top →
    M.edgeForm (M.portEdge p) ≠ .nonemptyEnd .fixed

/-- The initial configuration of an admissible input satisfies (MONO). -/
theorem monoProperty_initialUpState (M : RawIncidence)
    (h : M.NoCTopFixedEnd) : M.MonoProperty (M.initialUpState) := by
  classical
  constructor
  · intro p hp
    simp only [initialUpState, Finset.empty_sdiff] at hp
    exact absurd hp (Finset.notMem_empty _)
  · intro p _ hC hside
    show M.portForm Finset.univ p ≠ _
    rw [M.portForm_univ p]
    exact h p hC hside

/-- **Proposition 12.2(1), (MONO), for an execution on the whole molecule.** -/
theorem monoProperty_of_upReaches_initial (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h : M.NoCTopFixedEnd)
    {fin : UpState M} (hreach : M.UpReaches (M.initialUpState) fin) :
    M.MonoProperty fin :=
  (M.monoProperty_upReaches hpath hacyclic hreg htop hbottom hreach
    ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
      fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩
    (M.monoProperty_initialUpState h)).2


end RawIncidence

end Boltzmann.Molecule
