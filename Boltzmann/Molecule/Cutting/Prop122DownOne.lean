module

public import Boltzmann.Molecule.Cutting.Prop122
public import Boltzmann.Molecule.Cutting.MonoDown

/-!
# Proposition 12.2(1) for the dual algorithm DOWN

Locked source: arXiv:2408.07818v3, Definition 12.1, printed page 127:

> "We also define the dual algorithm DOWN, by reversing the notions of
> parent/child, lowest/highest, top/bottom etc. It applies to any molecule
> that has no C-bottom fixed end."

Locked source: arXiv:2408.07818v3, Proposition 12.2, printed page 127:

> "Then after applying algorithm UP to `M` (and same for DOWN):
>     (1) We have the following monotonicity property (MONO) ...  In
>         particular, the molecule `M` is cut into elementary molecules, and
>         `#{33B} = #{44} = 0`."

Locked source: arXiv:2408.07818v3, proof of Proposition 12.2(1), printed page
128:

> "Now, note that by construction, any atom in `M` is either cut by itself, or
> belongs to a `{33}` molecule.  By (MONO), all the single-atom molecules we
> cut must have deg at least 2, and those of deg 2 must have two fixed ends
> either both being top or both being bottom (or non-serial for O-atoms, due
> to regularity).  Similarly, all the `{33}` molecules `{m, m+}` and `{m, m−}`
> cut in Definition 12.1 (3) must be `{33A}`, because at the time it is cut,
> (MONO) implies that the `m+ ∉ Sn` must be an ov-parent of `m` with no C-top
> fixed end, and `m− ∈ Sn\{n}` must be an ov-child of `m` with no C-bottom
> fixed end (in particular, if we cut `m` as free from `{m, m±}`, then `{m±}`
> will become an elementary `{2}` molecule).  This proves that all molecules we
> cut are elementary, and `#{33B} = #{44} = 0`."

`Boltzmann.Molecule.Cutting.Prop122` proves this clause for UP.  This module is
its mirror image for the algorithm DOWN of `Boltzmann.Molecule.Cutting.Down`,
obtained by the substitution of Definition 12.1: ancestors for descendants,
lowest for highest, ov-child for ov-parent, bottom for top, so that the dual
set `Sn \ {n}` carries no C-top fixed end and its complement carries no
C-bottom fixed end, which is exactly `MonoDownProperty` of
`Boltzmann.Molecule.Cutting.MonoDown`.

Everything that does not mention the orientation is reused verbatim from
`Boltzmann.Molecule.Cutting.PieceShape`: `pieceDegree_eq_degreeIn`,
`fixedPiecePortsAt_eq`, `pieceIsTwoAt_of_degreeIn_two`,
`piecePortForm_eq_bond_of_seesAtom` and
`exists_mem_newlyFixedPortsAt_of_live`, together with the cardinality lemmas of
`Boltzmann.Molecule.Cutting.Prop122`, which separate the elementary shapes and
are themselves orientation-free.  Only the two order-sensitive steps, the shape
of a single-atom cut and the shape of a pair cut, are redone here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## Proposition 12.2(1) for DOWN: the shape of a single-atom cut -/

/-- **Proposition 12.2(1) for DOWN.**  Under (MONO) for DOWN a single-atom cut
is a `{2}`, `{3}` or `{4}` molecule.  This is the dual of
`pieceShape_singleton`: a surviving atom of the dual set `Sn \ {n}` carries no
C-top fixed end, so its fixed ends are all bottom, and every other surviving
atom carries no C-bottom fixed end, so its fixed ends are all top. -/
theorem d122a_downPieceShape_singleton (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {st : DownState M}
    (hmono : M.MonoDownProperty st) {n : M.Atom} (hn : n ∈ st.remaining) :
    M.PieceIsTwo st.remaining {n} ∨ M.PieceIsThree st.remaining {n} ∨
      M.PieceIsFour st.remaining {n} := by
  classical
  have hlow := M.two_le_degreeIn_of_monoDownProperty hpath hacyclic hreg htop
    hbottom hmono hn
  have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom st.remaining n
  rcases Nat.lt_or_ge (M.degreeIn st.remaining n) 3 with h3 | h3
  · have hdeg : M.degreeIn st.remaining n = 2 := by omega
    left
    refine ⟨n, rfl, M.pieceIsTwoAt_of_degreeIn_two hpath hacyclic hreg hn hdeg
      ?_⟩
    intro hC
    by_cases hD : n ∈ st.focus \ st.anchor
    · refine ⟨.bottom, fun p hp hfix => ?_⟩
      cases hs : M.portSide p with
      | bottom => rfl
      | top =>
          exact absurd hfix (hmono.1 p (hp ▸ hD) (hp ▸ hC) hs)
    · refine ⟨.top, fun p hp hfix => ?_⟩
      cases hs : M.portSide p with
      | top => rfl
      | bottom =>
          exact absurd hfix
            (hmono.2 p (hp ▸ Finset.mem_sdiff.mpr ⟨hn, hD⟩) (hp ▸ hC) hs)
  · rcases Nat.lt_or_ge (M.degreeIn st.remaining n) 4 with h4 | h4
    · have hdeg : M.degreeIn st.remaining n = 3 := by omega
      exact Or.inr (Or.inl
        (M.pieceIsThree_of_degreeIn_eq_three hpath hreg hdeg))
    · have hdeg : M.degreeIn st.remaining n = 4 := by omega
      exact Or.inr (Or.inr (M.pieceIsFour_of_degreeIn_eq_four hpath hreg hdeg))

/-! ## Proposition 12.2(1) for DOWN: the shape of a pair cut -/

/-- **Proposition 12.2(1) for DOWN.**  Every pair cut of Definition 12.1(3),
dualised, produces a `{33A}` molecule: both atoms have degree 3 and are joined
by a bond, and cutting the lowest of the two as free turns the other into a
`{2}` molecule, because (MONO) for DOWN puts its fixed end on the side that
faces the atom just cut.  This is the dual of `pieceShape_pair`: an ov-parent
of the lowest remaining atom `m` of the dual set `Sn` lies in `Sn \ {n}`, hence
has no C-top fixed end, while an ov-child of `m` has already left `Sn`, hence
has no C-bottom fixed end. -/
theorem d122a_downPieceShape_pair (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (h104 : M.NoTwoOvSegments) {st : DownState M}
    (hinv : M.DownInvariant st) (hmono : M.MonoDownProperty st)
    {m k : M.Atom} (hlow : M.IsLowestIn st.focus m)
    (hdegm : M.degreeIn st.remaining m = 3) (hk : k ∈ st.remaining)
    (hkm : k ≠ m) (hdegk : M.degreeIn st.remaining k = 3)
    (hov : M.OvParentIn st.remaining k m ∨ M.OvParentIn st.remaining m k) :
    M.PieceIsThirtyThreeA st.remaining {m, k} := by
  classical
  obtain ⟨n, hanchor, hfocusEq⟩ : ∃ n : M.Atom, st.anchor = {n} ∧
      st.focus = M.ancestorsIn st.remaining n := by
    rcases hinv.anchor_spec with ⟨_, hfocus⟩ | h
    · exact absurd (hfocus ▸ hlow.1) (Finset.notMem_empty m)
    · exact h
  have hmanc : m ∈ M.ancestorsIn st.remaining n := by
    rw [← hfocusEq]; exact hlow.1
  have hmmem : m ∈ ({m, k} : Finset M.Atom) := by simp
  have hkmem : k ∈ ({m, k} : Finset M.Atom) := by simp
  -- the port of `k` that faces `m`, and the port of `m` that faces `k`
  obtain ⟨q, hqatom, hqintact, hqne, hqsees, p, hpatom, hpsame, hpsees,
      hkside⟩ :
      ∃ q : M.Port, M.portAtom q = k ∧
        M.SegmentIntact st.remaining (M.portEdge q) ∧ m ≠ k ∧
        M.SeesAtom q m ∧
        ∃ p : M.Port, M.portAtom p = m ∧
          M.SameMaximalOvSegment (M.portEdge q) (M.portEdge p) ∧
          M.SeesAtom p k ∧
          (M.atomKind k = .C →
            ∀ z : M.Port, M.portAtom z = k →
              M.portForm st.remaining z = .nonemptyEnd .fixed →
                M.portSide z = M.portSide q) := by
    rcases hov with hkm' | hmk'
    · have hkmcopy := hkm'
      obtain ⟨q, hqatom, hqside, hqintact, hqne, hqsees⟩ := hkm'
      obtain ⟨p, hpatom, _, hpsame, hpsees⟩ :=
        M.exists_top_port_of_seesAtom_bottom hqside hqsees
      refine ⟨q, hqatom, hqintact, hqne, hqsees, p, hpatom, hpsame,
        by rw [← hqatom]; exact hpsees, ?_⟩
      intro hC z hzatom hzfix
      have hkD : k ∈ st.focus \ st.anchor := by
        obtain ⟨hanc, hneN⟩ := M.mem_ancestorsIn_of_ovParent hpath hacyclic
          hmanc (M.ovParent_of_ovParentIn hkmcopy) hk
        exact Finset.mem_sdiff.mpr ⟨by rw [hfocusEq]; exact hanc,
          by rw [hanchor, Finset.mem_singleton]; exact hneN⟩
      rw [hqside]
      cases hs : M.portSide z with
      | bottom => rfl
      | top => exact absurd hzfix (hmono.1 z (hzatom ▸ hkD) (hzatom ▸ hC) hs)
    · have hmkcopy := hmk'
      obtain ⟨p, hpatom, hpside, hpintact, hpne, hpsees⟩ := hmk'
      obtain ⟨q, hqatom, hqside, hqsame, hqsees⟩ :=
        M.exists_top_port_of_seesAtom_bottom hpside hpsees
      refine ⟨q, hqatom,
        (M.segmentIntact_congr st.remaining hqsame).mp hpintact,
        Ne.symm hpne, by rw [← hpatom]; exact hqsees, p, hpatom,
        M.sameMaximalOvSegment_symm hqsame, hpsees, ?_⟩
      intro hC z hzatom hzfix
      have hknotfocus : k ∉ st.focus := fun hkfocus =>
        hlow.2 k hkfocus (M.precedes_of_ovParent hpath
          (M.ovParent_of_ovParentIn hmkcopy))
      have hkU : k ∈ st.remaining \ (st.focus \ st.anchor) :=
        Finset.mem_sdiff.mpr ⟨hk, fun hmem =>
          hknotfocus (Finset.mem_sdiff.mp hmem).1⟩
      rw [hqside]
      cases hs : M.portSide z with
      | top => rfl
      | bottom =>
          exact absurd hzfix (hmono.2 z (hzatom ▸ hkU) (hzatom ▸ hC) hs)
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
  obtain ⟨r, _, hrmem, _, hrC⟩ :=
    M.exists_mem_newlyFixedPortsAt_of_live hpath hreg
      (T := st.remaining.erase m) hqatom hqintact
      (M.mem_segmentAtoms_of_seesAtom hqsees) (by exact hqne) (by simp)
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

/-! ## Proposition 12.2(1) for DOWN, one step -/

/-- **Proposition 12.2(1) for DOWN.**  Every nonempty subset that a legal step
of DOWN cuts as free is a `{2}`, a `{3}`, a `{4}` or a `{33A}` molecule.  This
is the dual of `upStep_pieceShape`. -/
theorem d122a_downStep_pieceShape (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    {st : DownState M} {A : Finset M.Atom} {st' : DownState M}
    (hstep : M.DownStep st A st') (hinv : M.DownInvariant st)
    (hmono : M.MonoDownProperty st) (hA : A.Nonempty) :
    M.PieceIsTwo st.remaining A ∨ M.PieceIsThree st.remaining A ∨
      M.PieceIsFour st.remaining A ∨ M.PieceIsThirtyThreeA st.remaining A := by
  classical
  cases hstep with
  | @degTwo n _ hn _ =>
      rcases M.d122a_downPieceShape_singleton hpath hacyclic hreg htop hbottom
        hmono hn with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
  | chooseDegThree _ _ _ => exact absurd hA (by simp)
  | chooseAny _ _ _ _ => exact absurd hA (by simp)
  | @cutSingle m hlow _ =>
      rcases M.d122a_downPieceShape_singleton hpath hacyclic hreg htop hbottom
        hmono (hinv.focus_subset hlow.1) with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
  | @cutPair m k hlow hdegm hk hkm hdegk hov =>
      exact Or.inr (Or.inr (Or.inr
        (M.d122a_downPieceShape_pair hpath hacyclic hreg h104 hinv hmono hlow
          hdegm hk hkm hdegk hov)))

/-- **Proposition 12.2(1) for DOWN.**  Every piece cut by DOWN is elementary.
This is the dual of `upStep_pieceIsElementary`. -/
theorem d122a_downStep_pieceIsElementary (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    {st : DownState M} {A : Finset M.Atom} {st' : DownState M}
    (hstep : M.DownStep st A st') (hinv : M.DownInvariant st)
    (hmono : M.MonoDownProperty st) (hA : A.Nonempty) :
    M.PieceIsElementary st.remaining A := by
  rcases M.d122a_downStep_pieceShape hpath hacyclic hreg htop hbottom h104
    hstep hinv hmono hA with h | h | h | h
  · exact M.pieceIsElementary_of_pieceIsTwo h
  · exact M.pieceIsElementary_of_pieceIsThree h
  · exact M.pieceIsElementary_of_pieceIsFour h
  · exact M.pieceIsElementary_of_pieceIsThirtyThreeA h

/-- **Proposition 12.2(1) for DOWN: `#{44} = 0`.**  No piece cut by DOWN is a
`{44}` molecule.  This is the dual of `upStep_not_pieceIsFortyFour`. -/
theorem d122a_downStep_not_pieceIsFortyFour (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    {st : DownState M} {A : Finset M.Atom} {st' : DownState M}
    (hstep : M.DownStep st A st') (hinv : M.DownInvariant st)
    (hmono : M.MonoDownProperty st) (hA : A.Nonempty) :
    ¬ M.PieceIsFortyFour st.remaining A := by
  intro h44
  have hcard := M.card_eq_two_of_pieceIsFortyFour h44
  rcases M.d122a_downStep_pieceShape hpath hacyclic hreg htop hbottom h104
    hstep hinv hmono hA with h | h | h | h
  · rw [M.card_eq_one_of_pieceIsTwo h] at hcard; omega
  · rw [M.card_eq_one_of_pieceIsThree h] at hcard; omega
  · rw [M.card_eq_one_of_pieceIsFour h] at hcard; omega
  · obtain ⟨x, y, hne, hA', _⟩ := h.1
    have h3 := M.pieceDegree_eq_three_of_pieceIsThirtyThree h.1 x
      (by rw [hA']; simp)
    have h4 := M.pieceDegree_eq_four_of_pieceIsFortyFour h44 x
      (by rw [hA']; simp)
    exact absurd hne (by omega)

/-- **Proposition 12.2(1) for DOWN: `#{33B} = 0`.**  No piece cut by DOWN is a
`{33B}` molecule.  This is the dual of `upStep_not_pieceIsThirtyThreeB`, and it
applies in particular to the pair cut `cutPair` of Definition 12.1(3). -/
theorem d122a_downStep_not_pieceIsThirtyThreeB (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    {st : DownState M} {A : Finset M.Atom} {st' : DownState M}
    (hstep : M.DownStep st A st') (hinv : M.DownInvariant st)
    (hmono : M.MonoDownProperty st) (hA : A.Nonempty) :
    ¬ M.PieceIsThirtyThreeB st.remaining A := by
  intro h33b
  have hcard := M.card_eq_two_of_pieceIsThirtyThree h33b.1
  rcases M.d122a_downStep_pieceShape hpath hacyclic hreg htop hbottom h104
    hstep hinv hmono hA with h | h | h | h
  · rw [M.card_eq_one_of_pieceIsTwo h] at hcard; omega
  · rw [M.card_eq_one_of_pieceIsThree h] at hcard; omega
  · rw [M.card_eq_one_of_pieceIsFour h] at hcard; omega
  · exact h33b.2 h

/-- **Proposition 12.2(1) for DOWN, in the form a consumer needs.**  A two-atom
piece cut by DOWN is a `{33A}` molecule, never a `{33B}` one. -/
theorem d122a_downStep_pieceIsThirtyThreeA (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    {st : DownState M} {A : Finset M.Atom} {st' : DownState M}
    (hstep : M.DownStep st A st') (hinv : M.DownInvariant st)
    (hmono : M.MonoDownProperty st)
    (h33 : M.PieceIsThirtyThree st.remaining A) :
    M.PieceIsThirtyThreeA st.remaining A := by
  have hcard := M.card_eq_two_of_pieceIsThirtyThree h33
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  rcases M.d122a_downStep_pieceShape hpath hacyclic hreg htop hbottom h104
    hstep hinv hmono hA with h | h | h | h
  · rw [M.card_eq_one_of_pieceIsTwo h] at hcard; omega
  · rw [M.card_eq_one_of_pieceIsThree h] at hcard; omega
  · rw [M.card_eq_one_of_pieceIsFour h] at hcard; omega
  · exact h

/-! ## Proposition 12.2(1) for DOWN, over a whole execution -/

/-- A step occurs in an execution of DOWN when the execution factors through
it.  This is the dual of `StepOccursIn`, phrased with the reachability relation
`DownReaches` of `Boltzmann.Molecule.Cutting.Down`. -/
def d122a_DownStepOccursIn (M : RawIncidence) (st fin st₀ : DownState M)
    (A : Finset M.Atom) (st₀' : DownState M) : Prop :=
  M.DownReaches st st₀ ∧ M.DownStep st₀ A st₀' ∧ M.DownReaches st₀' fin

/-- **Proposition 12.2(1) for DOWN, at any step of any execution.**  On a
molecule with no C-bottom fixed end, every nonempty piece that DOWN cuts is a
`{2}`, `{3}`, `{4}` or `{33A}` molecule; in particular it is elementary and it
is neither a `{44}` nor a `{33B}` molecule. -/
theorem d122a_downRun_pieceShape (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hcBottom : M.NoCBottomFixedEnd) {fin st₀ st₀' : DownState M}
    {A : Finset M.Atom}
    (hocc : M.d122a_DownStepOccursIn (M.initialDownState) fin st₀ A st₀')
    (hA : A.Nonempty) :
    (M.PieceIsTwo st₀.remaining A ∨ M.PieceIsThree st₀.remaining A ∨
        M.PieceIsFour st₀.remaining A ∨
        M.PieceIsThirtyThreeA st₀.remaining A) ∧
      M.PieceIsElementary st₀.remaining A ∧
      ¬ M.PieceIsFortyFour st₀.remaining A ∧
      ¬ M.PieceIsThirtyThreeB st₀.remaining A := by
  obtain ⟨hbefore, hstep, _⟩ := hocc
  obtain ⟨hinv₀, hmono₀⟩ := M.monoDownProperty_downReaches hpath hacyclic hreg
    htop hbottom hbefore
    ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
      fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩
    (M.monoDownProperty_initialDownState hcBottom)
  exact ⟨M.d122a_downStep_pieceShape hpath hacyclic hreg htop hbottom h104
      hstep hinv₀ hmono₀ hA,
    M.d122a_downStep_pieceIsElementary hpath hacyclic hreg htop hbottom h104
      hstep hinv₀ hmono₀ hA,
    M.d122a_downStep_not_pieceIsFortyFour hpath hacyclic hreg htop hbottom h104
      hstep hinv₀ hmono₀ hA,
    M.d122a_downStep_not_pieceIsThirtyThreeB hpath hacyclic hreg htop hbottom
      h104 hstep hinv₀ hmono₀ hA⟩

/-- **Proposition 12.2(1) for DOWN, bundled.**  On a molecule with no C-bottom
fixed end, DOWN has a complete execution, and every nonempty piece it cuts is a
`{2}`, `{3}`, `{4}` or `{33A}` molecule: the molecule is cut into elementary
molecules, with `#{33B} = #{44} = 0`.  This is the dual of the clause (1) part
of `proposition122`, and it completes `proposition122Down`, which carries
clauses (2) and (3). -/
theorem d122a_proposition122Down_one (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hcBottom : M.NoCBottomFixedEnd) :
    ∃ fin : DownState M, M.DownReaches (M.initialDownState) fin ∧
      fin.remaining = ∅ ∧
      ∀ (st₀ : DownState M) (A : Finset M.Atom) (st₀' : DownState M),
        M.d122a_DownStepOccursIn (M.initialDownState) fin st₀ A st₀' →
        A.Nonempty →
        (M.PieceIsTwo st₀.remaining A ∨ M.PieceIsThree st₀.remaining A ∨
            M.PieceIsFour st₀.remaining A ∨
            M.PieceIsThirtyThreeA st₀.remaining A) ∧
          M.PieceIsElementary st₀.remaining A ∧
          ¬ M.PieceIsFortyFour st₀.remaining A ∧
          ¬ M.PieceIsThirtyThreeB st₀.remaining A := by
  obtain ⟨fin, hreach, hfin⟩ := M.exists_terminal_downRun_initial hacyclic
  refine ⟨fin, hreach, hfin, fun st₀ A st₀' hocc hA => ?_⟩
  exact M.d122a_downRun_pieceShape hpath hacyclic hreg htop hbottom h104
    hcBottom hocc hA

end RawIncidence

end Boltzmann.Molecule
