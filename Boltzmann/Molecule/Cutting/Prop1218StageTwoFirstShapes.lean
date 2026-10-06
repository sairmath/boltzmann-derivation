module

public import Boltzmann.Molecule.Cutting.Prop1217
public import Boltzmann.Molecule.Cutting.Prop122DownOne

/-!
# A lower first cut in the actual whole state

At a degree-three lower anchor, the cut takes a degree-three lower ov-neighbour
when one exists, and otherwise takes the anchor alone.  The neighbour need not
belong to the selected region.  All degrees, bonds, and piece forms below are
read in the same whole state `U.state`.

For a pair, its parent can be removed first in the defining test for `{33A}`.
The child then has degree two and its C-fixed ends are all top.  This proof
uses the lower no-bottom condition directly; it does not assert a DOWN step
or an ambient-order focus invariant.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- The pair search is scoped to the lower layer, with whole-state degree. -/
def proposition1218StageTwoHasThreeNeighbour (M : RawIncidence)
    (U : M.proposition1217UD) (n : M.Atom) : Prop :=
  ∃ k ∈ U.lower, k ≠ n ∧ M.degreeIn U.state k = 3 ∧
    (M.OvParentIn U.state k n ∨ M.OvParentIn U.state n k)

/-- The actual first-cut branch, allowing a partner outside the selected
region but requiring it to lie in the current lower layer. -/
inductive proposition1218StageTwoFirstCut (M : RawIncidence)
    (U : M.proposition1217UD) (n : M.Atom) : Finset M.Atom → Prop
  | singleton (noNeighbour : ¬ M.proposition1218StageTwoHasThreeNeighbour U n) :
      proposition1218StageTwoFirstCut M U n {n}
  | pair {k : M.Atom} (hk : k ∈ U.lower) (hne : k ≠ n)
      (hdegk : M.degreeIn U.state k = 3)
      (hov : M.OvParentIn U.state k n ∨ M.OvParentIn U.state n k) :
      proposition1218StageTwoFirstCut M U n {n, k}

theorem p1218_firstCut_exists (U : M.proposition1217UD) (n : M.Atom) :
    ∃ B, M.proposition1218StageTwoFirstCut U n B := by
  classical
  by_cases h : M.proposition1218StageTwoHasThreeNeighbour U n
  · obtain ⟨k, hk, hne, hdegk, hov⟩ := h
    exact ⟨{n, k}, .pair hk hne hdegk hov⟩
  · exact ⟨{n}, .singleton h⟩

theorem p1218_firstCut_subset_lower {U : M.proposition1217UD}
    {n : M.Atom} {B : Finset M.Atom}
    (cut : M.proposition1218StageTwoFirstCut U n B) (hn : n ∈ U.lower) :
    B ⊆ U.lower := by
  classical
  cases cut with
  | singleton _ => exact Finset.singleton_subset_iff.mpr hn
  | pair hk _ _ _ =>
      exact Finset.insert_subset_iff.mpr
        ⟨hn, Finset.singleton_subset_iff.mpr hk⟩

theorem p1218_firstCut_anchor_mem {U : M.proposition1217UD}
    {n : M.Atom} {B : Finset M.Atom}
    (cut : M.proposition1218StageTwoFirstCut U n B) : n ∈ B := by
  classical
  cases cut <;> simp

theorem p1218_firstCut_nonempty {U : M.proposition1217UD}
    {n : M.Atom} {B : Finset M.Atom}
    (cut : M.proposition1218StageTwoFirstCut U n B) : B.Nonempty :=
  ⟨n, p1218_firstCut_anchor_mem cut⟩

theorem p1218_firstCut_card_eq_two_iff {U : M.proposition1217UD}
    {n : M.Atom} {B : Finset M.Atom}
    (cut : M.proposition1218StageTwoFirstCut U n B) :
    B.card = 2 ↔ M.proposition1218StageTwoHasThreeNeighbour U n := by
  classical
  cases cut with
  | singleton noNeighbour => simp [noNeighbour]
  | @pair k hk hne hdegk hov =>
      have hasNeighbour : M.proposition1218StageTwoHasThreeNeighbour U n :=
        ⟨k, hk, hne, hdegk, hov⟩
      simp [Finset.card_pair hne.symm, hasNeighbour]

/-- A parent-child pair of degree-three atoms is `{33A}` when the child
lies in a no-C-bottom carrier.  The carrier is only used for that local
condition; the piece is formed in the displayed whole state. -/
theorem p1218_pieceIsThirtyThreeA_of_lower_ovParent
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (hNoTwo : M.NoTwoOvSegments)
    {S L : Finset M.Atom} (noBottom : M.NoCBottomFixedEndIn S L)
    {m k : M.Atom} (hkL : k ∈ L)
    (hdegm : M.degreeIn S m = 3) (hdegk : M.degreeIn S k = 3)
    (hov : M.OvParentIn S m k) : M.PieceIsThirtyThreeA S {m, k} := by
  classical
  have hk : k ∈ S := (M.mem_of_ovParentIn hov).2
  obtain ⟨p, hpatom, hpside, hpintact, hkm, hpsees⟩ := hov
  obtain ⟨q, hqatom, hqside, hqsame, hqsees⟩ :=
    M.exists_top_port_of_seesAtom_bottom hpside hpsees
  have hqintact : M.SegmentIntact S (M.portEdge q) :=
    (M.segmentIntact_congr S hqsame).mp hpintact
  have hqsees' : M.SeesAtom q m := by rw [← hpatom]; exact hqsees
  have hmmem : m ∈ ({m, k} : Finset M.Atom) := by simp
  have hkmem : k ∈ ({m, k} : Finset M.Atom) := by simp
  have hbond : M.PieceBondBetween S {m, k} m k := by
    refine ⟨p, q, hpatom, hqatom, ?_, ?_, hpsees, hqsees'⟩
    · exact M.piecePortForm_eq_bond_of_seesAtom hpath hpintact hkmem
        (by rw [hpatom]; exact hkm) hpsees
    · exact M.piecePortForm_eq_bond_of_seesAtom hpath hqintact hmmem
        (by rw [hqatom]; exact hkm.symm) hqsees'
  have hthirty : M.PieceIsThirtyThree S {m, k} := by
    refine ⟨m, k, hkm.symm, rfl, hbond, ?_, ?_⟩
    · rw [M.pieceDegree_eq_degreeIn hpath hreg hmmem]; exact hdegm
    · rw [M.pieceDegree_eq_degreeIn hpath hreg hkmem]; exact hdegk
  refine ⟨hthirty, m, k, hkm.symm, rfl, ?_⟩
  have hkerase : k ∈ S.erase m := Finset.mem_erase.mpr ⟨hkm, hk⟩
  obtain ⟨r, _, hrmem, _, hrC⟩ :=
    M.exists_mem_newlyFixedPortsAt_of_live hpath hreg (T := S.erase m)
      hqatom hqintact (M.mem_segmentAtoms_of_seesAtom hqsees')
      hkm.symm (by simp)
  have hcard : (M.newlyFixedPortsAt S (S.erase m) k).card ≤ 1 :=
    M.card_newlyFixedPortsAt_erase_le_one hpath hacyclic hNoTwo hkm
  have hlaw := M.degreeIn_add_card_newlyFixedPortsAt hpath hreg
    (Finset.erase_subset m S) hkerase
  have hpos : 1 ≤ (M.newlyFixedPortsAt S (S.erase m) k).card :=
    Finset.card_pos.mpr ⟨r, hrmem⟩
  have hdeg2 : M.degreeIn (S.erase m) k = 2 := by omega
  refine M.pieceIsTwoAt_of_degreeIn_two hpath hacyclic hreg hkerase hdeg2 ?_
  intro hC
  refine ⟨M.portSide q, fun z hzatom hzfix => ?_⟩
  by_cases hold : M.portForm S z = .nonemptyEnd .fixed
  · rw [hqside]
    cases hs : M.portSide z with
    | top => rfl
    | bottom =>
        exact absurd hold (noBottom z (hzatom ▸ hkL) (hzatom ▸ hC) hs)
  · have hzmem : z ∈ M.newlyFixedPortsAt S (S.erase m) k :=
      (M.mem_newlyFixedPortsAt _ _ _ _).mpr ⟨hzatom, hold, hzfix⟩
    have hzr : z = r := Finset.card_le_one.mp hcard z hzmem r hrmem
    rw [hzr, hrC hC]

/-- Either branch has its elementary shape in the original whole state. -/
theorem p1218_firstCut_pieceShape
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (hNoTwo : M.NoTwoOvSegments)
    {U : M.proposition1217UD} (noBottom : M.NoCBottomFixedEndIn U.state U.lower)
    {n : M.Atom} (hn : n ∈ U.lower) (hdegn : M.degreeIn U.state n = 3)
    {B : Finset M.Atom} (cut : M.proposition1218StageTwoFirstCut U n B) :
    M.PieceIsThree U.state B ∨ M.PieceIsThirtyThreeA U.state B := by
  classical
  cases cut with
  | singleton _ => exact Or.inl (M.pieceIsThree_of_degreeIn_eq_three hpath hreg hdegn)
  | @pair k hk _ hdegk hov =>
      right
      rcases hov with hov | hov
      · have shape := p1218_pieceIsThirtyThreeA_of_lower_ovParent
          hpath hacyclic hreg hNoTwo noBottom hn hdegk hdegn hov
        simpa only [Finset.pair_comm] using shape
      · exact p1218_pieceIsThirtyThreeA_of_lower_ovParent
          hpath hacyclic hreg hNoTwo noBottom hk hdegn hdegk hov

theorem p1218_firstCut_elementary
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (hNoTwo : M.NoTwoOvSegments)
    {U : M.proposition1217UD} (noBottom : M.NoCBottomFixedEndIn U.state U.lower)
    {n : M.Atom} (hn : n ∈ U.lower) (hdegn : M.degreeIn U.state n = 3)
    {B : Finset M.Atom} (cut : M.proposition1218StageTwoFirstCut U n B) :
    M.PieceIsElementary U.state B := by
  rcases p1218_firstCut_pieceShape hpath hacyclic hreg hNoTwo
    noBottom hn hdegn cut with h | h
  · exact M.pieceIsElementary_of_pieceIsThree h
  · exact M.pieceIsElementary_of_pieceIsThirtyThreeA h

/-- No first cut is a Four, a 33B, or a 44. -/
theorem p1218_firstCut_noExceptional
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (hNoTwo : M.NoTwoOvSegments)
    {U : M.proposition1217UD} (noBottom : M.NoCBottomFixedEndIn U.state U.lower)
    {n : M.Atom} (hn : n ∈ U.lower) (hdegn : M.degreeIn U.state n = 3)
    {B : Finset M.Atom} (cut : M.proposition1218StageTwoFirstCut U n B) :
    ¬ M.PieceIsFour U.state B ∧ ¬ M.PieceIsThirtyThreeB U.state B ∧
      ¬ M.PieceIsFortyFour U.state B := by
  have hshape := p1218_firstCut_pieceShape hpath hacyclic hreg hNoTwo
    noBottom hn hdegn cut
  refine ⟨?_, ?_, ?_⟩
  · intro hfour
    rcases hshape with hthree | hpair
    · obtain ⟨a, ha, hdeg⟩ := hthree
      obtain ⟨b, hb, hdeg'⟩ := hfour
      have hab : a = b := Finset.singleton_inj.mp (ha.symm.trans hb)
      rw [← hab] at hdeg'
      omega
    · have hcard1 := M.card_eq_one_of_pieceIsFour hfour
      have hcard2 := M.card_eq_two_of_pieceIsThirtyThree hpair.1
      omega
  · intro hbad
    rcases hshape with hthree | hpair
    · have hcard1 := M.card_eq_one_of_pieceIsThree hthree
      have hcard2 := M.card_eq_two_of_pieceIsThirtyThree hbad.1
      omega
    · exact hbad.2 hpair
  · intro hbad
    rcases hshape with hthree | hpair
    · have hcard1 := M.card_eq_one_of_pieceIsThree hthree
      have hcard2 := M.card_eq_two_of_pieceIsFortyFour hbad
      omega
    · have hmem := p1218_firstCut_anchor_mem cut
      have h3 := M.pieceDegree_eq_three_of_pieceIsThirtyThree hpair.1 n hmem
      have h4 := M.pieceDegree_eq_four_of_pieceIsFortyFour hbad n hmem
      omega

/-- The 33A indicator of this very cut is exactly the scoped neighbour test. -/
theorem p1218_firstCut_pieceIsThirtyThreeA_iff
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (hNoTwo : M.NoTwoOvSegments)
    {U : M.proposition1217UD} (noBottom : M.NoCBottomFixedEndIn U.state U.lower)
    {n : M.Atom} (hn : n ∈ U.lower) (hdegn : M.degreeIn U.state n = 3)
    {B : Finset M.Atom} (cut : M.proposition1218StageTwoFirstCut U n B) :
    M.PieceIsThirtyThreeA U.state B ↔
      M.proposition1218StageTwoHasThreeNeighbour U n := by
  constructor
  · intro h
    exact (p1218_firstCut_card_eq_two_iff cut).mp
      (M.card_eq_two_of_pieceIsThirtyThree h.1)
  · intro h
    have hcard := (p1218_firstCut_card_eq_two_iff cut).mpr h
    rcases p1218_firstCut_pieceShape hpath hacyclic hreg hNoTwo
      noBottom hn hdegn cut with hthree | hpair
    · have hone := M.card_eq_one_of_pieceIsThree hthree
      omega
    · exact hpair

end Boltzmann.Molecule.RawIncidence
