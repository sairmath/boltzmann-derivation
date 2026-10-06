module

public import Boltzmann.Molecule.Cutting.Prop1218StageThreeLiveSees

/-!
# Original pair shape from the actual Stage 3 pair branch

The native DOWN invariant and MONO determine the facing ports and fixed-end
side at the other atom. Reflect their live visibility and degrees into the
original remainder. Original global NoTwo then controls the hypothetical
single deletion used in the definition of `{33A}`. That deletion is proved
entirely in the original incidence; no intermediate native MONO is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open OvSegment.GeneralCutLinePath

variable {M : RawIncidence}

/-- A pair branch in the same actual twice-cut incidence produces an
original `{33A}` piece at the corresponding original later remainder. -/
theorem p1218_currentFreeCut_pair_pieceShape
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (hNoTwo : M.NoTwoOvSegments)
    (S A T D F : Finset M.Atom)
    (insideA : A ⊆ S) (insideT : T ⊆ A)
    {m k : M.Atom} :
    let N0 := generalCutIncidence hpath hacyclic Sᶜ
    let N1 := generalCutIncidence (M := N0)
      (generalCutIncidence_linePathWellFormed hpath hacyclic Sᶜ)
      (generalCutIncidence_parentAcyclic hpath hacyclic Sᶜ) A
    let st : DownState N1 := ⟨A \ T, D, F⟩
    N1.DownInvariant st →
      N1.MonoDownProperty st →
        N1.IsLowestIn D m →
          N1.degreeIn (A \ T) m = 3 →
            N1.degreeIn (A \ T) k = 3 →
              (N1.OvParentIn (A \ T) k m ∨
                N1.OvParentIn (A \ T) m k) →
                  M.PieceIsThirtyThreeA (S \ T) {m, k} := by
  classical
  let N0 := generalCutIncidence hpath hacyclic Sᶜ
  have path0 : N0.LinePathWellFormed :=
    generalCutIncidence_linePathWellFormed hpath hacyclic Sᶜ
  have acyclic0 : N0.ParentAcyclic :=
    generalCutIncidence_parentAcyclic hpath hacyclic Sᶜ
  let N1 := generalCutIncidence path0 acyclic0 A
  have path1 : N1.LinePathWellFormed :=
    generalCutIncidence_linePathWellFormed path0 acyclic0 A
  have acyclic1 : N1.ParentAcyclic :=
    generalCutIncidence_parentAcyclic path0 acyclic0 A
  let st : DownState N1 := ⟨A \ T, D, F⟩
  change N1.DownInvariant st → N1.MonoDownProperty st →
    N1.IsLowestIn st.focus m → N1.degreeIn st.remaining m = 3 →
      N1.degreeIn st.remaining k = 3 →
        (N1.OvParentIn st.remaining k m ∨ N1.OvParentIn st.remaining m k) → _
  intro hinv hmono hlow hdegm hdegk hov
  have survives : m ∈ A \ T ∧ k ∈ A \ T := by
    rcases hov with h | h
    · exact (N1.mem_of_ovParentIn h).symm
    · exact N1.mem_of_ovParentIn h
  have hk : k ∈ st.remaining := survives.2
  have originalK : k ∈ S \ T := Finset.mem_sdiff.mpr
    ⟨insideA (Finset.mem_sdiff.mp hk).1, (Finset.mem_sdiff.mp hk).2⟩
  obtain ⟨n, hanchor, hfocusEq⟩ : ∃ n : N1.Atom, st.anchor = {n} ∧
      st.focus = N1.ancestorsIn st.remaining n := by
    rcases hinv.anchor_spec with ⟨_, hfocus⟩ | h
    · exact absurd (hfocus ▸ hlow.1) (Finset.notMem_empty m)
    · exact h
  have hmanc : m ∈ N1.ancestorsIn st.remaining n := by
    rw [← hfocusEq]
    exact hlow.1
  -- Native MONO fixes the side at k in either adjacency direction.
  obtain ⟨q, hqatom, hqintact, hqne, hqsees, p, hpatom, hpsame, hpsees,
      nativeSide⟩ :
      ∃ q : N1.Port, N1.portAtom q = k ∧
        N1.SegmentIntact st.remaining (N1.portEdge q) ∧ m ≠ k ∧
        N1.SeesAtom q m ∧
        ∃ p : N1.Port, N1.portAtom p = m ∧
          N1.SameMaximalOvSegment (N1.portEdge q) (N1.portEdge p) ∧
          N1.SeesAtom p k ∧
          (N1.atomKind k = .C →
            ∀ z : N1.Port, N1.portAtom z = k →
              N1.portForm st.remaining z = .nonemptyEnd .fixed →
                N1.portSide z = N1.portSide q) := by
    rcases hov with hkm | hmk
    · have adjacent := hkm
      obtain ⟨q, hqatom, hqside, hqintact, hqne, hqsees⟩ := hkm
      obtain ⟨p, hpatom, _, hpsame, hpsees⟩ :=
        N1.exists_top_port_of_seesAtom_bottom hqside hqsees
      refine ⟨q, hqatom, hqintact, hqne, hqsees, p, hpatom, hpsame,
        by rw [← hqatom]; exact hpsees, ?_⟩
      intro hC z hzatom hzfix
      have hkD : k ∈ st.focus \ st.anchor := by
        obtain ⟨hanc, hneN⟩ := N1.mem_ancestorsIn_of_ovParent path1 acyclic1
          hmanc (N1.ovParent_of_ovParentIn adjacent) hk
        exact Finset.mem_sdiff.mpr ⟨by rw [hfocusEq]; exact hanc,
          by rw [hanchor]; exact fun member => hneN (Finset.mem_singleton.mp member)⟩
      rw [hqside]
      cases hs : N1.portSide z with
      | bottom => rfl
      | top => exact absurd hzfix (hmono.1 z (hzatom ▸ hkD) (hzatom ▸ hC) hs)
    · have adjacent := hmk
      obtain ⟨p, hpatom, hpside, hpintact, hpne, hpsees⟩ := hmk
      obtain ⟨q, hqatom, hqside, hqsame, hqsees⟩ :=
        N1.exists_top_port_of_seesAtom_bottom hpside hpsees
      refine ⟨q, hqatom,
        (N1.segmentIntact_congr st.remaining hqsame).mp hpintact,
        Ne.symm hpne, by rw [← hpatom]; exact hqsees, p, hpatom,
        N1.sameMaximalOvSegment_symm hqsame, hpsees, ?_⟩
      intro hC z hzatom hzfix
      have hknotfocus : k ∉ st.focus := fun hkfocus =>
        hlow.2 k hkfocus (N1.precedes_of_ovParent path1
          (N1.ovParent_of_ovParentIn adjacent))
      have hkU : k ∈ st.remaining \ (st.focus \ st.anchor) :=
        Finset.mem_sdiff.mpr ⟨hk, fun hmem =>
          hknotfocus (Finset.mem_sdiff.mp hmem).1⟩
      rw [hqside]
      cases hs : N1.portSide z with
      | top => rfl
      | bottom =>
          exact absurd hzfix (hmono.2 z (hzatom ▸ hkU) (hzatom ▸ hC) hs)
  have hpintact : N1.SegmentIntact st.remaining (N1.portEdge p) :=
    (N1.segmentIntact_congr st.remaining hpsame).mp hqintact
  obtain ⟨originalQIntact, originalQSees⟩ :=
    p1218_currentFreeCut_live_seesAtom hpath hacyclic S A T insideA insideT
      hqintact hqsees
  obtain ⟨originalPIntact, originalPSees⟩ :=
    p1218_currentFreeCut_live_seesAtom hpath hacyclic S A T insideA insideT
      hpintact hpsees
  have originalMThree : M.degreeIn (S \ T) m = 3 :=
    (p1218_currentFreeCut_degree_sdiff hpath hacyclic hreg S A T
      insideA insideT survives.1).symm.trans hdegm
  have originalKThree : M.degreeIn (S \ T) k = 3 :=
    (p1218_currentFreeCut_degree_sdiff hpath hacyclic hreg S A T
      insideA insideT survives.2).symm.trans hdegk
  have hmmem : m ∈ ({m, k} : Finset M.Atom) := by simp
  have hkmem : k ∈ ({m, k} : Finset M.Atom) := by simp
  have originalQAtom : M.portAtom q = k := hqatom
  have originalPAtom : M.portAtom p = m := hpatom
  have bond : M.PieceBondBetween (S \ T) {m, k} m k := by
    refine ⟨p, q, originalPAtom, originalQAtom, ?_, ?_, originalPSees, originalQSees⟩
    · exact M.piecePortForm_eq_bond_of_seesAtom hpath originalPIntact hkmem
        (by rw [originalPAtom]; exact Ne.symm hqne) originalPSees
    · exact M.piecePortForm_eq_bond_of_seesAtom hpath originalQIntact hmmem
        (by rw [originalQAtom]; exact hqne) originalQSees
  have thirty : M.PieceIsThirtyThree (S \ T) {m, k} := by
    refine ⟨m, k, hqne, rfl, bond, ?_, ?_⟩
    · rw [M.pieceDegree_eq_degreeIn hpath hreg hmmem]
      exact originalMThree
    · rw [M.pieceDegree_eq_degreeIn hpath hreg hkmem]
      exact originalKThree
  have originalSide : M.atomKind k = .C →
      ∀ z : M.Port, M.portAtom z = k →
        M.portForm (S \ T) z = .nonemptyEnd .fixed →
          M.portSide z = M.portSide q := by
    intro hC z hzatom hzfix
    have zSurvives : M.portAtom z ∈ A \ T := by rw [hzatom]; exact hk
    have zC : M.atomKind (M.portAtom z) = .C := by rw [hzatom]; exact hC
    have nativeFixed :=
      (p1218_currentFreeCut_cPort_fixed_sdiff_iff hpath hacyclic S A T
        insideA insideT zSurvives zC).mpr hzfix
    exact nativeSide hC z hzatom nativeFixed
  -- The definition's intermediate erase is an original-incidence argument.
  refine ⟨thirty, m, k, hqne, rfl, ?_⟩
  have hkerase : k ∈ (S \ T).erase m :=
    Finset.mem_erase.mpr ⟨Ne.symm hqne, originalK⟩
  obtain ⟨r, _, hrmem, _, hrC⟩ :=
    M.exists_mem_newlyFixedPortsAt_of_live hpath hreg
      (T := (S \ T).erase m) originalQAtom originalQIntact
      (M.mem_segmentAtoms_of_seesAtom originalQSees) hqne (by simp)
  have hcard : (M.newlyFixedPortsAt (S \ T) ((S \ T).erase m) k).card ≤ 1 :=
    M.card_newlyFixedPortsAt_erase_le_one hpath hacyclic hNoTwo (Ne.symm hqne)
  have hlaw := M.degreeIn_add_card_newlyFixedPortsAt hpath hreg
    (Finset.erase_subset m (S \ T)) hkerase
  have hpos : 1 ≤ (M.newlyFixedPortsAt (S \ T) ((S \ T).erase m) k).card :=
    Finset.card_pos.mpr ⟨r, hrmem⟩
  have hdeg2 : M.degreeIn ((S \ T).erase m) k = 2 := by omega
  refine M.pieceIsTwoAt_of_degreeIn_two hpath hacyclic hreg hkerase hdeg2 ?_
  intro hC
  refine ⟨M.portSide q, fun z hzatom hzfix => ?_⟩
  by_cases hold : M.portForm (S \ T) z = .nonemptyEnd .fixed
  · exact originalSide hC z hzatom hold
  · have hzmem : z ∈ M.newlyFixedPortsAt (S \ T) ((S \ T).erase m) k :=
      (M.mem_newlyFixedPortsAt _ _ _ _).mpr ⟨hzatom, hold, hzfix⟩
    have hzr : z = r := Finset.card_le_one.mp hcard z hzmem r hrmem
    rw [hzr, hrC hC]

end Boltzmann.Molecule.RawIncidence
