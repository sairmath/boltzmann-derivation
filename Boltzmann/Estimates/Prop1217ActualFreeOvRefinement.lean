module

public import Boltzmann.Estimates.Prop1217ExactForestOvChainEnds
public import Boltzmann.Estimates.Prop1217ActualHistorySound
public import Boltzmann.Molecule.Cutting.Lemma126Tree
public import Boltzmann.Molecule.Cutting.Prop1218ActualFreeOutputVisibility
public import Boltzmann.Molecule.ActualGeneralFreeFullness

/-!
# The actual history admits the missing cross-O Lemma12.6 branch

The printed proof already uses strict precedence along the direct segment.
Keep OvParent and prove the original endpoint-C assertion from exact layer
forests, including on the same free output. The remaining original proof,
its two time cells and its exact singleton cut are retained verbatim apart
from those parent/ov-parent substitutions. No all-good or budget input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
attribute [local instance] Classical.propDecidable

private theorem ov_witness (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hfull : M.IsFull) {d : ℕ}
    (ctx : GoodnessContext d M) (htime : TimeMonotone M ctx.restriction)
    (h1043 : ∀ a b, ctx.layers.atomLayer a = ctx.layers.atomLayer b → M.OvParent a b →
      M.CChainFrom a b → M.atomKind a = .C ∧ M.atomKind b = .C) {mol : M.CutMolecule}
    (hsound : CutMolecule.Sound mol) {i : ℕ} {X : M.CutComponent} (hX : mol[i]? = some X)
    (h33 : X.IsThirtyThree) {m₀ k₀ : M.Atom} (hmk₀ : m₀ ≠ k₀) (hatoms₀ : X.atoms = {m₀, k₀})
    (htwoAt : (X.remainder {m₀}).IsTwoAt k₀) {n n' : M.Atom} (hatoms : X.atoms = {n, n'})
    (hparent : M.OvParent n n') (hnotprim : ¬ M.PrimitivePair ctx.layers n n') :
    (ctx.TimesFar n n' → ctx.IsGoodThirtyThreeA X) ∧
    (ctx.TimesNear n n' → ctx.IsGoodThirtyThreeA X ∨
      (ctx.IsGoodThree (mol.take i) (X.piece {m₀}) ∧ (X.remainder {m₀}).IsTwo)) := by
  classical
  have down : M.Precedes n' n := M.precedes_of_ovParent hpath hparent
  have hne : n ≠ n' := by
    intro equal
    subst n'
    exact hacyclic n down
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
    exact hnotprim ⟨hlayer, hparent, h⟩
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
        exact hacyclic.precedes_asymm h1 (down)
  have hqbside : M.portSide qb = .top := by
    cases hs : M.portSide qb with
    | top => rfl
    | bottom =>
        exfalso
        have h1 := M.precedes_of_seesAtom_bottom hpath hs hqbsees
        rw [hqbn'] at h1
        exact hacyclic.precedes_asymm h1 (down)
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

private theorem ov_tree (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hfull : M.IsFull) {d : ℕ} (epsilon : ℝ)
    (R : Set (Definition94Variables d M)) (links : InitialLinkData M) (layers : LayerData M)
    (htime : TimeMonotone M R) (h1043 : ∀ a b, layers.atomLayer a = layers.atomLayer b → M.OvParent a b →
      M.CChainFrom a b → M.atomKind a = .C ∧ M.atomKind b = .C) {mol : M.CutMolecule}
    (hsound : CutMolecule.Sound mol) {i : ℕ} {X : M.CutComponent} (hX : mol[i]? = some X)
    (h33 : X.IsThirtyThree) {m₀ k₀ : M.Atom} (hmk₀ : m₀ ≠ k₀) (hatoms₀ : X.atoms = {m₀, k₀})
    (htwoAt : (X.remainder {m₀}).IsTwoAt k₀) {n n' : M.Atom} (hatoms : X.atoms = {n, n'})
    (hparent : M.OvParent n n') (hnotprim : ¬ M.PrimitivePair layers n n') :
    (lemma126Tree d M epsilon R links layers X n n' i m₀).subCases = 2 ∧
    ∀ b : OperationTree.Branch (lemma126Tree d M epsilon R links layers X n n' i m₀),
      b.Legal ⟨mol, R⟩ ∧
      (∃ Y : M.CutComponent, (b.run ⟨mol, R⟩).molecule[i]? = some Y ∧
        (GoodnessContext.mk epsilon (b.run ⟨mol, R⟩).restriction links layers :
          GoodnessContext d M).IsGood ((b.run ⟨mol, R⟩).molecule.take i) Y) ∧
      ((b.run ⟨mol, R⟩).molecule = mol ∨
        ((b.run ⟨mol, R⟩).molecule = mol.cutAt i {m₀} ∧
          ∃ Z : M.CutComponent, (b.run ⟨mol, R⟩).molecule[i + 1]? = some Z ∧ Z.IsTwo)) := by
  classical
  refine ⟨lemma126Tree_subCases d M epsilon R links layers X n n' i m₀, ?_⟩
  -- the far sub-case, common to both trees
  have hfarCase : ∀ hjv : 0 < 2,
      (GoodnessContext.mk epsilon (R ∩ timeCases d M epsilon n n' ⟨0, hjv⟩) links layers :
        GoodnessContext d M).IsGood (mol.take i) X := by
    intro hjv
    set ctx : GoodnessContext d M :=
      ⟨epsilon, R ∩ timeCases d M epsilon n n' ⟨0, hjv⟩, links, layers⟩ with hctx
    have htime' : TimeMonotone M ctx.restriction := fun z hz => htime z hz.1
    have hfar : ctx.TimesFar n n' := fun z hz => hz.2
    obtain ⟨hgood, _⟩ := ov_witness M hpath hacyclic htop hbottom hfull ctx htime'
      h1043 hsound hX h33 hmk₀ hatoms₀ htwoAt hatoms hparent hnotprim
    exact Or.inr (Or.inl (hgood hfar))
  -- the near sub-case
  have hnearCase : ∀ hjv : 1 < 2,
      let ctx : GoodnessContext d M :=
        ⟨epsilon, R ∩ timeCases d M epsilon n n' ⟨1, hjv⟩, links, layers⟩
      ctx.IsGoodThirtyThreeA X ∨
        (ctx.IsGoodThree (mol.take i) (X.piece {m₀}) ∧ (X.remainder {m₀}).IsTwo) := by
    intro hjv ctx
    have htime' : TimeMonotone M ctx.restriction := fun z hz => htime z hz.1
    have hnear : ctx.TimesNear n n' := fun z hz => le_of_lt hz.2
    obtain ⟨_, hnearGood⟩ := ov_witness M hpath hacyclic htop hbottom hfull ctx htime'
      h1043 hsound hX h33 hmk₀ hatoms₀ htwoAt hatoms hparent hnotprim
    exact hnearGood hnear
  unfold lemma126Tree
  by_cases hgood33 : (GoodnessContext.mk epsilon (R ∩ timeCases d M epsilon n n' ⟨1, by norm_num⟩)
      links layers : GoodnessContext d M).IsGoodThirtyThreeA X
  · rw [ite_eq_left hgood33]
    intro b
    change OperationTree.Branch (OperationTree.split 2 _ _) at b
    cases b with
    | split j b' =>
        obtain ⟨jv, hjv⟩ := j
        change OperationTree.Branch OperationTree.leaf at b'
        cases b'
        refine ⟨⟨timeCases_wellFormed d M epsilon n n', trivial⟩, ⟨X, hX, ?_⟩, Or.inl rfl⟩
        rcases (show jv = 0 ∨ jv = 1 by omega) with rfl | rfl
        · exact hfarCase hjv
        · exact Or.inr (Or.inl hgood33)
  · rw [ite_eq_right hgood33]
    intro b
    change OperationTree.Branch (OperationTree.split 2 _ _) at b
    cases b with
    | split j b' =>
        obtain ⟨jv, hjv⟩ := j
        rcases (show jv = 0 ∨ jv = 1 by omega) with rfl | rfl
        · change OperationTree.Branch OperationTree.leaf at b'
          cases b'
          exact ⟨⟨timeCases_wellFormed d M epsilon n n', trivial⟩, ⟨X, hX, hfarCase hjv⟩, Or.inl rfl⟩
        · change OperationTree.Branch (OperationTree.cut i {m₀} OperationTree.leaf) at b'
          cases b' with
          | cut b'' =>
              cases b''
              rcases hnearCase hjv with h | ⟨hgood3, htwo⟩
              · exact absurd h hgood33
              have hne : ({m₀} : Finset M.Atom) ≠ ∅ := Finset.singleton_ne_empty m₀
              have hrest : X.atoms \ {m₀} ≠ ∅ := by
                rw [hatoms₀]
                intro h
                have : k₀ ∈ ({m₀, k₀} : Finset M.Atom) \ {m₀} :=
                  Finset.mem_sdiff.mpr ⟨by simp, by rw [Finset.mem_singleton]; exact Ne.symm hmk₀⟩
                rw [h] at this
                exact Finset.notMem_empty k₀ this
              have hcut := mol.cutAt_eq_append_of_proper hX hne hrest
              have hlen := mol.length_take_of_getElem hX
              have htake : (mol.cutAt i {m₀}).take i = mol.take i := by
                rw [hcut, List.append_assoc, List.take_left' hlen]
              refine ⟨⟨timeCases_wellFormed d M epsilon n n',
                ⟨X, hX, by rw [hatoms₀]; exact Finset.singleton_subset_iff.mpr (by simp)⟩, trivial⟩,
                ⟨X.piece {m₀}, mol.cutAt_getElem_piece hX hne hrest, ?_⟩,
                Or.inr ⟨rfl, X.remainder {m₀}, mol.cutAt_getElem_remainder hX hne hrest, htwo⟩⟩
              show (GoodnessContext.mk epsilon (R ∩ timeCases d M epsilon n n' ⟨1, hjv⟩) links layers :
                GoodnessContext d M).IsGood ((mol.cutAt i {m₀}).take i) (X.piece {m₀})
              rw [htake]
              exact Or.inl hgood3

private theorem free_cycle_ends
    (data : MoleculeData) (wf : data.WellFormed)
    (forest : ∀ layer, data.ExactLayerClusterGraphIsForest wf layer)
    (A : Finset data.incidence.Atom) :
    let F := generalCutOutputData data wf A true
    ∀ n n', F.layers.atomLayer n = F.layers.atomLayer n' → F.incidence.OvParent n n' →
      F.incidence.CChainFrom n n' → F.incidence.atomKind n = .C ∧ F.incidence.atomKind n' = .C := by
  intro F n n' same direct chain
  let atoms := generalCutOutputAtomEquiv data wf A true
  let ports := generalCutOutputPortEquiv data wf A true
  let decode := fun a : F.incidence.Atom => (atoms a).val
  obtain ⟨kinds, owners, _, sides, _⟩ := p1218_actual_output_literal_decoders data wf A true
  have parent {a b : F.incidence.Atom} (h : F.incidence.OvParent a b) :
      data.incidence.OvParent (decode a) (decode b) := by
    obtain ⟨upper, lower, upperAt, lowerAt, chain⟩ := h
    obtain ⟨p, owner, side, edge⟩ := F.incidence.exists_port_of_edgeAtAtomOnSide upperAt
    have sees : F.incidence.SeesAtom p b := Or.inl ⟨side, lower, lowerAt, by rw [edge]; exact chain⟩
    have originalSees := (p1218_actual_free_output_seesAtom_iff data wf A p b).mp sees
    have originalOwner : data.incidence.portAtom (ports p).val = decode a :=
      (owners p).trans (congrArg decode owner)
    have originalSide : data.incidence.portSide (ports p).val = .bottom := (sides p).symm.trans side
    exact originalOwner ▸ data.incidence.ovParent_of_seesAtom_bottom originalSide originalSees
  have mapped : data.incidence.CChainFrom (decode n) (decode n') := by
    obtain ⟨chain, nonempty, chainKinds, connected⟩ := chain
    refine ⟨chain.map decode, ?_, ?_, ?_⟩
    · exact fun empty => nonempty (List.map_eq_nil_iff.mp empty)
    · intro a member
      obtain ⟨b, before, rfl⟩ := List.mem_map.mp member
      exact (kinds b).symm.trans (chainKinds b before)
    · have map := List.isChain_map_of_isChain decode (fun _ _ edge => parent edge) connected
      simpa only [List.map_cons, List.map_append, List.map_singleton, List.map_nil] using map
  have result := q1217_exact_forest_ov_chain_endpoints data wf forest same (parent direct) mapped
  exact ⟨(kinds n).trans result.1, (kinds n').trans result.2⟩

/-- The actual free-output legal history produces the original two-case
refinement even when the pair's direct bond crosses O-atoms. Sound is
produced from the original tally/history, and the actual native cycle
endpoints are produced from the original source forests. -/
theorem q1217_actual_free_history_ov_refinement_tree
    (data : MoleculeData) (wf : data.WellFormed) (full : data.IsFull)
    (forest : ∀ layer, data.ExactLayerClusterGraphIsForest wf layer)
    (A : Finset data.incidence.Atom) {d : ℕ} :
    let F := generalCutOutputData data wf A true
    ∀ (_D : F.incidence.SplittingData d) (epsilon : ℝ)
      (R : Set (Definition94Variables d F.incidence))
      (history : OperationTree F.incidence (Definition94Variables d F.incidence))
      (prior : history.Branch) (T : F.incidence.proposition1217Tally),
      T.start = Finset.univ → prior.Legal ⟨q1217TallyComponents T, R⟩ →
      let current := prior.run ⟨q1217TallyComponents T, R⟩
      TimeMonotone F.incidence current.restriction →
      ∀ (i : ℕ) (X : F.incidence.CutComponent), current.molecule[i]? = some X →
      X.IsThirtyThree → ∀ m k : F.incidence.Atom, m ≠ k → X.atoms = {m, k} →
      (X.remainder {m}).IsTwoAt k → ∀ n n' : F.incidence.Atom,
      X.atoms = {n, n'} → F.incidence.OvParent n n' →
      ¬ F.incidence.PrimitivePair F.layers n n' →
      let tree := F.incidence.lemma126Tree d epsilon current.restriction F.links F.layers X n n' i m
      tree.subCases = 2 ∧ ∀ branch : tree.Branch,
        branch.Legal current ∧
        (∃ Y, (branch.run current).molecule[i]? = some Y ∧
          (GoodnessContext.mk epsilon (branch.run current).restriction F.links F.layers :
            GoodnessContext d F.incidence).IsGood ((branch.run current).molecule.take i) Y) ∧
        ((branch.run current).molecule = current.molecule ∨
          ((branch.run current).molecule = current.molecule.cutAt i {m} ∧
            ∃ Z, (branch.run current).molecule[i + 1]? = some Z ∧ Z.IsTwo)) := by
  intro F D epsilon R history prior T whole legal current monotone i X atX
    shape m k different atoms two n n' pair parent nonprimitive tree
  let wfF := generalCutOutputData_wellFormed data wf A true
  have fullF := ActualGeneralFreeFullness.generalCutOutput_free_isFull data wf A full
  have sound := (q1217_actual_history_sound D T whole).2 history prior R legal
  exact ov_tree F.incidence wfF.linePathWellFormed wfF.parentAcyclic
    wfF.atomsHaveTwoTopPorts wfF.atomsHaveTwoBottomPorts fullF epsilon current.restriction
    F.links F.layers monotone (free_cycle_ends data wf forest A) sound atX
    shape different atoms two pair parent nonprimitive

end Boltzmann.HardSphere
