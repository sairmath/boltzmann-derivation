module

public import Boltzmann.Molecule.Cutting.Proposition1210PhaseForest

/-!
# Original UP phases on a possibly nonfull source

Extract the same choice-time descendant set and the actual creating cut
from a legal UP execution. Initial no-C-top-fixed ends suffice: no full
source, final count, or supplied phase/fixed-port history is needed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private theorem phase_history {M : RawIncidence} {start fin : UpState M}
    (run : M.UpRun start fin) :
    M.p1210PhaseHistory M.initialUpState start → M.p1210PhaseHistory M.initialUpState fin := by
  induction run with
  | nil _ => exact id
  | cons step _ ih => exact fun history => ih (history.step step)

/-- Legal UP history supplies the original phase on a nonfull source. -/
theorem q1217_up_original_phase {M : RawIncidence} {st : UpState M}
    (run : M.UpRun M.initialUpState st) (focus : st.focus.Nonempty) :
    ∃ (choice : UpState M) (q : M.Atom) (Sq : Finset M.Atom),
      M.UpRun M.initialUpState choice ∧ choice.focus = ∅ ∧
      Sq = M.descendantsIn choice.remaining q ∧
      M.UpStep choice ∅ ⟨choice.remaining, Sq, {q}⟩ ∧
      M.UpRun ⟨choice.remaining, Sq, {q}⟩ st ∧ st.anchor = {q} ∧
      st.focus = Sq ∩ st.remaining := by
  rcases (phase_history run ⟨UpRun.nil _, Or.inl rfl⟩).phase with empty | phase
  · exact False.elim (Finset.nonempty_iff_ne_empty.mp focus empty)
  · exact phase

/-- Each fixed C-top port has a direct parent in one common original
phase, derived from its actual creating step and the original UP rule. -/
theorem q1217_up_fixed_top_phase_parents
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (noTop : M.NoCTopFixedEnd) {st : UpState M} (run : M.UpRun M.initialUpState st)
    {p : M.Atom} (hpFocus : p ∈ st.focus) (hC : M.atomKind p = .C) :
    ∃ (choice : UpState M) (q : M.Atom) (Sq : Finset M.Atom),
      Sq = M.descendantsIn choice.remaining q ∧ p ∈ Sq ∧
      ∀ r ∈ M.fixedPortsIn st.remaining p ∩ M.topPortsAt p,
        ∃ b : M.Atom, b ∈ Sq ∧ M.ParentVia (M.portEdge r) b p := by
  have ancestors : ∃ (choice : UpState M) (q : M.Atom) (Sq : Finset M.Atom),
      M.UpRun M.initialUpState choice ∧
      Sq = M.descendantsIn choice.remaining q ∧
      M.UpStep choice ∅ ⟨choice.remaining, Sq, {q}⟩ ∧ p ∈ Sq ∧
      ∀ r ∈ M.fixedPortsIn st.remaining p ∩ M.topPortsAt p,
        ∃ (before : UpState M) (A : Finset M.Atom) (after : UpState M) (a : M.Atom),
          M.UpRun ⟨choice.remaining, Sq, {q}⟩ before ∧ M.UpStep before A after ∧
          M.UpRun after st ∧ before.remaining ⊆ choice.remaining ∧
          M.SegmentIntact before.remaining (M.portEdge r) ∧ a ∈ Sq ∧ a ∈ A ∧
          a ∈ M.segmentAtoms (M.portEdge r) ∧ M.Precedes p a := by
    classical
    obtain ⟨choice, q, Sq, hprefix, hchoiceEmpty, hSq, hselect, hsuffix,
      _hanchor, hfocusEq⟩ := q1217_up_original_phase run ⟨p, hpFocus⟩
    have hpSq : p ∈ Sq := (Finset.mem_inter.mp (hfocusEq ▸ hpFocus)).1
    have hpChoiceRem : p ∈ choice.remaining := by
      apply M.descendantsIn_subset choice.remaining q
      exact hSq ▸ hpSq
    have hpFinalRem : p ∈ st.remaining :=
      (M.upRun_invariants path acyclic regular top bottom run
        (M.p1210_upInvariant_initialUpState) (M.monoProperty_initialUpState noTop)).1.focus_subset hpFocus
    have hmonoChoice : M.MonoProperty choice :=
      (M.upRun_invariants path acyclic regular top
        bottom hprefix (M.p1210_upInvariant_initialUpState)
        (M.monoProperty_initialUpState
          noTop)).2
    have hstartFocus : Sq = Sq ∩ choice.remaining := by
      rw [hSq]
      exact (Finset.inter_eq_left.mpr
        (M.descendantsIn_subset choice.remaining q)).symm
    refine ⟨choice, q, Sq, hprefix, hSq, hselect, hpSq, ?_⟩
    intro r hr
    obtain ⟨hrFixed, hrTop⟩ := Finset.mem_inter.mp hr
    have hrAtom : M.portAtom r = p := (M.mem_topPortsAt p r).mp hrTop |>.1
    have hrSide : M.portSide r = .top := (M.mem_topPortsAt p r).mp hrTop |>.2
    have hpOutside : M.portAtom r ∈
        choice.remaining \ (choice.focus \ choice.anchor) := by
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · simpa only [hrAtom] using hpChoiceRem
      · simp [hchoiceEmpty]
    have hnotFixed :
        M.portForm choice.remaining r ≠ .nonemptyEnd .fixed :=
      hmonoChoice.2 r hpOutside (by simpa only [hrAtom] using hC) hrSide
    have hfinalFixed :
        M.portForm st.remaining r = .nonemptyEnd .fixed :=
      ((M.mem_fixedPortsIn st.remaining p r).mp hrFixed).2
    obtain ⟨before, A, after, _b, hbefore, hstep, _hbA, hbeforeNoFixed,
      hafterFixed, _hbSegment, _hintact, hafter⟩ :=
      M.p1210_exists_creating_step_between hsuffix hnotFixed hfinalFixed
    have hpAfterRem : M.portAtom r ∈ after.remaining := by
      simpa only [hrAtom] using M.upRun_remaining_subset hafter hpFinalRem
    have hpBeforeRem : p ∈ before.remaining := by
      apply hstep.remaining_subset
      simpa only [hrAtom] using hpAfterRem
    have hbeforeFocus : before.focus = Sq ∩ before.remaining :=
      M.p1210_phase_focus_eq_inter_of_survivor Sq hpSq hbefore
        hstartFocus hpBeforeRem
    have hrunBefore : M.UpRun (M.initialUpState) before :=
      M.p1210_upRun_trans hprefix
        (M.p1210_upRun_trans (M.p1210_upRun_of_step hselect) hbefore)
    have hmonoBefore : M.MonoProperty before :=
      (M.upRun_invariants path acyclic regular top
        bottom hrunBefore (M.p1210_upInvariant_initialUpState)
        (M.monoProperty_initialUpState
          noTop)).2
    obtain ⟨b, hbBefore, hbNotAfter, hov, hintact, hbSegment, hsees⟩ :=
      M.exists_cut_ovParent_of_newlyFixed_top path
        hstep.remaining_subset (by simpa only [hrAtom] using hC) hrSide
        hpAfterRem hbeforeNoFixed hafterFixed
    have hbA : b ∈ A := M.mem_cut_of_mem_sdiff hstep hbBefore hbNotAfter
    have hovp : M.OvParentIn before.remaining b p := by
      simpa only [hrAtom] using hov
    have hremain : before.remaining ⊆ choice.remaining := by
      have result := M.upRun_remaining_subset hbefore
      exact result
    obtain ⟨a, haSq, haA, haSegment, haPrec⟩ :=
      M.p1210_phase_cut_top_segment_hits_original_Sq
        path acyclic regular top bottom
        choice.remaining Sq q hSq hstep hmonoBefore hremain hbeforeFocus
        hpSq (by simpa only [hrAtom] using hpAfterRem)
        hrAtom hrSide hC hbA hovp hbSegment hintact hsees
    exact ⟨before, A, after, a, hbefore, hstep, hafter,
      hremain, hintact, haSq, haA, haSegment, haPrec⟩
  obtain ⟨choice, q, Sq, _prefix, same, _select, member, ports⟩ := ancestors
  refine ⟨choice, q, Sq, same, member, ?_⟩
  intro r hr
  obtain ⟨before, A, after, a, _before, _step, _after, subset, intact, inPhase,
    _inCut, onSegment, precedes⟩ := ports r hr
  obtain ⟨owner, side⟩ := (M.mem_topPortsAt p r).mp (Finset.mem_inter.mp hr).2
  exact M.p1210_direct_parent_in_original_Sq_of_segment_ancestor path acyclic
    choice.remaining Sq before.remaining q same subset inPhase onSegment precedes intact owner side hC

end Boltzmann.HardSphere
