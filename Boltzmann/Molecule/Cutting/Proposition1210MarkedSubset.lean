module

public import Boltzmann.Molecule.Cutting.Proposition1210
public import Boltzmann.Molecule.Cutting.Proposition1211

/-!
# P12.10 actual-run accounting at the P12.11 interface

This module records only consequences of the existing, legal UP run.  In
particular, the output counts below are defined from *all* steps of that run.
No claim that a run on the marked proper subset `Y` exists is made here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
namespace RawIncidence

/-- The actual `{33A}` pieces of one indexed UP execution. -/
noncomputable def p1210ActualThirtyThreeAPieces (M : RawIncidence)
    (R : M.p1210Run) : Finset (Finset M.Atom) :=
  M.p1210ShapedPieces (p1210StepState R.length R.state)
    (p1210StepPiece R.length R.piece) M.PieceIsThirtyThreeA

/-- The `Nat.card` and `Finset.filter` presentations of the same cyclic
component count agree.  This is the exact count-type bridge required by
`p1211_1221`; it does not establish either bound in that theorem. -/
theorem p1211CyclicComponentNumber_eq_cyclicComponentNumber
    (M : RawIncidence) (hbond : M.BondOrientationWellFormed)
    (down : Finset M.Atom) :
    p1211CyclicComponentNumber M hbond down =
      M.cyclicComponentNumber hbond down := by
  classical
  unfold p1211CyclicComponentNumber cyclicComponentNumber
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Actual UP steps give the two zero counts in Proposition 12.10, with no
selected-index or result-count hypothesis. -/
theorem p1210_actual_run_zero_bad_shapes (M : RawIncidence)
    {hbond : M.BondOrientationWellFormed} {up down : Finset M.Atom}
    (h : M.p1210Hypotheses hbond up down) (R : M.p1210Run) :
    (M.p1210ShapedPieces (p1210StepState R.length R.state)
      (p1210StepPiece R.length R.piece) M.PieceIsThirtyThreeB).card = 0 ∧
    (M.p1210ShapedPieces (p1210StepState R.length R.state)
      (p1210StepPiece R.length R.piece) M.PieceIsFortyFour).card = 0 := by
  have hcTop : M.NoCTopFixedEnd :=
    M.p1210_noCTopFixedEnd_of_isFull h.split.full
  have hocc : ∀ i : Fin R.length,
      M.StepOccursIn M.initialUpState R.finalState
        (p1210StepState R.length R.state i)
        (p1210StepPiece R.length R.piece i)
        (p1210StepNext R.length R.state i) := by
    intro i
    exact R.stepOccursIn i.2
  exact ⟨M.p1210_card_eq_zero_of_pieceIsThirtyThreeB h.linePath h.acyclic
    h.regular h.topPorts h.bottomPorts h.prop104Two hcTop
    (p1210StepState R.length R.state)
    (p1210StepPiece R.length R.piece)
    (p1210StepNext R.length R.state) hocc,
    M.p1210_card_eq_zero_of_pieceIsFortyFour h.linePath h.acyclic
      h.regular h.topPorts h.bottomPorts h.prop104Two hcTop
      (p1210StepState R.length R.state)
      (p1210StepPiece R.length R.piece)
      (p1210StepNext R.length R.state) hocc⟩

/-- The ov-parent relation already records a particle line incident to both
atoms.  This is the geometric content needed by Remark 10.5, with the actual
`M.Line` rather than an abstract line index. -/
theorem p1210_commonLine_of_ovParent (M : RawIncidence)
    {parent child : M.Atom} (hov : M.OvParent parent child) :
    ∃ line : M.Line,
      M.AtomOnLine parent line ∧ M.AtomOnLine child line := by
  obtain ⟨upper, lower, hupper, hlower, hline⟩ :=
    M.lineOfEdge_eq_of_ovParent hov
  obtain ⟨pu, hpuAtom, _, hpuEdge⟩ :=
    (M.edgeAtAtomOnSide_iff parent .bottom upper).mp hupper
  obtain ⟨pl, hplAtom, _, hplEdge⟩ :=
    (M.edgeAtAtomOnSide_iff child .top lower).mp hlower
  refine ⟨M.lineOfEdge upper, ⟨pu, hpuAtom, ?_⟩,
    ⟨pl, hplAtom, ?_⟩⟩
  · rw [hpuEdge]
  · rw [hplEdge]
    exact hline

/-- A strengthened form of the indexed turning-step argument from P12.10.
The existing theorem proves that this very step is `{33A}`; the degree drop
independently supplies an atom of the step ov-adjacent to `n`.  Since the step
is `{33A}` and no `{33A}` step meets `n`'s lower component, that atom is in
`up`.  Hypothesis (ii) then orients it as the actual ov-parent of `n` in the
state before the cut.  No contact or result-count premise is added. -/
theorem p1210_exists_thirtyThreeA_of_turning_step_on_with_contact
    {M : RawIncidence} (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    (h104 : M.NoTwoOvSegments) (hcTop : M.NoCTopFixedEnd)
    {hbond : M.BondOrientationWellFormed}
    {up down : Finset M.Atom} (hsplit : M.UpDownSplit hbond up down)
    (R : M.p1210Run) {i k : ℕ} (hik : i < k) (hk : k ≤ R.length)
    {n : M.Atom} (hn : n ∈ down)
    (hno33A : R.NoThirtyThreeA (M.componentOfAtomIn down ⟨n, hn⟩))
    (hfirst : R.FirstDegTwoCut k (M.componentOfAtomIn down ⟨n, hn⟩))
    (hforest : M.p1210ForestTopIn up (R.state i))
    (hnrem : n ∈ (R.state (i + 1)).remaining)
    (hbefore : M.degreeIn (R.state i).remaining n ≠ 2)
    (hafterDeg : M.degreeIn (R.state (i + 1)).remaining n = 2) :
    ∃ p ∈ R.piece i, p ∈ up ∧
      M.OvParentIn (R.state i).remaining p n ∧
      M.PieceIsThirtyThreeA (R.state i).remaining (R.piece i) := by
  have hi : i < R.length := by omega
  obtain ⟨_, _, _, hshape⟩ :=
    p1210_exists_thirtyThreeA_of_turning_step_on hpath hacyclic hreg htop
      hbottom h104 hcTop hsplit R hik hk hn hno33A hfirst hforest
      hnrem hbefore hafterDeg
  have hmono :=
    (R.invariants hpath hacyclic hreg htop hbottom hcTop
      (by omega : i ≤ R.length)).2
  have hnrem₀ : n ∈ (R.state i).remaining :=
    (R.isStep i hi).remaining_subset hnrem
  have hge : 2 ≤ M.degreeIn (R.state i).remaining n :=
    M.two_le_degreeIn_of_monoProperty hpath hacyclic hreg htop hbottom
      hmono hnrem₀
  have hdrop : M.degreeIn (R.state (i + 1)).remaining n <
      M.degreeIn (R.state i).remaining n := by omega
  obtain ⟨p, hp, _, hov⟩ := M.p1210_exists_ovAdjacent_cut_atom hpath hreg
    (R.isStep i hi) hnrem hdrop
  have hadj : M.OvAdjacent n p := by
    rcases hov with hov | hov
    · exact Or.inl (M.ovParent_of_ovParentIn hov)
    · exact Or.inr (M.ovParent_of_ovParentIn hov)
  have hnotcomp : p ∉ M.componentOfAtomIn down ⟨n, hn⟩ :=
    hno33A i hi hshape p hp
  have hpup : p ∈ up :=
    M.p1210_mem_up_of_ovAdjacent hpath hsplit hn hadj hnotcomp
  exact ⟨p, hp, hpup,
    M.p1210_ovParentIn_of_mem_up hpath hsplit hn hpup hov, hshape⟩

/-- The original degree-two argument with its turning atom and ov-parent
retained in the conclusion.  Its hypotheses are exactly those of the
existing indexed theorem. -/
theorem p1210_exists_thirtyThreeA_of_degreeIn_eq_two_on_with_contact
    {M : RawIncidence} {hbond : M.BondOrientationWellFormed}
    {up down : Finset M.Atom} (h : M.p1210Hypotheses hbond up down)
    (R : M.p1210Run) {k : ℕ} (hk : k ≤ R.length)
    {n : M.Atom} (hn : n ∈ down)
    (hnrem : n ∈ (R.state k).remaining)
    (hdeg : M.degreeIn (R.state k).remaining n = 2)
    (hno33A : R.NoThirtyThreeA (M.componentOfAtomIn down ⟨n, hn⟩))
    (hfirst : R.FirstDegTwoCut k (M.componentOfAtomIn down ⟨n, hn⟩)) :
    ∃ i, i < k ∧ (M.p1210ForestTopIn up (R.state i) →
      ∃ p ∈ R.piece i, p ∈ up ∧
        M.OvParentIn (R.state i).remaining p n ∧
        M.PieceIsThirtyThreeA (R.state i).remaining (R.piece i)) := by
  obtain ⟨i, hik, hnrem', hbefore, hafterDeg⟩ :=
    p1210_exists_turning_step_on_of_isFull h.split.full h.topPorts
      h.bottomPorts R hk hnrem hdeg
  exact ⟨i, hik, fun hforest =>
    p1210_exists_thirtyThreeA_of_turning_step_on_with_contact
      h.linePath h.acyclic h.regular h.topPorts h.bottomPorts h.prop104Two
      (M.p1210_noCTopFixedEnd_of_isFull h.split.full) h.split R hik hk hn
      hno33A hfirst hforest hnrem' hbefore hafterDeg⟩

/-- The complete local cycle argument, retaining the printed `n` in the
chosen lower component, the actual `{33A}` output's `p` in `up`, the
state-level ov-parent relation, and a genuine common particle line.  This has
the same assumptions as `p1210_exists_thirtyThreeA_of_ovCycle_on`; in
particular the forest sentence remains conditional at the produced state. -/
theorem p1210_exists_thirtyThreeA_of_ovCycle_on_with_contact
    {M : RawIncidence} {hbond : M.BondOrientationWellFormed}
    {up down : Finset M.Atom} (h : M.p1210Hypotheses hbond up down)
    (c : M.BondComponent down)
    (theta : M.p1210OvCycle (M.componentOfClass down c))
    (R : M.p1210Run) (hfin : R.finalState.remaining = ∅)
    (hno33A : R.NoThirtyThreeA (M.componentOfClass down c)) :
    ∃ n ∈ M.componentOfClass down c, ∃ j, j < R.length ∧
      (M.p1210ForestTopIn up (R.state j) →
        ∃ p ∈ R.piece j, p ∈ up ∧
          M.OvParentIn (R.state j).remaining p n ∧
          M.OvAdjacent n p ∧
          (∃ line : M.Line,
            M.AtomOnLine n line ∧ M.AtomOnLine p line) ∧
          M.PieceIsThirtyThreeA (R.state j).remaining (R.piece j)) := by
  classical
  have hcTop : M.NoCTopFixedEnd :=
    M.p1210_noCTopFixedEnd_of_isFull h.split.full
  obtain ⟨i, hi, n, hncomp, hnpiece, -, hndeg⟩ :=
    p1210_exists_degreeIn_eq_two_of_ovCycle_on h.linePath h.acyclic
      h.regular h.topPorts h.bottomPorts h.prop104Two hcTop c theta R hfin
      hno33A
  obtain ⟨k, hk, ⟨b, hb, hbcomp, hbdeg⟩, hfirst⟩ :=
    p1210_exists_first_degTwoCut R (M.componentOfClass down c) hi hnpiece
      hncomp hndeg
  have hbdown : b ∈ down := M.componentOfClass_subset down c hbcomp
  have hcompEq : M.componentOfAtomIn down ⟨b, hbdown⟩ =
      M.componentOfClass down c :=
    M.p1210_componentOfAtomIn_eq_componentOfClass c hbdown hbcomp
  have hno33A' : R.NoThirtyThreeA
      (M.componentOfAtomIn down ⟨b, hbdown⟩) := by
    rw [hcompEq]
    exact hno33A
  have hfirst' : R.FirstDegTwoCut k
      (M.componentOfAtomIn down ⟨b, hbdown⟩) := by
    rw [hcompEq]
    exact hfirst
  have hbrem : b ∈ (R.state k).remaining :=
    M.mem_remaining_of_mem_cut (R.isStep k hk)
      (R.invariants h.linePath h.acyclic h.regular h.topPorts h.bottomPorts
        hcTop (by omega : k ≤ R.length)).1 hb
  obtain ⟨j, hjk, himp⟩ :=
    p1210_exists_thirtyThreeA_of_degreeIn_eq_two_on_with_contact h R
      (by omega : k ≤ R.length) hbdown hbrem hbdeg hno33A' hfirst'
  refine ⟨b, hbcomp, j, by omega, ?_⟩
  intro hforest
  obtain ⟨p, hp, hpup, hov, hshape⟩ := himp hforest
  have hop : M.OvParent p b := M.ovParent_of_ovParentIn hov
  obtain ⟨line, hpLine, hbLine⟩ := M.p1210_commonLine_of_ovParent hop
  exact ⟨p, hp, hpup, hov, Or.inr hop,
    ⟨line, hbLine, hpLine⟩, hshape⟩

/-- The strongest immediate finite-output consequence of the joined local
argument in `Proposition1210`: a component carrying the supplied ov-cycle
either meets an actual `{33A}` output, or its earliest degree-two cut produces
an actual `{33A}` output containing an upper atom joined to an atom of this
component by an ov-segment on a real particle line.  `hforestTop` is the
remaining configuration-level forest sentence in the existing local argument;
`h.split.upIsForest` does not yet derive it. -/
theorem p1210_actual_component_output_dichotomy (M : RawIncidence)
    {hbond : M.BondOrientationWellFormed} {up down : Finset M.Atom}
    (h : M.p1210Hypotheses hbond up down) (c : M.BondComponent down)
    (theta : M.p1210OvCycle (M.componentOfClass down c))
    (R : M.p1210Run) (hfin : R.finalState.remaining = ∅)
    (hforestTop : ∀ i, i < R.length →
      M.p1210ForestTopIn up (R.state i)) :
    (∃ P ∈ M.p1210ActualThirtyThreeAPieces R,
      ∃ a ∈ P, a ∈ M.componentOfClass down c) ∨
    (∃ P ∈ M.p1210ActualThirtyThreeAPieces R,
      ∃ n ∈ M.componentOfClass down c, ∃ p ∈ P,
        p ∈ up ∧ M.OvAdjacent n p ∧
          ∃ line : M.Line,
            M.AtomOnLine n line ∧ M.AtomOnLine p line) := by
  classical
  by_cases hdirect : ∃ P ∈ M.p1210ActualThirtyThreeAPieces R,
      ∃ a ∈ P, a ∈ M.componentOfClass down c
  · exact Or.inl hdirect
  · have hno : R.NoThirtyThreeA (M.componentOfClass down c) := by
      intro i hi hshape a ha hacomp
      apply hdirect
      refine ⟨R.piece i, ?_, a, ha, hacomp⟩
      unfold p1210ActualThirtyThreeAPieces
      exact (M.mem_p1210ShapedPieces
        (p1210StepState R.length R.state)
        (p1210StepPiece R.length R.piece)
        M.PieceIsThirtyThreeA (R.piece i)).mpr
          ⟨⟨i, hi⟩, hshape, rfl⟩
    obtain ⟨n, hn, j, hj, hwitness⟩ :=
      p1210_exists_thirtyThreeA_of_ovCycle_on_with_contact
        h c theta R hfin hno
    obtain ⟨p, hp, hup, _, hadj, hline, hshape⟩ :=
      hwitness (hforestTop j hj)
    apply Or.inr
    refine ⟨R.piece j, ?_, n, hn, p, hp, hup, hadj, hline⟩
    unfold p1210ActualThirtyThreeAPieces
    exact (M.mem_p1210ShapedPieces
      (p1210StepState R.length R.state)
      (p1210StepPiece R.length R.piece)
      M.PieceIsThirtyThreeA (R.piece j)).mpr
        ⟨⟨j, hj⟩, hshape, rfl⟩

end RawIncidence
end Boltzmann.Molecule
