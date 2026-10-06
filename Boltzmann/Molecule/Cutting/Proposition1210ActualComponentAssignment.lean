module

public import Boltzmann.Molecule.Cutting.Proposition1210PhaseForest
public import Boltzmann.Molecule.Cutting.Proposition1210MarkedSubset
public import Boltzmann.Molecule.Cutting.Proposition1210CycleRealization
public import Boltzmann.Molecule.LineCollisionGraph
public import Mathlib.Data.List.Chain

/-!
# Actual cyclic-component assignment for Proposition 12.10

The contact proof uses the legal-run forest repair rather than the earlier
surviving-focus interface. The final charge is against the actual output set
of this same numbered UP run. No configuration-level forest or final count is
added as an assumption.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

variable {M : RawIncidence}

/-- The strengthened turning step, with its actual ov-parent contact retained,
now consumes the phase-Sq result and needs no `p1210ForestTopIn`. -/
theorem p1210_exists_thirtyThreeA_of_turning_step_on_actual_with_contact
    {hbond : M.BondOrientationWellFormed} {up down : Finset M.Atom}
    (h : M.p1210Hypotheses hbond up down)
    (R : M.p1210Run) {i k : ℕ} (hik : i < k) (hk : k ≤ R.length)
    {n : M.Atom} (hn : n ∈ down)
    (hno33A : R.NoThirtyThreeA (M.componentOfAtomIn down ⟨n, hn⟩))
    (hfirst : R.FirstDegTwoCut k (M.componentOfAtomIn down ⟨n, hn⟩))
    (hnrem : n ∈ (R.state (i + 1)).remaining)
    (hbefore : M.degreeIn (R.state i).remaining n ≠ 2)
    (hafterDeg : M.degreeIn (R.state (i + 1)).remaining n = 2) :
    ∃ p ∈ R.piece i, p ∈ up ∧
      M.OvParentIn (R.state i).remaining p n ∧
      M.PieceIsThirtyThreeA (R.state i).remaining (R.piece i) := by
  have hi : i < R.length := by omega
  obtain ⟨_, _, _, hshape⟩ :=
    M.p1210_exists_thirtyThreeA_of_turning_step_on_actual h R hik hk hn
      hno33A hfirst hnrem hbefore hafterDeg
  have hmono :=
    (R.invariants h.linePath h.acyclic h.regular h.topPorts h.bottomPorts
      (M.p1210_noCTopFixedEnd_of_isFull h.split.full)
      (by omega : i ≤ R.length)).2
  have hnrem₀ : n ∈ (R.state i).remaining :=
    (R.isStep i hi).remaining_subset hnrem
  have hge : 2 ≤ M.degreeIn (R.state i).remaining n :=
    M.two_le_degreeIn_of_monoProperty h.linePath h.acyclic h.regular
      h.topPorts h.bottomPorts hmono hnrem₀
  have hdrop : M.degreeIn (R.state (i + 1)).remaining n <
      M.degreeIn (R.state i).remaining n := by omega
  obtain ⟨p, hp, _, hov⟩ := M.p1210_exists_ovAdjacent_cut_atom
    h.linePath h.regular (R.isStep i hi) hnrem hdrop
  have hadj : M.OvAdjacent n p := by
    rcases hov with hov | hov
    · exact Or.inl (M.ovParent_of_ovParentIn hov)
    · exact Or.inr (M.ovParent_of_ovParentIn hov)
  have hnotcomp : p ∉ M.componentOfAtomIn down ⟨n, hn⟩ :=
    hno33A i hi hshape p hp
  have hpup : p ∈ up :=
    M.p1210_mem_up_of_ovAdjacent h.linePath h.split hn hadj hnotcomp
  exact ⟨p, hp, hpup,
    M.p1210_ovParentIn_of_mem_up h.linePath h.split hn hpup hov, hshape⟩

/-- The first degree-two cut creates a contacted actual `{33A}` output with
no selected-index forest implication. -/
theorem p1210_exists_thirtyThreeA_of_degreeIn_eq_two_on_actual_with_contact
    {hbond : M.BondOrientationWellFormed} {up down : Finset M.Atom}
    (h : M.p1210Hypotheses hbond up down)
    (R : M.p1210Run) {k : ℕ} (hk : k ≤ R.length)
    {n : M.Atom} (hn : n ∈ down)
    (hnrem : n ∈ (R.state k).remaining)
    (hdeg : M.degreeIn (R.state k).remaining n = 2)
    (hno33A : R.NoThirtyThreeA (M.componentOfAtomIn down ⟨n, hn⟩))
    (hfirst : R.FirstDegTwoCut k (M.componentOfAtomIn down ⟨n, hn⟩)) :
    ∃ i, i < k ∧
      ∃ p ∈ R.piece i, p ∈ up ∧
        M.OvParentIn (R.state i).remaining p n ∧
        M.PieceIsThirtyThreeA (R.state i).remaining (R.piece i) := by
  obtain ⟨i, hik, hnrem', hbefore, hafterDeg⟩ :=
    p1210_exists_turning_step_on_of_isFull h.split.full h.topPorts
      h.bottomPorts R hk hnrem hdeg
  exact ⟨i, hik,
    M.p1210_exists_thirtyThreeA_of_turning_step_on_actual_with_contact
      h R hik hk hn hno33A hfirst hnrem' hbefore hafterDeg⟩

/-- The actual cycle proof retains its selected down atom, upper cut atom,
oriented ov-contact, and genuine common particle line. -/
theorem p1210_exists_thirtyThreeA_of_ovCycle_on_actual_with_contact
    {hbond : M.BondOrientationWellFormed} {up down : Finset M.Atom}
    (h : M.p1210Hypotheses hbond up down)
    (c : M.BondComponent down)
    (theta : M.p1210OvCycle (M.componentOfClass down c))
    (R : M.p1210Run) (hfin : R.finalState.remaining = ∅)
    (hno33A : R.NoThirtyThreeA (M.componentOfClass down c)) :
    ∃ n ∈ M.componentOfClass down c, ∃ j, j < R.length ∧
      ∃ p ∈ R.piece j, p ∈ up ∧
        M.OvParentIn (R.state j).remaining p n ∧
        M.OvAdjacent n p ∧
        (∃ line : M.Line,
          M.AtomOnLine n line ∧ M.AtomOnLine p line) ∧
        M.PieceIsThirtyThreeA (R.state j).remaining (R.piece j) := by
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
  obtain ⟨j, hjk, p, hp, hpup, hov, hshape⟩ :=
    M.p1210_exists_thirtyThreeA_of_degreeIn_eq_two_on_actual_with_contact
      h R (by omega : k ≤ R.length) hbdown hbrem hbdeg hno33A' hfirst'
  have hop : M.OvParent p b := M.ovParent_of_ovParentIn hov
  obtain ⟨line, hpLine, hbLine⟩ := M.p1210_commonLine_of_ovParent hop
  exact ⟨b, hbcomp, j, by omega, p, hp, hpup, hov, Or.inr hop,
    ⟨line, hbLine, hpLine⟩, hshape⟩

/-- A selected cyclic down component contacts an actual `{33A}` output,
either by sharing an atom or along one original particle line. -/
theorem p1210_actual_component_output_dichotomy_unconditional
    {hbond : M.BondOrientationWellFormed} {up down : Finset M.Atom}
    (h : M.p1210Hypotheses hbond up down)
    (c : M.BondComponent down)
    (hcyc : M.IsCyclic hbond (M.componentOfClass down c))
    (R : M.p1210Run) (hfin : R.finalState.remaining = ∅) :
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
    obtain ⟨n, hn, j, hj, p, hp, hup, _hov, hadj, hline, hshape⟩ :=
      M.p1210_exists_thirtyThreeA_of_ovCycle_on_actual_with_contact h c
        (M.p1210OvCycleOfCyclicComponent h c hcyc) R hfin hno
    apply Or.inr
    refine ⟨R.piece j, ?_, n, hn, p, hp, hup, hadj, hline⟩
    unfold p1210ActualThirtyThreeAPieces
    exact (M.mem_p1210ShapedPieces
      (p1210StepState R.length R.state)
      (p1210StepPiece R.length R.piece)
      M.PieceIsThirtyThreeA (R.piece j)).mpr
        ⟨⟨j, hj⟩, hshape, rfl⟩

/-- Two different atoms of an original, complete particle line are ordered
by the parent relation.  This is the original-line traversal argument of
`EnabledNextCollisionAtomUnique`, copied locally because that lemma is private
there. -/
private theorem p1210_precedes_or_precedes_of_same_line
    (hpath : M.LinePathWellFormed) (line : M.Line)
    (first second : M.Atom)
    (firstOn : M.AtomOnLine first line)
    (secondOn : M.AtomOnLine second line) (different : first ≠ second) :
    M.Precedes first second ∨ M.Precedes second first := by
  classical
  have nonemptyBottom : M.edgeForm (hpath.lineEnds.bottomEndOf line).1 ≠
      .emptyEnd := by
    intro emptyBottom
    have member : first ∈ M.atomsOnLine line :=
      (M.mem_atomsOnLine line first).mpr firstOn
    rw [M.atomsOnLine_eq_empty_of_bottom_emptyEnd hpath line emptyBottom] at member
    exact Finset.notMem_empty first member
  obtain ⟨_, _, walk, _, _, exhaustive⟩ :=
    hpath.exists_traversal_of_bottom_not_emptyEnd line nonemptyBottom
  have firstMem : first ∈ walk.atoms := List.mem_toFinset.mp
    (M.atomsOnLine_subset_traversal_atoms hpath line walk exhaustive
      ((M.mem_atomsOnLine line first).mpr firstOn))
  have secondMem : second ∈ walk.atoms := List.mem_toFinset.mp
    (M.atomsOnLine_subset_traversal_atoms hpath line walk exhaustive
      ((M.mem_atomsOnLine line second).mpr secondOn))
  have chain : walk.atoms.IsChain (Relation.TransGen M.Child) :=
    walk.atoms_isChain_child.imp (fun _ _ step => Relation.TransGen.single step)
  have pairwise : walk.atoms.Pairwise (Relation.TransGen M.Child) :=
    List.isChain_iff_pairwise.mp chain
  obtain ⟨firstIndex, firstReader⟩ := List.mem_iff_get.mp firstMem
  obtain ⟨secondIndex, secondReader⟩ := List.mem_iff_get.mp secondMem
  rcases lt_trichotomy firstIndex secondIndex with earlier | equal | later
  · apply Or.inl
    apply (M.precedes_iff_transGen_child first second).mpr
    simpa only [firstReader, secondReader] using pairwise.rel_get_of_lt earlier
  · exact False.elim (different (firstReader.symm.trans
      ((congrArg walk.atoms.get equal).trans secondReader)))
  · apply Or.inr
    apply (M.precedes_iff_transGen_child second first).mpr
    simpa only [firstReader, secondReader] using pairwise.rel_get_of_lt later

/-- Proposition 12.10(ii) makes `down` descendant-closed. Consequently two
down atoms on one *original* particle line are joined by an actual chain of
down bonds. This supplies precisely the Remark 10.5(i) fact needed for this
special carrier, with the original `BondComponent down` quotient. -/
theorem p1210_down_sameLine_connected
    {hbond : M.BondOrientationWellFormed} {up down : Finset M.Atom}
    (h : M.p1210Hypotheses hbond up down)
    (line : M.Line) (first second : M.AtomIn down)
    (hfirst : M.AtomOnLine first.1 line)
    (hsecond : M.AtomOnLine second.1 line) :
    M.SameBondComponentWithin down first second := by
  have hclosed : ∀ x y : M.Atom, y ∈ down → M.Precedes x y → x ∈ down :=
    fun _ _ hy hprec => h.split.mem_down_of_precedes hy hprec
  by_cases heq : first.1 = second.1
  · have hsub : first = second := Subtype.ext heq
    subst second
    exact Relation.EqvGen.refl _
  rcases M.p1210_precedes_or_precedes_of_same_line h.linePath line
    first.1 second.1 hfirst hsecond heq with hprec | hprec
  · obtain ⟨_, hsame⟩ := M.p1210_sameBondComponent_of_chain hclosed
      second.2 hprec.to_reflTransGen
    exact hsame
  · obtain ⟨_, hsame⟩ := M.p1210_sameBondComponent_of_chain hclosed
      first.2 hprec.to_reflTransGen
    exact Relation.EqvGen.symm _ _ hsame

/-- An original particle line intersects at most one original induced-bond
component of `down`. No refined quotient or extra Remark 10.5 assumption is
used. -/
theorem p1210_down_component_unique_of_common_line
    {hbond : M.BondOrientationWellFormed} {up down : Finset M.Atom}
    (h : M.p1210Hypotheses hbond up down)
    {c d : M.BondComponent down} {n m : M.Atom} {line : M.Line}
    (hn : n ∈ M.componentOfClass down c)
    (hm : m ∈ M.componentOfClass down d)
    (hnLine : M.AtomOnLine n line)
    (hmLine : M.AtomOnLine m line) : c = d := by
  have hnDown : n ∈ down := M.componentOfClass_subset down c hn
  have hmDown : m ∈ down := M.componentOfClass_subset down d hm
  have hsame : M.SameBondComponentWithin down
      ⟨n, hnDown⟩ ⟨m, hmDown⟩ :=
    M.p1210_down_sameLine_connected h line ⟨n, hnDown⟩ ⟨m, hmDown⟩
      hnLine hmLine
  have hclasses : M.atomBondComponent down ⟨n, hnDown⟩ =
      M.atomBondComponent down ⟨m, hmDown⟩ :=
    (M.bondComponentMk_eq_iff down _ _).mpr hsame
  have hc : M.atomBondComponent down ⟨n, hnDown⟩ = c := by
    obtain ⟨_, hc⟩ := (M.mem_componentOfClass down c n).mp hn
    exact hc
  have hd : M.atomBondComponent down ⟨m, hmDown⟩ = d := by
    obtain ⟨_, hd⟩ := (M.mem_componentOfClass down d m).mp hm
    exact hd
  exact hc.symm.trans (hclasses.trans hd)

/-- The actual original particle lines meeting atoms of one output piece. -/
noncomputable def p1210LinesOfPiece (M : RawIncidence)
    (P : Finset M.Atom) : Finset M.Line :=
  P.biUnion M.linesAtAtom

/-- A genuine `{33A}` output has two atoms, each on exactly two particle
lines, so no more than four original lines meet that output. -/
theorem p1210_actual_thirtyThreeA_lines_le_four
    {hbond : M.BondOrientationWellFormed} {up down : Finset M.Atom}
    (h : M.p1210Hypotheses hbond up down) (R : M.p1210Run)
    {P : Finset M.Atom} (hP : P ∈ M.p1210ActualThirtyThreeAPieces R) :
    (M.p1210LinesOfPiece P).card ≤ 4 := by
  classical
  obtain ⟨i, hshape, hpiece⟩ :=
    (M.mem_p1210ShapedPieces
      (p1210StepState R.length R.state)
      (p1210StepPiece R.length R.piece)
      M.PieceIsThirtyThreeA P).mp hP
  obtain ⟨m, n, _hne, hpair, _⟩ := hshape.2
  have hPpair : P = {m, n} := hpiece.symm.trans hpair
  have hcard := Finset.card_union_le (M.linesAtAtom m) (M.linesAtAtom n)
  rw [M.card_linesAtAtom h.linePath h.topPorts h.bottomPorts m,
    M.card_linesAtAtom h.linePath h.topPorts h.bottomPorts n] at hcard
  have hle : (M.linesAtAtom m ∪ M.linesAtAtom n).card ≤ 4 := by omega
  simpa [p1210LinesOfPiece, hPpair] using hle

/-- The common direct/indirect conclusion for one cyclic lower component:
an actual `{33A}` piece occupies an original line meeting an atom of that
component. This retains the line needed for the fourfold fibre count. -/
theorem p1210_actual_cyclic_component_contacts_output
    {hbond : M.BondOrientationWellFormed} {up down : Finset M.Atom}
    (h : M.p1210Hypotheses hbond up down)
    (R : M.p1210Run) (hfin : R.finalState.remaining = ∅)
    (c : M.BondComponent down)
    (hcyc : M.IsCyclic hbond (M.componentOfClass down c)) :
    ∃ P ∈ M.p1210ActualThirtyThreeAPieces R,
      ∃ line ∈ M.p1210LinesOfPiece P,
        ∃ n ∈ M.componentOfClass down c, M.AtomOnLine n line := by
  classical
  rcases M.p1210_actual_component_output_dichotomy_unconditional
    h c hcyc R hfin with hdirect | hindirect
  · obtain ⟨P, hP, a, haP, haComp⟩ := hdirect
    have hcard := M.card_linesAtAtom h.linePath h.topPorts h.bottomPorts a
    have hpos : 0 < (M.linesAtAtom a).card := by omega
    obtain ⟨line, hline⟩ := Finset.card_pos.mp hpos
    have hPline : line ∈ M.p1210LinesOfPiece P :=
      Finset.mem_biUnion.mpr ⟨a, haP, hline⟩
    exact ⟨P, hP, line, hPline, a, haComp,
      (M.mem_linesAtAtom a line).mp hline⟩
  · obtain ⟨P, hP, n, hnComp, p, hpP, _hpUp, _hadj, line,
        hnLine, hpLine⟩ := hindirect
    have hPline : line ∈ M.p1210LinesOfPiece P :=
      Finset.mem_biUnion.mpr ⟨p, hpP,
        (M.mem_linesAtAtom p line).mpr hpLine⟩
    exact ⟨P, hP, line, hPline, n, hnComp, hnLine⟩

/-- Actual component-to-output and component-to-contact-line functions,
chosen only after proving a witness for every cyclic component. -/
theorem p1210_exists_actual_cyclic_component_assignment
    {hbond : M.BondOrientationWellFormed} {up down : Finset M.Atom}
    (h : M.p1210Hypotheses hbond up down)
    (R : M.p1210Run) (hfin : R.finalState.remaining = ∅) :
    ∃ assign : {c : M.BondComponent down //
        M.IsCyclic hbond (M.componentOfClass down c)} → Finset M.Atom,
      ∃ line : {c : M.BondComponent down //
          M.IsCyclic hbond (M.componentOfClass down c)} → M.Line,
        ∀ c,
          assign c ∈ M.p1210ActualThirtyThreeAPieces R ∧
          line c ∈ M.p1210LinesOfPiece (assign c) ∧
          ∃ n ∈ M.componentOfClass down c.1,
            M.AtomOnLine n (line c) := by
  classical
  let CyclicDown :=
    {c : M.BondComponent down //
      M.IsCyclic hbond (M.componentOfClass down c)}
  let outputs := M.p1210ActualThirtyThreeAPieces R
  have witness : ∀ c : CyclicDown,
      ∃ P ∈ outputs, ∃ line ∈ M.p1210LinesOfPiece P,
        ∃ n ∈ M.componentOfClass down c.1, M.AtomOnLine n line := by
    intro c
    exact M.p1210_actual_cyclic_component_contacts_output h R hfin c.1 c.2
  let assign : CyclicDown → Finset M.Atom :=
    fun c => Classical.choose (witness c)
  have chosen (c : CyclicDown) :
      assign c ∈ outputs ∧
      ∃ line ∈ M.p1210LinesOfPiece (assign c),
        ∃ n ∈ M.componentOfClass down c.1, M.AtomOnLine n line :=
    Classical.choose_spec (witness c)
  let line : CyclicDown → M.Line :=
    fun c => Classical.choose ((chosen c).2)
  have lineSpec (c : CyclicDown) :
      line c ∈ M.p1210LinesOfPiece (assign c) ∧
      ∃ n ∈ M.componentOfClass down c.1, M.AtomOnLine n (line c) :=
    Classical.choose_spec ((chosen c).2)
  exact ⟨assign, line, fun c => ⟨(chosen c).1, (lineSpec c).1,
    (lineSpec c).2⟩⟩

/-- The actual full-run `{33A}` pieces receive all cyclic components of
`down`, with at most four components assigned to each piece.  The assignment
and its contact line are selected from the proved concrete witness above;
fiber injectivity is the original down-line component uniqueness, and the
four slots are the two lines at each of the output's two atoms. -/
theorem p1210_actual_cyclicComponentNumber_le_four_mul_thirtyThreeA
    {hbond : M.BondOrientationWellFormed} {up down : Finset M.Atom}
    (h : M.p1210Hypotheses hbond up down)
    (R : M.p1210Run) (hfin : R.finalState.remaining = ∅) :
    M.cyclicComponentNumber hbond down ≤
      4 * (M.p1210ActualThirtyThreeAPieces R).card := by
  classical
  let CyclicDown :=
    {c : M.BondComponent down //
      M.IsCyclic hbond (M.componentOfClass down c)}
  let outputs := M.p1210ActualThirtyThreeAPieces R
  obtain ⟨assign, line, hassign⟩ :=
    M.p1210_exists_actual_cyclic_component_assignment h R hfin
  have hcard : (Finset.univ : Finset CyclicDown).card ≤ 4 * outputs.card := by
    refine Finset.card_le_mul_card_image_of_maps_to (f := assign)
      (t := outputs) ?_ 4 ?_
    · intro c _
      exact (hassign c).1
    · intro P hP
      have hfiber :
          ((Finset.univ : Finset CyclicDown).filter
            fun c => assign c = P).card ≤
          (M.p1210LinesOfPiece P).card := by
        refine Finset.card_le_card_of_injOn line ?_ ?_
        · intro c hc
          have hcP : assign c = P := (Finset.mem_filter.mp hc).2
          simpa only [hcP, Finset.mem_coe] using (hassign c).2.1
        · intro c₁ _ c₂ _ hline
          obtain ⟨n₁, hn₁, hn₁Line⟩ := (hassign c₁).2.2
          obtain ⟨n₂, hn₂, hn₂Line⟩ := (hassign c₂).2.2
          have hn₂Line' : M.AtomOnLine n₂ (line c₁) :=
            hline.symm ▸ hn₂Line
          apply Subtype.ext
          exact M.p1210_down_component_unique_of_common_line h hn₁ hn₂
            hn₁Line hn₂Line'
      exact hfiber.trans (M.p1210_actual_thirtyThreeA_lines_le_four h R hP)
  have hcyclic : M.cyclicComponentNumber hbond down =
      (Finset.univ : Finset CyclicDown).card := by
    unfold cyclicComponentNumber
    simp only [Finset.card_univ, CyclicDown, Fintype.card_subtype]
  rw [hcyclic]
  exact hcard

/-- The real-valued form consumed by Proposition 12.11's printed
`#cyc.comp(MD)/4 ≤ #{33A}` estimate. It is cast from the stronger integer
inequality; no natural-number floor division is used. -/
theorem p1210_actual_cyclicComponentNumber_div_four_le_thirtyThreeA_real
    {hbond : M.BondOrientationWellFormed} {up down : Finset M.Atom}
    (h : M.p1210Hypotheses hbond up down)
    (R : M.p1210Run) (hfin : R.finalState.remaining = ∅) :
    (M.cyclicComponentNumber hbond down : ℝ) / 4 ≤
      (M.p1210ActualThirtyThreeAPieces R).card := by
  have hnat :=
    M.p1210_actual_cyclicComponentNumber_le_four_mul_thirtyThreeA h R hfin
  have hcast : (M.cyclicComponentNumber hbond down : ℝ) ≤
      4 * (M.p1210ActualThirtyThreeAPieces R).card := by
    exact_mod_cast hnat
  linarith

end
end Boltzmann.Molecule.RawIncidence
