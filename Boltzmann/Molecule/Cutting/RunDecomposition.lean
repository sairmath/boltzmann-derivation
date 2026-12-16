module

public import Boltzmann.Molecule.Cutting.UpRunSequence
public import Boltzmann.Molecule.Cutting.Prop122Three

/-!
# Decomposing an execution of UP at a chosen step

Auxiliary facts about recorded executions `ToyUpRun` used by the proof of
Proposition 12.2(4): an execution splits at any position into two
executions; the first step satisfying a predicate can be located; the first
step at which a given port becomes a fixed end cuts a single atom lying on
that port's segment; and the pieces of an execution are the pieces of its
two halves.  The comparability of two atoms of an intact segment from a top
port complements the bottom-port version of `Prop122Three`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

attribute [local instance] Classical.propDecidable

/-! ## Executions split at any step -/

theorem ToyUpRun.append_iff (M : RawIncidence) {st fin : UpState M}
    (l₁ l₂ : List (UpState M × Finset M.Atom)) :
    M.ToyUpRun st (l₁ ++ l₂) fin ↔
      ∃ mid : UpState M, M.ToyUpRun st l₁ mid ∧ M.ToyUpRun mid l₂ fin := by
  constructor
  · intro h
    induction l₁ generalizing st with
    | nil => exact ⟨st, ToyUpRun.nil st, h⟩
    | cons e rest ih =>
        cases h with
        | cons hstep hrest =>
            obtain ⟨mid, h₁, h₂⟩ := ih hrest
            exact ⟨mid, ToyUpRun.cons hstep h₁, h₂⟩
  · rintro ⟨mid, h₁, h₂⟩
    induction h₁ with
    | nil => exact h₂
    | cons hstep _ ih => exact ToyUpRun.cons hstep (ih h₂)

theorem ToyUpRun.cons_iff (M : RawIncidence) {st fin : UpState M}
    (e : UpState M × Finset M.Atom) (rest : List (UpState M × Finset M.Atom)) :
    M.ToyUpRun st (e :: rest) fin ↔
      e.1 = st ∧ ∃ st' : UpState M, M.UpStep st e.2 st' ∧ M.ToyUpRun st' rest fin := by
  constructor
  · intro h
    cases h with
    | cons hstep hrest => exact ⟨rfl, _, hstep, hrest⟩
  · rintro ⟨he, st', hstep, hrest⟩
    obtain ⟨st₀, A⟩ := e
    simp only at he
    subst he
    exact ToyUpRun.cons hstep hrest

/-- The invariants hold at the final state of an execution. -/
theorem ToyUpRun.final_invariant (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {st fin : UpState M}
    {steps : List (UpState M × Finset M.Atom)} (hrun : M.ToyUpRun st steps fin)
    (hinv : M.UpInvariant st) (hmono : M.MonoProperty st) :
    M.UpInvariant fin ∧ M.MonoProperty fin := by
  induction hrun with
  | nil => exact ⟨hinv, hmono⟩
  | cons hstep _ ih =>
      exact ih (hstep.upInvariant hinv)
        (M.monoProperty_step hpath hacyclic hreg htop hbottom hstep hinv hmono)

/-- The surviving set only shrinks along an execution. -/
theorem ToyUpRun.remaining_subset (M : RawIncidence) {st fin : UpState M}
    {steps : List (UpState M × Finset M.Atom)} (hrun : M.ToyUpRun st steps fin) :
    fin.remaining ⊆ st.remaining := by
  induction hrun with
  | nil => exact fun x hx => hx
  | cons hstep _ ih => exact ih.trans hstep.remaining_subset

/-! ## Locating the first step satisfying a predicate -/

/-- A list with a positive count of entries satisfying a predicate splits at
the first such entry. -/
theorem exists_first_of_count_pos (M : RawIncidence)
    (P : Finset M.Atom → Finset M.Atom → Prop)
    (steps : List (UpState M × Finset M.Atom)) (hpos : 1 ≤ M.toyUpCount P steps) :
    ∃ (pre : List (UpState M × Finset M.Atom)) (e : UpState M × Finset M.Atom)
      (post : List (UpState M × Finset M.Atom)),
      steps = pre ++ e :: post ∧ P e.1.remaining e.2 ∧
        ∀ e' ∈ pre, ¬ P e'.1.remaining e'.2 := by
  classical
  induction steps with
  | nil => simp [toyUpCount] at hpos
  | cons e rest ih =>
      by_cases he : P e.1.remaining e.2
      · exact ⟨[], e, rest, rfl, he, by simp⟩
      · have hrest : 1 ≤ M.toyUpCount P rest := by
          obtain ⟨st, A⟩ := e
          rw [toyUpCount_cons, ite_eq_right he] at hpos
          omega
        obtain ⟨pre, e', post, hsteps, hP, hpre⟩ := ih hrest
        refine ⟨e :: pre, e', post, by rw [hsteps]; rfl, hP, ?_⟩
        intro e'' he''
        rcases List.mem_cons.mp he'' with rfl | h
        · exact he
        · exact hpre e'' h

/-- Along an execution without `{33}` pieces starting without degree-2
atoms, no state has a degree-2 atom. -/
theorem ToyUpRun.noDegreeTwo_of_no33 (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hconn : M.IsOvConnected Finset.univ) {st fin : UpState M}
    {steps : List (UpState M × Finset M.Atom)} (hrun : M.ToyUpRun st steps fin)
    (hinv : M.UpInvariant st) (hmono : M.MonoProperty st)
    (hno2 : ∀ a ∈ st.remaining, M.degreeIn st.remaining a ≠ 2)
    (hno33 : ∀ e ∈ steps, ¬ M.PieceIsThirtyThree e.1.remaining e.2) :
    (∀ e ∈ steps, ∀ a ∈ e.1.remaining, M.degreeIn e.1.remaining a ≠ 2) ∧
      ∀ a ∈ fin.remaining, M.degreeIn fin.remaining a ≠ 2 := by
  induction hrun with
  | nil => exact ⟨by simp, hno2⟩
  | @cons st st' fin A steps hstep _ ih =>
      have hhead : ¬ M.PieceIsThirtyThree st.remaining A := hno33 (st, A) (by simp)
      have hno2' := M.noDegreeTwo_step hpath hacyclic hreg htop hbottom h104 hconn hstep hinv
        hmono hhead hno2
      have ih' := ih (hstep.upInvariant hinv)
        (M.monoProperty_step hpath hacyclic hreg htop hbottom hstep hinv hmono) hno2'
        (fun e he => hno33 e (List.mem_cons_of_mem _ he))
      refine ⟨?_, ih'.2⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | h
      · exact hno2
      · exact ih'.1 e h

/-! ## The first step at which a port becomes a fixed end -/

/-- If a port is not fixed at the start and fixed at the end of an execution,
some step turns it fixed: the port's atom survives the step, and the step's cut
is nonempty. -/
theorem ToyUpRun.exists_fixing_step (M : RawIncidence) {st fin : UpState M}
    {steps : List (UpState M × Finset M.Atom)} (hrun : M.ToyUpRun st steps fin)
    {f : M.Port} (hmem : M.portAtom f ∈ fin.remaining)
    (hstart : M.portForm st.remaining f ≠ .nonemptyEnd .fixed)
    (hend : M.portForm fin.remaining f = .nonemptyEnd .fixed) :
    ∃ (pre : List (UpState M × Finset M.Atom)) (stj : UpState M) (A : Finset M.Atom)
      (post : List (UpState M × Finset M.Atom)),
      steps = pre ++ (stj, A) :: post ∧
        M.portForm stj.remaining f ≠ .nonemptyEnd .fixed ∧
        M.portForm (stj.remaining \ A) f = .nonemptyEnd .fixed ∧
        M.portAtom f ∈ stj.remaining \ A := by
  induction hrun with
  | nil => exact absurd hend hstart
  | @cons st st' fin A steps hstep htail ih =>
      by_cases hfix : M.portForm st'.remaining f = .nonemptyEnd .fixed
      · refine ⟨[], st, A, steps, rfl, hstart, ?_, ?_⟩
        · rw [← hstep.remaining_eq_sdiff]; exact hfix
        · rw [← hstep.remaining_eq_sdiff]; exact htail.remaining_subset M hmem
      · obtain ⟨pre, stj, A', post, hsteps, h₁, h₂, h₃⟩ := ih hmem hfix hend
        exact ⟨(st, A) :: pre, stj, A', post, by rw [hsteps]; rfl, h₁, h₂, h₃⟩

/-! ## The pieces of the two halves of an execution -/

theorem upRunPieces_append (M : RawIncidence) (l₁ l₂ : List (UpState M × Finset M.Atom)) :
    M.upRunPieces (l₁ ++ l₂) = M.upRunPieces l₁ ++ M.upRunPieces l₂ := by
  classical
  induction l₁ with
  | nil => simp [upRunPieces]
  | cons e rest ih =>
      obtain ⟨st, A⟩ := e
      by_cases hA : A = ∅
      · simp [upRunPieces, hA, ih]
      · simp [upRunPieces, hA, ih]

theorem upRunPieces_cons_of_ne (M : RawIncidence) (st : UpState M) {A : Finset M.Atom}
    (hA : A ≠ ∅) (rest : List (UpState M × Finset M.Atom)) :
    M.upRunPieces ((st, A) :: rest) =
      (CutComponent.remainderOf M st.remaining).piece A :: M.upRunPieces rest := by
  simp [upRunPieces, hA]

theorem mem_upRunPieces_of_mem (M : RawIncidence) {steps : List (UpState M × Finset M.Atom)}
    {st : UpState M} {A : Finset M.Atom} (h : (st, A) ∈ steps) (hA : A ≠ ∅) :
    (CutComponent.remainderOf M st.remaining).piece A ∈ M.upRunPieces steps := by
  classical
  induction steps with
  | nil => simp at h
  | cons e rest ih =>
      obtain ⟨st', A'⟩ := e
      rcases List.mem_cons.mp h with hEq | hmem
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        rw [M.upRunPieces_cons_of_ne st hA]
        exact List.mem_cons_self
      · by_cases hA' : A' = ∅
        · simp only [upRunPieces, hA', ite_true]
          exact ih hmem
        · rw [M.upRunPieces_cons_of_ne st' hA']
          exact List.mem_cons_of_mem _ (ih hmem)

/-! ## Comparability from a top port -/

/-- Every other atom of the maximal ov-segment carried by a top port lies
above that port's atom, or below it and is then seen from the serial bottom
port of the same segment at that atom. -/
theorem seesAtom_or_serial_of_top (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) {p : M.Port} (hside : M.portSide p = .top)
    {b : M.Atom} (hb : b ∈ M.segmentAtoms (M.portEdge p)) (hne : b ≠ M.portAtom p) :
    M.SeesAtom p b ∨ ∃ p' : M.Port, M.portAtom p' = M.portAtom p ∧
      M.portSide p' = .bottom ∧
      M.SameMaximalOvSegment (M.portEdge p) (M.portEdge p') ∧ M.SeesAtom p' b := by
  classical
  cases hkind : M.atomKind (M.portAtom p) with
  | C => exact Or.inl (M.seesAtom_of_cAtom_top hpath hside hkind hb hne)
  | O =>
      set q := M.serialPartner hpath p with hq
      have hser : M.SerialPortsAt p q := M.serialPortsAt_serialPartner hpath p
      have hqatom : M.portAtom q = M.portAtom p := hser.1.symm
      have hqside : M.portSide q = .bottom :=
        Side.eq_of_ne_of_ne hser.2.1 (by rw [hside]; exact fun h => Side.noConfusion h)
      have hsame : M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q) :=
        M.sameMaximalOvSegment_of_serialPortsAt hkind hser
      have hb' : b ∈ M.segmentAtoms (M.portEdge q) := by
        rwa [← M.segmentAtoms_congr hsame]
      have hne' : b ≠ M.portAtom q := by rw [hqatom]; exact hne
      rcases M.seesAtom_or_serial_of_bottom hpath hqside hb' hne' with hsees |
        ⟨p', hp'atom, hp'side, hp'same, hp'sees⟩
      · exact Or.inr ⟨q, hqatom, hqside, hsame, hsees⟩
      · -- the top port of the atom on this line is `p` itself
        have hline : M.lineOfEdge (M.portEdge p') = M.lineOfEdge (M.portEdge p) := by
          have h₁ := M.lineOfEdge_eq_of_sameMaximalOvSegment hp'same
          have h₂ := M.lineOfEdge_eq_of_sameMaximalOvSegment hsame
          rw [← h₁, ← h₂]
        have hEq : p' = p := M.port_eq_of_same_atom_side_line hpath hacyclic
          (hp'atom.trans hqatom) (hp'side.trans hside.symm) hline
        subst hEq
        exact Or.inl hp'sees

/-- An atom of the maximal ov-segment carried by a port of another atom
carries a port of that segment from which the other atom is seen. -/
theorem exists_port_seesAtom_of_mem_segmentAtoms (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) {f : M.Port} {b : M.Atom}
    (hb : b ∈ M.segmentAtoms (M.portEdge f)) (hne : b ≠ M.portAtom f) :
    ∃ q : M.Port, M.portAtom q = b ∧ M.SameMaximalOvSegment (M.portEdge f) (M.portEdge q) ∧
      M.SeesAtom q (M.portAtom f) := by
  cases hside : M.portSide f with
  | bottom =>
      rcases M.seesAtom_or_serial_of_bottom hpath hside hb hne with hsees |
        ⟨f', hf'atom, hf'side, hf'same, hf'sees⟩
      · obtain ⟨q, hqatom, _, hqsame, hqsees⟩ := M.exists_top_port_of_seesAtom_bottom hside hsees
        exact ⟨q, hqatom, hqsame, hqsees⟩
      · obtain ⟨q, hqatom, _, hqsame, hqsees⟩ := M.exists_bottom_port_of_seesAtom_top hf'side hf'sees
        refine ⟨q, hqatom, hf'same.trans hqsame, ?_⟩
        rw [hf'atom] at hqsees
        exact hqsees
  | top =>
      rcases M.seesAtom_or_serial_of_top hpath hacyclic hside hb hne with hsees |
        ⟨f', hf'atom, hf'side, hf'same, hf'sees⟩
      · obtain ⟨q, hqatom, _, hqsame, hqsees⟩ := M.exists_bottom_port_of_seesAtom_top hside hsees
        exact ⟨q, hqatom, hqsame, hqsees⟩
      · obtain ⟨q, hqatom, _, hqsame, hqsees⟩ := M.exists_top_port_of_seesAtom_bottom hf'side hf'sees
        refine ⟨q, hqatom, hf'same.trans hqsame, ?_⟩
        rw [hf'atom] at hqsees
        exact hqsees

end Boltzmann.Molecule.RawIncidence
