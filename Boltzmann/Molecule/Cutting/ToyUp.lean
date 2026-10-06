module

public import Boltzmann.Molecule.Cutting.FourCount

/-!
# Definition 11.10 and Proposition 11.12(1)--(2): the toy UP algorithm

Locked source: arXiv:2408.07818v3, printed pages 108--110.

This module reuses `UpState`, `UpStep`, `degreeIn`, `piecePortForm`, and the
elementary predicates.  In a C-molecule the existing ov-parent test is exactly
the ordinary surviving parent test; the equivalence below verifies that the
general UP implementation specializes to Definition 11.10 without changing
its operation order or its choice sets.

`ToyUpRun` retains the actual states and cut subsets of a finite execution.
Its existence is derived from progress and termination of the existing UP
relation.  Shape and count results concern these actual cuts.

The input `NoTwoOvSegments` remains an explicit hypothesis.  Nothing here
establishes Proposition 10.4.  The cycle / two-degree-three criterion of
Proposition 11.12(3) is not part of the claims in this module.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- With no O-atoms a directed serial chain contains no passage. -/
theorem toy_oSerialChain_eq (M : RawIncidence) (hC : M.IsCMolecule)
    {e f : M.Edge} (h : Relation.ReflTransGen M.OSerialNext e f) : e = f := by
  induction h with
  | refl => rfl
  | tail _ hstep _ =>
      obtain ⟨a, ha, _⟩ := hstep
      rw [hC a] at ha
      exact AtomKind.noConfusion ha

/-- In the toy setting a maximal ov-segment consists of one original edge. -/
theorem toy_sameMaximalOvSegment_iff (M : RawIncidence) (hC : M.IsCMolecule)
    {e f : M.Edge} : M.SameMaximalOvSegment e f ↔ e = f := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ hstep _ =>
        rcases hstep with ⟨a, ha, _⟩ | ⟨a, ha, _⟩ <;>
          rw [hC a] at ha <;> exact AtomKind.noConfusion ha
  · rintro rfl
    exact M.sameMaximalOvSegment_refl e

/-- Ordinary parenthood and ov-parenthood coincide in the toy setting. -/
theorem toy_ovParent_iff_parent (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {parent child : M.Atom} : M.OvParent parent child ↔ M.Parent parent child := by
  constructor
  · rintro ⟨upper, lower, hup, hlow, hchain⟩
    have heq := M.toy_oSerialChain_eq hC hchain
    subst upper
    exact ⟨lower, M.parentVia_of_edgeAtAtomOnSide hpath hup hlow⟩
  · exact M.ovParent_of_parent

/-- A toy bond survives precisely when its two original endpoints survive. -/
theorem toy_ovParentIn_iff (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) {S : Finset M.Atom} {parent child : M.Atom} :
    M.OvParentIn S parent child ↔
      parent ∈ S ∧ child ∈ S ∧ M.Parent parent child := by
  constructor
  · intro h
    exact ⟨(M.mem_of_ovParentIn h).1, (M.mem_of_ovParentIn h).2,
      (M.toy_ovParent_iff_parent hpath hC).mp (M.ovParent_of_ovParentIn h)⟩
  · rintro ⟨hp, hc, e, he⟩
    obtain ⟨p, hpatom, hpside, hpedge⟩ :=
      M.exists_port_of_edgeAtAtomOnSide he.2.1
    refine ⟨p, hpatom, hpside, ?_, ?_, ?_⟩
    · intro a ha
      obtain ⟨q, hqatom, hsame⟩ := (M.mem_segmentAtoms _ a).mp ha
      have hqedge : M.portEdge q = e :=
        ((M.toy_sameMaximalOvSegment_iff hC).mp hsame).symm.trans hpedge
      cases hqside : M.portSide q with
      | top =>
          have hinc : M.EdgeAtAtomOnSide a .top e :=
            (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨q, hqatom, hqside, hqedge⟩
          exact (hpath.eq_atom_of_edgeAtAtomOnSide hinc he.2.2).symm ▸ hc
      | bottom =>
          have hinc : M.EdgeAtAtomOnSide a .bottom e :=
            (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨q, hqatom, hqside, hqedge⟩
          exact (hpath.eq_atom_of_edgeAtAtomOnSide hinc he.2.1).symm ▸ hp
    · intro heq
      subst child
      exact hacyclic parent (Relation.TransGen.single ⟨e, he⟩)
    · exact Or.inl ⟨hpside, e, he.2.2, hpedge ▸ Relation.ReflTransGen.refl⟩

/-- Definition 11.10(3)'s ordinary parent / child test is exactly the test
already implemented by `UpStep`.  All degrees are in the current state. -/
theorem toy_hasDegThreeOvNeighbour_iff (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) {S : Finset M.Atom} {m : M.Atom} (hm : m ∈ S) :
    M.HasDegThreeOvNeighbour S m ↔
      ∃ k ∈ S, k ≠ m ∧ M.degreeIn S k = 3 ∧
        (M.Parent k m ∨ M.Parent m k) := by
  constructor
  · rintro ⟨k, hk, hne, hdeg, hov⟩
    refine ⟨k, hk, hne, hdeg, ?_⟩
    rcases hov with h | h
    · exact Or.inl ((M.toy_ovParentIn_iff hpath hacyclic hC).mp h).2.2
    · exact Or.inr ((M.toy_ovParentIn_iff hpath hacyclic hC).mp h).2.2
  · rintro ⟨k, hk, hne, hdeg, hparent⟩
    refine ⟨k, hk, hne, hdeg, ?_⟩
    rcases hparent with h | h
    · exact Or.inl ((M.toy_ovParentIn_iff hpath hacyclic hC).mpr ⟨hk, hm, h⟩)
    · exact Or.inr ((M.toy_ovParentIn_iff hpath hacyclic hC).mpr ⟨hm, hk, h⟩)

/-- A finite execution records every pre-cut state and the actual subset
cut by the existing `UpStep`; empty subsets are its phase-selection steps. -/
inductive ToyUpRun (M : RawIncidence) : UpState M →
    List (UpState M × Finset M.Atom) → UpState M → Prop
  | nil (st : UpState M) : ToyUpRun M st [] st
  | cons {st st' fin : UpState M} {A : Finset M.Atom}
      {steps : List (UpState M × Finset M.Atom)} :
      M.UpStep st A st' → ToyUpRun M st' steps fin →
      ToyUpRun M st ((st, A) :: steps) fin

/-- The state projection of a recorded execution is the existing UP reachability. -/
theorem ToyUpRun.upReaches {st fin : UpState M}
    {steps : List (UpState M × Finset M.Atom)}
    (h : M.ToyUpRun st steps fin) : M.UpReaches st fin := by
  induction h with
  | nil => exact Relation.ReflTransGen.refl
  | cons hstep _ ih => exact Relation.ReflTransGen.head ⟨_, hstep⟩ ih

/-- Existing reachability has a finite recording of its actual choices. -/
theorem toyUpRun_of_upReaches (M : RawIncidence) {st fin : UpState M}
    (h : M.UpReaches st fin) :
    ∃ steps : List (UpState M × Finset M.Atom), M.ToyUpRun st steps fin := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], ToyUpRun.nil _⟩
  | @head st mid hnext _ ih =>
      obtain ⟨A, hstep⟩ := hnext
      obtain ⟨steps, hrun⟩ := ih
      exact ⟨(st, A) :: steps, ToyUpRun.cons hstep hrun⟩

/-- Definition 11.10 terminates with an actual finite cutting sequence. -/
theorem toyUp_exists_complete_run (M : RawIncidence)
    (hacyclic : M.ParentAcyclic) :
    ∃ (steps : List (UpState M × Finset M.Atom)) (fin : UpState M),
      M.ToyUpRun M.initialUpState steps fin ∧ fin.remaining = ∅ := by
  obtain ⟨fin, hreach, hfin⟩ := M.exists_terminal_upRun_initial hacyclic
  obtain ⟨steps, hrun⟩ := M.toyUpRun_of_upReaches hreach
  exact ⟨steps, fin, hrun, hfin⟩

/-- The initial state satisfies the existing structural UP invariant. -/
theorem toyUp_initial_invariant (M : RawIncidence) :
    M.UpInvariant M.initialUpState :=
  ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
    fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩

/-- Every state and cut recorded in a legal run satisfy the structural and
monotonicity invariants, and every nonempty cut is elementary. -/
theorem ToyUpRun.entry_spec (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    {st fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun st steps fin) (hinv : M.UpInvariant st)
    (hmono : M.MonoProperty st) :
    ∀ entry ∈ steps, M.UpInvariant entry.1 ∧ M.MonoProperty entry.1 ∧
      (entry.2.Nonempty → M.PieceIsElementary entry.1.remaining entry.2) := by
  induction hrun with
  | nil => simp
  | @cons st st' fin A steps hstep _ ih =>
      intro entry hentry
      rcases List.mem_cons.mp hentry with rfl | htail
      · exact ⟨hinv, hmono, M.upStep_pieceIsElementary hpath hacyclic hreg htop
          hbottom h104 hstep hinv hmono⟩
      · exact ih (hstep.upInvariant hinv)
          (M.monoProperty_step hpath hacyclic hreg htop hbottom hstep hinv hmono)
          entry htail

/-- Proposition 11.12(1), with the original toy carrier: all recorded cuts
are elementary and (MONO-toy) holds at their pre-cut states. -/
theorem toyUp_mono_and_elementary (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hnoTop : M.NoCTopFixedEnd) {fin : UpState M}
    {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun M.initialUpState steps fin) :
    ∀ entry ∈ steps, M.MonoProperty entry.1 ∧
      (entry.2.Nonempty → M.PieceIsElementary entry.1.remaining entry.2) := by
  intro entry hentry
  have h := hrun.entry_spec M hpath hacyclic (M.isRegular_of_isCMolecule hC)
    htop hbottom h104 (M.toyUp_initial_invariant)
    (M.monoProperty_initialUpState hnoTop) entry hentry
  exact h.2

/-- Number of actual recorded cuts satisfying a piece predicate. -/
noncomputable def toyUpCount (M : RawIncidence)
    (P : Finset M.Atom → Finset M.Atom → Prop)
    (steps : List (UpState M × Finset M.Atom)) : ℕ := by
  classical
  exact (steps.filter fun entry => P entry.1.remaining entry.2).length

theorem toyUpCount_nil (M : RawIncidence)
    (P : Finset M.Atom → Finset M.Atom → Prop) : M.toyUpCount P [] = 0 := by
  classical
  simp [toyUpCount]

theorem toyUpCount_cons (M : RawIncidence)
    (P : Finset M.Atom → Finset M.Atom → Prop)
    (st : UpState M) (A : Finset M.Atom)
    (steps : List (UpState M × Finset M.Atom)) :
    M.toyUpCount P ((st, A) :: steps) =
      M.toyUpCount P steps + (by classical exact if P st.remaining A then 1 else 0) := by
  classical
  by_cases h : P st.remaining A <;> simp [toyUpCount, h, Nat.add_comm]

/-- The recorded number of `{4}` pieces agrees with the existing `UpTrace`
count.  This theorem retains the same cuts, rather than inventing a count. -/
theorem ToyUpRun.upTrace {st fin : UpState M}
    {steps : List (UpState M × Finset M.Atom)}
    (h : M.ToyUpRun st steps fin) :
    M.UpTrace st fin (M.toyUpCount M.PieceIsFour steps) := by
  classical
  induction h with
  | nil => simpa [toyUpCount] using UpTrace.nil (M := M) _
  | @cons st st' fin A steps hstep _ ih =>
      rw [toyUpCount_cons]
      by_cases hfour : M.PieceIsFour st.remaining A
      · simpa [hfour] using UpTrace.consFour hstep hfour ih
      · simpa [hfour] using UpTrace.consOther hstep hfour ih

/-- A positive number of `{4}` pieces in a legal run implies fullness. -/
theorem ToyUpRun.isFull_of_countFour_pos (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hconn : M.IsOvConnected Finset.univ)
    {st fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun st steps fin) (hinv : M.UpInvariant st)
    (hmono : M.MonoProperty st) (hpos : 0 < M.toyUpCount M.PieceIsFour steps) :
    M.IsFull := by
  classical
  induction hrun with
  | nil => simp [toyUpCount] at hpos
  | @cons st st' fin A steps hstep _ ih =>
      by_cases hfour : M.PieceIsFour st.remaining A
      · exact M.isFull_of_pieceIsFour hpath hacyclic hreg htop hbottom hconn
          hstep hinv hmono hfour
      · apply ih (hstep.upInvariant hinv)
          (M.monoProperty_step hpath hacyclic hreg htop hbottom hstep hinv hmono)
        simpa [toyUpCount_cons, hfour] using hpos

/-- Proposition 11.12(2): a complete recorded execution on a nonempty
connected toy molecule has at most one `{4}`, and exactly one iff full. -/
theorem toyUp_four_count (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hconn : M.IsOvConnected Finset.univ)
    (hne : (Finset.univ : Finset M.Atom).Nonempty) (hnoTop : M.NoCTopFixedEnd)
    {fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun M.initialUpState steps fin) (hfin : fin.remaining = ∅) :
    M.toyUpCount M.PieceIsFour steps ≤ 1 ∧
      (M.toyUpCount M.PieceIsFour steps = 1 ↔ M.IsFull) := by
  have hreg := M.isRegular_of_isCMolecule hC
  have hinv := M.toyUp_initial_invariant
  have hmono := M.monoProperty_initialUpState hnoTop
  refine ⟨M.upTrace_count_le_one hpath hacyclic hreg htop hbottom hconn
    hrun.upTrace hinv hmono, ?_⟩
  constructor
  · intro hone
    exact hrun.isFull_of_countFour_pos M hpath hacyclic hreg htop hbottom
      hconn hinv hmono (by omega)
  · intro hfull
    exact M.upTrace_count_eq_one_of_isFull hpath hacyclic hreg htop hbottom
      hconn hfull hne hnoTop hrun.upTrace hfin

end Boltzmann.Molecule.RawIncidence
