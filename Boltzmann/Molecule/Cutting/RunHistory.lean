module

public import Boltzmann.Molecule.Cutting.Prop123
public import Boltzmann.Molecule.Cutting.CutOrder

/-!
# Which step created a fixed end

Locked source: arXiv:2408.07818v3, proof of Proposition 12.2(4), printed page
129:

> "In the subsequent cuttings, consider the first `{33A}` molecule (which exists
> due to (2)) and the two fixed ends `(e1, e2)` at it, which are created when
> cutting previous atoms `p1` and `p2` as free"

The argument needs the atoms `p1` and `p2`, that is, the steps of the execution
at which the two fixed ends of the `{33A}` molecule appeared.  Fixedness is
monotone along an execution, so a port that is not fixed at the start and is
fixed at the end becomes fixed at exactly one step, and the atom cut there lies
on the port's maximal ov-segment.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-- An execution of UP, recording its states. -/
inductive UpRun (M : RawIncidence) : UpState M → UpState M → Prop
  | nil (st : UpState M) : UpRun M st st
  | cons {st st' fin : UpState M} {A : Finset M.Atom} :
      M.UpStep st A st' → UpRun M st' fin → UpRun M st fin

/-- An atom that a step removes is one of the atoms it cuts. -/
theorem mem_cut_of_mem_sdiff (M : RawIncidence) {st : UpState M}
    {A : Finset M.Atom} {st' : UpState M} (hstep : M.UpStep st A st')
    {b : M.Atom} (hb : b ∈ st.remaining) (hb' : b ∉ st'.remaining) :
    b ∈ A := by
  classical
  cases hstep with
  | @degTwo n _ _ _ =>
      by_contra hcon
      exact hb' (Finset.mem_erase.mpr ⟨fun hEq => hcon (by simp [hEq]), hb⟩)
  | chooseDegThree _ _ _ => exact absurd hb hb'
  | chooseAny _ _ _ _ => exact absurd hb hb'
  | @cutSingle m _ _ =>
      by_contra hcon
      exact hb' (Finset.mem_erase.mpr ⟨fun hEq => hcon (by simp [hEq]), hb⟩)
  | @cutPair m k _ _ _ _ _ _ =>
      by_contra hcon
      exact hb' (Finset.mem_sdiff.mpr ⟨hb, hcon⟩)

/-- The invariants travel along an execution. -/
theorem upRun_invariants (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {st fin : UpState M} (hrun : M.UpRun st fin) :
    M.UpInvariant st → M.MonoProperty st →
      M.UpInvariant fin ∧ M.MonoProperty fin := by
  induction hrun with
  | nil _ => intro hinv hmono; exact ⟨hinv, hmono⟩
  | @cons st st' fin A hstep _ ih =>
      intro hinv hmono
      exact ih (hstep.upInvariant hinv)
        (M.monoProperty_step hpath hacyclic hreg htop hbottom hstep hinv hmono)

/-- Atoms only leave along an execution. -/
theorem upRun_remaining_subset (M : RawIncidence) {st fin : UpState M}
    (hrun : M.UpRun st fin) : fin.remaining ⊆ st.remaining := by
  induction hrun with
  | nil _ => exact fun x hx => hx
  | @cons st st' fin A hstep _ ih =>
      exact fun x hx => hstep.remaining_subset (ih hx)

/-- **The creating step of a fixed end.**  A port that is free at the start of an
execution and fixed at its end becomes fixed at one of its steps, and the cut
there meets the port's maximal ov-segment. -/
theorem exists_creating_step (M : RawIncidence) {st fin : UpState M}
    (hrun : M.UpRun st fin) {p : M.Port} :
    M.portForm st.remaining p ≠ .nonemptyEnd .fixed →
      M.portForm fin.remaining p = .nonemptyEnd .fixed →
      ∃ (st₀ : UpState M) (A : Finset M.Atom) (st₀' : UpState M) (b : M.Atom),
        M.UpStep st₀ A st₀' ∧ b ∈ A ∧
          M.portForm st₀.remaining p ≠ .nonemptyEnd .fixed ∧
          M.portForm st₀'.remaining p = .nonemptyEnd .fixed ∧
          b ∈ M.segmentAtoms (M.portEdge p) ∧
          M.SegmentIntact st₀.remaining (M.portEdge p) ∧
          M.UpRun st₀' fin := by
  classical
  induction hrun with
  | nil st => intro hstart hend; exact absurd hend hstart
  | @cons st st' fin A hstep hrest ih =>
      intro hstart hend
      by_cases hnow : M.portForm st'.remaining p = .nonemptyEnd .fixed
      · have hmem : p ∈ M.newlyFixedPortsAt st.remaining st'.remaining
            (M.portAtom p) :=
          (M.mem_newlyFixedPortsAt _ _ _ _).mpr ⟨rfl, hstart, hnow⟩
        obtain ⟨hintact, _, b, hb, hbS, hbT⟩ :=
          M.exists_cut_atom_of_mem_newlyFixedPortsAt hstep.remaining_subset hmem
        exact ⟨st, A, st', b, hstep,
          M.mem_cut_of_mem_sdiff hstep hbS hbT, hstart, hnow, hb, hintact,
          hrest⟩
      · exact ih hnow hend

/-! ## Remark 8.17 along an execution -/

/-- **Remark 8.17 along an execution.**  A port that becomes fixed at a step
cutting a single atom `p` has, in the piece `{p}`, a free end on the same
maximal ov-segment.  These are the free ends `e1'` and `e2'` of the proof of
Proposition 12.2(4). -/
theorem exists_prior_free_end (M : RawIncidence) {st fin : UpState M}
    (hrun : M.UpRun st fin) {f : M.Port}
    (hstart : M.portForm st.remaining f ≠ .nonemptyEnd .fixed)
    (hend : M.portForm fin.remaining f = .nonemptyEnd .fixed)
    (hsingle : ∀ (st₀ : UpState M) (A : Finset M.Atom) (st₀' : UpState M),
      M.UpStep st₀ A st₀' →
      M.portForm st₀.remaining f ≠ .nonemptyEnd .fixed →
      M.portForm st₀'.remaining f = .nonemptyEnd .fixed →
      ∃ p : M.Atom, A = {p})
    (hfmem : M.portAtom f ∈ fin.remaining) :
    ∃ (S : Finset M.Atom) (p : M.Atom) (g : M.Port),
      M.portForm S f ≠ .nonemptyEnd .fixed ∧
      M.portForm (S.erase p) f = .nonemptyEnd .fixed ∧
      M.portAtom f ≠ p ∧
      M.portAtom g = p ∧
      M.SameMaximalOvSegment (M.portEdge f) (M.portEdge g) ∧
      M.piecePortForm S {p} g = .nonemptyEnd .free := by
  classical
  obtain ⟨st₀, A, st₀', b, hstep, hbA, hbefore, hafter, hbseg, hintact,
    hrest⟩ := M.exists_creating_step hrun hstart hend
  obtain ⟨p, hApA⟩ := hsingle st₀ A st₀' hstep hbefore hafter
  have hbp : b = p := by
    rw [hApA, Finset.mem_singleton] at hbA; exact hbA
  subst hbp
  have hrem : st₀'.remaining = st₀.remaining.erase b := by
    cases hstep with
    | @degTwo n _ _ _ =>
        have : n = b := by
          rw [Finset.singleton_inj] at hApA; exact hApA
        rw [this]
    | chooseDegThree _ _ _ =>
        exact absurd hApA.symm (Finset.singleton_ne_empty b)
    | chooseAny _ _ _ _ =>
        exact absurd hApA.symm (Finset.singleton_ne_empty b)
    | @cutSingle m _ _ =>
        have : m = b := by
          rw [Finset.singleton_inj] at hApA; exact hApA
        rw [this]
    | @cutPair m k _ _ _ hkm _ _ =>
        exfalso
        have hcard : ({m, k} : Finset M.Atom).card = 2 :=
          Finset.card_pair (Ne.symm hkm)
        rw [hApA, Finset.card_singleton] at hcard
        omega
  rw [hrem] at hafter
  have hmem : M.portAtom f ∈ st₀.remaining.erase b := by
    rw [← hrem]
    exact M.upRun_remaining_subset hrest hfmem
  have hne : M.portAtom f ≠ b := (Finset.mem_erase.mp hmem).1
  obtain ⟨g, hgatom, hgseg, hgfree⟩ :=
    M.exists_free_end_of_newlyFixed_singleton hne hbefore hafter
  exact ⟨st₀.remaining, b, g, hbefore, hafter, hne, hgatom, hgseg, hgfree⟩


/-! ## Headline statements for a whole execution -/

/-- A step occurs in an execution when the execution factors through it. -/
def StepOccursIn (M : RawIncidence) (st fin : UpState M) (st₀ : UpState M)
    (A : Finset M.Atom) (st₀' : UpState M) : Prop :=
  M.UpRun st st₀ ∧ M.UpStep st₀ A st₀' ∧ M.UpRun st₀' fin

/-- **Proposition 12.2(1) for a whole execution.**  Every nonempty piece that an
execution of UP cuts is an elementary molecule of Definition 8.11. -/
theorem upRun_pieceIsElementary (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (h104 : M.NoTwoOvSegments) {st fin st₀ st₀' : UpState M}
    {A : Finset M.Atom} (hocc : M.StepOccursIn st fin st₀ A st₀')
    (hinv : M.UpInvariant st) (hmono : M.MonoProperty st) (hA : A.Nonempty) :
    M.PieceIsElementary st₀.remaining A := by
  obtain ⟨hbefore, hstep, _⟩ := hocc
  obtain ⟨hinv₀, hmono₀⟩ := M.upRun_invariants hpath hacyclic hreg htop hbottom
    hbefore hinv hmono
  exact M.upStep_pieceIsElementary hpath hacyclic hreg htop hbottom h104 hstep
    hinv₀ hmono₀ hA

/-- The initial configuration starts from every atom. -/
theorem initialUpState_remaining (M : RawIncidence) :
    (M.initialUpState).remaining = (Finset.univ : Finset M.Atom) := rfl

/-- **A complete counted execution of UP.**  From a regular molecule with no
C-top fixed end, UP has a legal execution that cuts every atom, and its counts
of `{2}`, `{4}` and `{33}` molecules satisfy identity (12.1). -/
theorem exists_complete_countedRun (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hcTop : M.NoCTopFixedEnd) :
    ∃ (fin : UpState M) (t f p : ℕ),
      M.CountedRun (M.initialUpState) fin t f p ∧ fin.remaining = ∅ ∧
        (f : ℤ) - ((t : ℤ) + (p : ℤ)) =
          M.sigmaCount (Finset.univ : Finset M.Atom) := by
  classical
  have hinv : M.UpInvariant (M.initialUpState) :=
    ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
      fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩
  obtain ⟨fin, t, f, p, hrun, hfin⟩ := M.exists_countedRun hpath hacyclic hreg
    htop hbottom (M.initialUpState) hinv (M.monoProperty_initialUpState hcTop)
  refine ⟨fin, t, f, p, hrun, hfin, ?_⟩
  rw [← M.initialUpState_remaining]
  exact M.identity_twelve_one hpath hacyclic hreg h104 hrun hinv hfin


end RawIncidence

end Boltzmann.Molecule
