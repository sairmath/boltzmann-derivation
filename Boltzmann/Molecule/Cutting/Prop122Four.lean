module

public import Boltzmann.Molecule.Cutting.RunDecomposition
public import Boltzmann.Molecule.Cutting.Definition94Toy

/-!
# Proposition 12.2(4): a good molecule from a cyclic component

Locked source: arXiv:2408.07818v3, Proposition 12.2(4) and its proof,
printed pages 127–129:

> "(4) If `M` contains at most one deg 3 atom and contains a cycle, then we
> can split into 2 sub-cases such that for each sub-case we have `#good ≥ 1`."

> "Following UP, we first cut `n ∈ M` as free, which is either the only deg 3
> atom, or some deg 4 atom in `M`; note that this does not create any deg 2
> atom (because it creates at most one fixed end at any atom, see Proposition
> 10.4 (2)).  In the subsequent cuttings, consider the first `{33A}` molecule
> (which exists due to (2)) and the two fixed ends `(e1, e2)` at it, which are
> created when cutting previous atoms `p1` and `p2` as free, and neither `p1`
> nor `p2` has deg 2 when it is cut, by the same proof in (3).  If `p1 ≠ p2`,
> say `p1` is cut before `p2`, then there exist two free ends `e′1` and `e′2`
> in the elementary molecules `{p1}` and `{p2}` respectively (i.e. with `e′1`
> belonging to the same ov-segment as `e1` in the original molecule, and same
> for `e′2` and `e2`), such that `z_{e′1} = z_{e1}` and `z_{e′2} = z_{e2}`
> (cf. Remark 8.17; see also Figure 42).  We perform the splitting by
> considering the dichotomy: either `|x_{e′1} − x_{e′2}| ≤ ε^{1−υ}` or
> `|x_{e′1} − x_{e′2}| > ε^{1−υ}`.  In the former case, we may insert the
> corresponding indicator function, and this extra restriction implies that
> `{p2}` is cut as a good `{3}` molecule due to Definition 9.4 (note that `p1`
> is cut before `p2`).  In the latter case we have
> `|x_{e′1} − x_{e′2}| = |x_{e1} − x_{e2}| > ε^{1−υ}`, and this extra
> restriction implies that the `{33A}` molecule is good due to Definition 9.4.
> Similarly, if `p1 = p2`, then both `e′1` and `e′2` are free ends at `p1`.
> Moreover, if `p1` is an O-atom, then `e′1` and `e′2` cannot be serial
> (otherwise the two atoms in the `{33A}` molecule are connected by an
> ov-segment containing both `(e1, e′1)` and `(e2, e′2)` and goes through `p1`,
> so they are connected by two different ov-segments, violating Proposition
> 10.4 (2)).  We then perform the same splitting; if `|x_{e′1} − x_{e′2}| ≤
> ε^{1−υ}`, then `{p1}` is cut as a good `{3}` or `{4}` molecule due to
> Definition 9.4; if `|x_{e′1} − x_{e′2}| = |x_{e1} − x_{e2}| > ε^{1−υ}`, then
> again the `{33A}` molecule is good due to Definition 9.4."

## Reading

The identity `z_{e′} = z_e` along an ov-segment is the support property of
the integrand of (7.6) noted in the proof of Proposition 8.14; the base
support restriction is assumed to satisfy it (`SegmentConstant`), and the
two sub-cases of the splitting inherit it.  The molecule is assumed full,
as in every use of this clause (Propositions 12.3 and 12.5), so that every
fixed end of an elementary molecule was created by an earlier cut.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

attribute [local instance] Classical.propDecidable

/-! ## Support restrictions constant along ov-segments -/

/-- The variables of the edges of one maximal ov-segment coincide throughout
a support restriction (the proof of Proposition 8.14). -/
def SegmentConstant {d : ℕ} (M : RawIncidence) (R : Set (Definition94Variables d M)) : Prop :=
  ∀ z ∈ R, ∀ e f : M.Edge, M.SameMaximalOvSegment e f → z.1 e = z.1 f

theorem SegmentConstant.mono {d : ℕ} {R R' : Set (Definition94Variables d M)}
    (h : SegmentConstant M R) (hsub : R' ⊆ R) : SegmentConstant M R' :=
  fun z hz => h z (hsub hz)

/-- A good component exists among the pieces of an execution, read among the
pieces cut before it. -/
def GoodPieceExists {d : ℕ} (ctx : GoodnessContext d M)
    (steps : List (UpState M × Finset M.Atom)) : Prop :=
  ∃ (l₁ : M.CutMolecule) (X : M.CutComponent) (l₂ : M.CutMolecule),
    M.upRunPieces steps = l₁ ++ X :: l₂ ∧ ctx.IsGood l₁ X

/-! ## The creator of a fixed end -/

/-- The data of the step that created the fixed end `f`: it cut the single
atom `p`, which lies on `f`'s segment and carries the port `q` of that segment
from which `f`'s atom is seen. -/
structure FixingData (M : RawIncidence) (f : M.Port)
    (steps : List (UpState M × Finset M.Atom)) where
  /-- The steps before the creating step. -/
  pre : List (UpState M × Finset M.Atom)
  /-- The state at the creating step. -/
  stj : UpState M
  /-- The atom cut at the creating step. -/
  p : M.Atom
  /-- The steps after the creating step. -/
  post : List (UpState M × Finset M.Atom)
  /-- The port of `p` on `f`'s segment facing `f`'s atom. -/
  q : M.Port
  steps_eq : steps = pre ++ (stj, {p}) :: post
  q_atom : M.portAtom q = p
  q_same : M.SameMaximalOvSegment (M.portEdge f) (M.portEdge q)
  q_sees : M.SeesAtom q (M.portAtom f)
  intact : M.SegmentIntact stj.remaining (M.portEdge f)
  p_ne : p ≠ M.portAtom f
  degree : M.degreeIn stj.remaining p = 3 ∨ M.degreeIn stj.remaining p = 4

/-- The piece cut at the creating step. -/
def FixingData.piece {f : M.Port} {steps : List (UpState M × Finset M.Atom)}
    (dt : FixingData M f steps) : M.CutComponent :=
  (CutComponent.remainderOf M dt.stj.remaining).piece {dt.p}

theorem FixingData.getElem {f : M.Port} {steps : List (UpState M × Finset M.Atom)}
    (dt : FixingData M f steps) : steps[dt.pre.length]? = some (dt.stj, {dt.p}) := by
  obtain ⟨pre, stj, p, post, q, hsteps, _, _, _, _, _, _⟩ := dt
  subst hsteps
  show (pre ++ (stj, {p}) :: post)[pre.length]? = some (stj, {p})
  rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl

/-- **Every fixed end of a surviving atom was created by cutting a single
atom of degree 3 or 4**, along an execution without `{33}` pieces on a full
molecule without degree-2 atoms. -/
theorem exists_fixingData (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hconn : M.IsOvConnected Finset.univ) (hfull : M.IsFull) (hnoTop : M.NoCTopFixedEnd)
    (hno2 : ∀ a : M.Atom, M.degreeIn Finset.univ a ≠ 2) {stk : UpState M}
    {pre : List (UpState M × Finset M.Atom)} (hrun : M.ToyUpRun M.initialUpState pre stk)
    (hno33 : ∀ e ∈ pre, ¬ M.PieceIsThirtyThree e.1.remaining e.2) {f : M.Port}
    (hmem : M.portAtom f ∈ stk.remaining)
    (hfix : M.portForm stk.remaining f = .nonemptyEnd .fixed) :
    Nonempty (FixingData M f pre) := by
  classical
  have hinv₀ := M.toyUp_initial_invariant
  have hmono₀ := M.monoProperty_initialUpState hnoTop
  have hstart : M.portForm M.initialUpState.remaining f ≠ .nonemptyEnd .fixed := by
    show M.portForm Finset.univ f ≠ _
    rw [M.portForm_univ]
    exact (M.isFull_iff_no_fixedEnd.mp hfull) _
  obtain ⟨pre₁, stj, A, post₁, hpre, h₁, h₂, h₃⟩ := hrun.exists_fixing_step M hmem hstart hfix
  -- the run up to the creating step and the step itself
  obtain ⟨mid, hrun₁, hrun₂⟩ := (ToyUpRun.append_iff M pre₁ _).mp (hpre ▸ hrun)
  obtain ⟨hmid, stj', hstep, _⟩ := (ToyUpRun.cons_iff M _ _).mp hrun₂
  simp only at hmid
  subst hmid
  have hinv := (hrun₁.final_invariant M hpath hacyclic hreg htop hbottom hinv₀ hmono₀).1
  have hmono := (hrun₁.final_invariant M hpath hacyclic hreg htop hbottom hinv₀ hmono₀).2
  have hno33₁ : ∀ e ∈ pre₁, ¬ M.PieceIsThirtyThree e.1.remaining e.2 := by
    intro e he
    exact hno33 e (by rw [hpre]; exact List.mem_append_left _ he)
  have hno2j := (hrun₁.noDegreeTwo_of_no33 M hpath hacyclic hreg htop hbottom h104 hconn hinv₀
    hmono₀ (fun a _ => hno2 a) hno33₁).2
  have hAne : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hA
    rw [hA, Finset.sdiff_empty] at h₂
    exact h₁ h₂
  have hnot33 : ¬ M.PieceIsThirtyThree stj.remaining A :=
    hno33 (stj, A) (by rw [hpre]; exact List.mem_append_right _ List.mem_cons_self)
  obtain ⟨p, hA, hdeg⟩ : ∃ p : M.Atom, A = {p} ∧
      (M.degreeIn stj.remaining p = 3 ∨ M.degreeIn stj.remaining p = 4) := by
    rcases M.upStep_pieceShape hpath hacyclic hreg htop hbottom h104 hstep hinv hmono hAne
      with ⟨n, hAn, htwo⟩ | ⟨n, hAn, hthree⟩ | ⟨n, hAn, hfour⟩ | h33A
    · exfalso
      have hn : n ∈ stj.remaining := hstep.cut_subset hinv (by rw [hAn]; simp)
      have hdeg : M.degreeIn stj.remaining n = 2 := by
        rw [← M.pieceDegree_singleton hpath hreg, ← hAn]; exact htwo.1
      exact hno2j n hn hdeg
    · refine ⟨n, hAn, Or.inl ?_⟩
      rw [← M.pieceDegree_singleton hpath hreg, ← hAn]; exact hthree
    · refine ⟨n, hAn, Or.inr ?_⟩
      rw [← M.pieceDegree_singleton hpath hreg, ← hAn]; exact hfour
    · exact absurd h33A.1 hnot33
  subst hA
  rw [Finset.sdiff_singleton_eq_erase] at h₂ h₃
  have hnew : f ∈ M.newlyFixedPortsAt stj.remaining (stj.remaining.erase p) (M.portAtom f) :=
    (M.mem_newlyFixedPortsAt _ _ _ _).mpr ⟨rfl, h₁, h₂⟩
  obtain ⟨hint, _, hpmem⟩ := M.mem_segmentAtoms_of_mem_newlyFixedPortsAt_erase hnew
  have hpne : p ≠ M.portAtom f := fun h => (Finset.mem_erase.mp h₃).1 h.symm
  obtain ⟨q, hqatom, hqsame, hqsees⟩ :=
    M.exists_port_seesAtom_of_mem_segmentAtoms hpath hacyclic hpmem hpne
  exact ⟨⟨pre₁, stj, p, post₁, q, hpre, hqatom, hqsame, hqsees, hint, hpne, hdeg⟩⟩

/-! ## The free end at the creator -/

/-- The port `q` of the creator carries a free end of its piece. -/
theorem FixingData.isFreePort {f : M.Port} {steps : List (UpState M × Finset M.Atom)}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (dt : FixingData M f steps) : dt.piece.IsFreePort dt.q := by
  classical
  refine ⟨by rw [FixingData.piece, CutComponent.piece_atoms, dt.q_atom]; simp, ?_⟩
  rw [FixingData.piece, CutComponent.piece_remainderOf_portForm M hpath hacyclic hreg _ _
    (by rw [dt.q_atom]; simp)]
  have hint : M.SegmentIntact dt.stj.remaining (M.portEdge dt.q) :=
    (M.segmentIntact_congr _ dt.q_same).mp dt.intact
  have hnotA : ¬ M.SegmentIntact {dt.p} (M.portEdge dt.q) := by
    intro h
    have := h (by rw [← M.segmentAtoms_congr dt.q_same]; exact M.portAtom_mem_segmentAtoms f)
    exact dt.p_ne (Finset.mem_singleton.mp this).symm
  refine M.piecePortForm_eq_free hint hnotA ?_
  rintro ⟨target, htarget, hne, _⟩
  rw [Finset.mem_singleton] at htarget
  exact hne (htarget.trans dt.q_atom.symm)

theorem FixingData.isLivePort {f : M.Port} {steps : List (UpState M × Finset M.Atom)}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (dt : FixingData M f steps) : dt.piece.IsLivePort dt.q := by
  obtain ⟨hmem, hform⟩ := dt.isFreePort hpath hacyclic hreg
  refine ⟨hmem, ?_⟩
  rw [hform]
  intro h
  exact EndStatus.noConfusion (EdgeForm.nonemptyEnd.inj h)

/-- The piece of the creator is a `{3}` or a `{4}` molecule. -/
theorem FixingData.isThree_or_isFour {f : M.Port} {steps : List (UpState M × Finset M.Atom)}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (dt : FixingData M f steps) : dt.piece.IsThree ∨ dt.piece.IsFour := by
  rcases dt.degree with h3 | h4
  · left
    exact (CutComponent.piece_remainderOf_isThree_iff M hpath hacyclic hreg _ _).mpr
      (M.pieceIsThree_of_degreeIn_eq_three hpath hreg h3)
  · right
    exact (CutComponent.piece_remainderOf_isFour_iff M hpath hacyclic hreg _ _).mpr
      (M.pieceIsFour_of_degreeIn_eq_four hpath hreg h4)

/-- A creator of degree 3 carries exactly one fixed end, and it is not serial
with the free end `q` when the creator is an O-atom. -/
theorem FixingData.exists_fixed_of_degree_three {f : M.Port}
    {steps : List (UpState M × Finset M.Atom)} (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hfull : M.IsFull) (dt : FixingData M f steps)
    (h3 : M.degreeIn dt.stj.remaining dt.p = 3) :
    ∃ g : M.Port, dt.piece.IsFixedPort g ∧ M.portAtom g = dt.p ∧
      (M.atomKind dt.p = .O → ¬ M.SerialPortsAt dt.q g) := by
  classical
  have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom dt.stj.remaining dt.p
  have hcard : (M.fixedPortsIn dt.stj.remaining dt.p).card = 1 := by omega
  obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hcard
  have hgmem : g ∈ M.fixedPortsIn dt.stj.remaining dt.p := by rw [hg]; simp
  rw [M.mem_fixedPortsIn] at hgmem
  obtain ⟨hgatom, hgfix⟩ := hgmem
  -- the fixed end lies on a broken segment: the molecule is full
  have hgbroken : ¬ M.SegmentIntact dt.stj.remaining (M.portEdge g) := by
    intro hint
    rw [M.portForm_of_intact hint] at hgfix
    exact (M.isFull_iff_no_fixedEnd.mp hfull) _ hgfix
  refine ⟨g, ⟨by rw [FixingData.piece, CutComponent.piece_atoms, hgatom]; simp, ?_⟩, hgatom, ?_⟩
  · rw [FixingData.piece, CutComponent.piece_remainderOf_portForm M hpath hacyclic hreg _ _
      (by rw [hgatom]; simp), M.piecePortForm_of_broken hgbroken]
    exact hgfix
  · intro hO hser
    have hsame := M.sameMaximalOvSegment_of_serialPortsAt (by rw [dt.q_atom]; exact hO) hser
    have hint : M.SegmentIntact dt.stj.remaining (M.portEdge dt.q) :=
      (M.segmentIntact_congr _ dt.q_same).mp dt.intact
    exact hgbroken ((M.segmentIntact_congr _ hsame).mp hint)

/-! ## The first `{33}` piece -/

/-- The first `{33}` piece of a complete execution on a full molecule without
degree-2 atoms is a `{33A}` piece whose two fixed ends were created by earlier
single-atom cuts. -/
theorem exists_first_thirtyThree (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hconn : M.IsOvConnected Finset.univ) (hfull : M.IsFull) (hnoTop : M.NoCTopFixedEnd)
    (hno2 : ∀ a : M.Atom, M.degreeIn Finset.univ a ≠ 2) {fin : UpState M}
    {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun M.initialUpState steps fin)
    (h33 : 1 ≤ M.toyUpCount M.PieceIsThirtyThree steps) :
    ∃ (pre : List (UpState M × Finset M.Atom)) (stk : UpState M) (post : List (UpState M × Finset M.Atom))
      (n1 n2 : M.Atom) (f1 f2 : M.Port),
      steps = pre ++ (stk, {n1, n2}) :: post ∧ n1 ≠ n2 ∧
      M.PieceIsThirtyThreeA stk.remaining {n1, n2} ∧
      (∀ e ∈ pre, ¬ M.PieceIsThirtyThree e.1.remaining e.2) ∧
      M.ToyUpRun M.initialUpState pre stk ∧
      M.portAtom f1 = n1 ∧ M.portForm stk.remaining f1 = .nonemptyEnd .fixed ∧
      M.portAtom f2 = n2 ∧ M.portForm stk.remaining f2 = .nonemptyEnd .fixed ∧
      Nonempty (FixingData M f1 pre) ∧ Nonempty (FixingData M f2 pre) := by
  classical
  obtain ⟨pre, ⟨stk, Ak⟩, post, hsteps, h33k, hpre⟩ :=
    M.exists_first_of_count_pos M.PieceIsThirtyThree steps h33
  simp only at h33k hpre
  obtain ⟨mid, hrun₁, hrun₂⟩ := (ToyUpRun.append_iff M pre _).mp (hsteps ▸ hrun)
  obtain ⟨hmid, stk', hstep, _⟩ := (ToyUpRun.cons_iff M _ _).mp hrun₂
  simp only at hmid
  subst hmid
  have hinv₀ := M.toyUp_initial_invariant
  have hmono₀ := M.monoProperty_initialUpState hnoTop
  have hinv := (hrun₁.final_invariant M hpath hacyclic hreg htop hbottom hinv₀ hmono₀).1
  have hmono := (hrun₁.final_invariant M hpath hacyclic hreg htop hbottom hinv₀ hmono₀).2
  -- the piece is a `{33A}` molecule
  have h33A : M.PieceIsThirtyThreeA stk.remaining Ak := by
    have hcard := M.card_eq_two_of_pieceIsThirtyThree h33k
    have hAne : Ak.Nonempty := Finset.card_pos.mp (by omega)
    rcases M.upStep_pieceShape hpath hacyclic hreg htop hbottom h104 hstep hinv hmono hAne
      with h | h | h | h
    · exfalso
      have h1 := M.card_eq_one_of_pieceIsTwo h
      rw [hcard] at h1
      exact absurd h1 (by decide)
    · exfalso
      have h1 := M.card_eq_one_of_pieceIsThree h
      rw [hcard] at h1
      exact absurd h1 (by decide)
    · exfalso
      have h1 := M.card_eq_one_of_pieceIsFour h
      rw [hcard] at h1
      exact absurd h1 (by decide)
    · exact h
  obtain ⟨n1, n2, hne, hAk, _, hdeg1, hdeg2⟩ := h33k
  subst hAk
  -- the fixed ends
  have hfixed : ∀ n ∈ ({n1, n2} : Finset M.Atom), ∃ f : M.Port, M.portAtom f = n ∧
      M.portForm stk.remaining f = .nonemptyEnd .fixed := by
    intro n hn
    have hdeg : M.degreeIn stk.remaining n = 3 := by
      rw [← M.pieceDegree_eq_degreeIn hpath hreg hn]
      exact M.pieceDegree_eq_three_of_pieceIsThirtyThree h33A.1 n hn
    have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom stk.remaining n
    obtain ⟨f, hf⟩ := Finset.card_eq_one.mp (by omega :
      (M.fixedPortsIn stk.remaining n).card = 1)
    have hfmem : f ∈ M.fixedPortsIn stk.remaining n := by rw [hf]; simp
    rw [M.mem_fixedPortsIn] at hfmem
    exact ⟨f, hfmem.1, hfmem.2⟩
  obtain ⟨f1, hf1atom, hf1fix⟩ := hfixed n1 (by simp)
  obtain ⟨f2, hf2atom, hf2fix⟩ := hfixed n2 (by simp)
  have hsub := hstep.cut_subset hinv
  refine ⟨pre, stk, post, n1, n2, f1, f2, hsteps, hne, h33A, hpre, hrun₁, hf1atom, hf1fix,
    hf2atom, hf2fix, ?_, ?_⟩
  · exact M.exists_fixingData hpath hacyclic hreg htop hbottom h104 hconn hfull hnoTop hno2
      hrun₁ hpre (by rw [hf1atom]; exact hsub (by simp)) hf1fix
  · exact M.exists_fixingData hpath hacyclic hreg htop hbottom h104 hconn hfull hnoTop hno2
      hrun₁ hpre (by rw [hf2atom]; exact hsub (by simp)) hf2fix

/-! ## Bookkeeping of positions -/

theorem GoodnessContext.PositionsNear.symm {d : ℕ} {ctx : GoodnessContext d M}
    {e e' : M.Edge} (h : ctx.PositionsNear e e') : ctx.PositionsNear e' e := by
  intro z hz
  rw [dist_comm]
  exact h z hz

/-- The pieces of an execution split at a nonempty cut. -/
theorem upRunPieces_eq_of_steps_eq (M : RawIncidence)
    {steps pre post : List (UpState M × Finset M.Atom)} {st : UpState M}
    {A : Finset M.Atom} (hsteps : steps = pre ++ (st, A) :: post) (hA : A ≠ ∅) :
    M.upRunPieces steps =
      M.upRunPieces pre ++ (CutComponent.remainderOf M st.remaining).piece A ::
        M.upRunPieces post := by
  rw [hsteps, M.upRunPieces_append, M.upRunPieces_cons_of_ne st hA]

/-- An earlier creating step lies among the steps before a later one. -/
theorem FixingData.mem_pre_of_lt {f g : M.Port} {pre : List (UpState M × Finset M.Atom)}
    (dE : FixingData M f pre) (dL : FixingData M g pre)
    (hlt : dE.pre.length < dL.pre.length) : (dE.stj, {dE.p}) ∈ dL.pre := by
  have htake : pre.take dL.pre.length = dL.pre := by
    have h := congrArg (List.take dL.pre.length) dL.steps_eq
    rw [List.take_left] at h
    exact h
  rw [← htake]
  exact List.mem_of_getElem? ((List.getElem?_take_of_lt hlt).trans dE.getElem)

/-- Two creating steps at the same position coincide. -/
theorem FixingData.eq_of_length_eq {f g : M.Port} {pre : List (UpState M × Finset M.Atom)}
    (d₁ : FixingData M f pre) (d₂ : FixingData M g pre)
    (h : d₁.pre.length = d₂.pre.length) : d₁.stj = d₂.stj ∧ d₁.p = d₂.p := by
  have h₁ := d₁.getElem
  have h₂ := d₂.getElem
  rw [h] at h₁
  rw [h₁] at h₂
  obtain ⟨hst, hp⟩ := Prod.mk.inj (Option.some.inj h₂)
  exact ⟨hst, Finset.singleton_inj.mp hp⟩

/-- The creating step is a step of the execution before the `{33}` piece, so
its atom has been cut when the `{33}` piece is cut. -/
theorem FixingData.notMem_of_run {f : M.Port} {pre : List (UpState M × Finset M.Atom)}
    {stk : UpState M} (dt : FixingData M f pre)
    (hrun : M.ToyUpRun M.initialUpState pre stk) : dt.p ∉ stk.remaining := by
  rw [dt.steps_eq] at hrun
  obtain ⟨mid, _, hrun₂⟩ := (ToyUpRun.append_iff M dt.pre _).mp hrun
  obtain ⟨hmid, stj', hstep, hrest⟩ := (ToyUpRun.cons_iff M _ _).mp hrun₂
  simp only at hmid
  subst hmid
  intro hmem
  have := hrest.remaining_subset M hmem
  rw [hstep.remaining_eq_sdiff] at this
  exact (Finset.mem_sdiff.mp this).2 (Finset.mem_singleton_self _)

/-- A bond port of a piece lies on a segment intact in the state it was cut
from. -/
theorem segmentIntact_of_piecePortForm_eq_bond (M : RawIncidence) {S A : Finset M.Atom}
    {r : M.Port} (h : M.piecePortForm S A r = .bond) : M.SegmentIntact S (M.portEdge r) := by
  by_contra hbroken
  rw [M.piecePortForm_of_broken hbroken] at h
  rcases M.portForm_of_broken hbroken with hfix | hfree
  · rw [h] at hfix; exact EdgeForm.noConfusion hfix
  · rw [h] at hfree; exact EdgeForm.noConfusion hfree

/-- **Proposition 10.4(2) in the proof of Proposition 12.2(4).**  The free
ends at a common creator of both fixed ends of the `{33}` piece do not lie on
one maximal ov-segment. -/
theorem not_same_of_common_creator (M : RawIncidence) (h104 : M.NoTwoOvSegments)
    {pre : List (UpState M × Finset M.Atom)} {stk : UpState M}
    (hrun : M.ToyUpRun M.initialUpState pre stk) {n1 n2 : M.Atom} (hne : n1 ≠ n2)
    (h33 : M.PieceIsThirtyThree stk.remaining {n1, n2}) {f1 f2 : M.Port}
    (hf1 : M.portAtom f1 = n1) (hf2 : M.portAtom f2 = n2)
    (d₁ : FixingData M f1 pre) (d₂ : FixingData M f2 pre) :
    ¬ M.SameMaximalOvSegment (M.portEdge d₁.q) (M.portEdge d₂.q) := by
  intro hsame
  obtain ⟨m, n, _, hset, ⟨r1, _, hr1, _, hr1form, _, hr1sees, _⟩, _, _⟩ := h33
  have hf1f2 : M.SameMaximalOvSegment (M.portEdge f1) (M.portEdge f2) :=
    (d₁.q_same.trans hsame).trans (M.sameMaximalOvSegment_symm d₂.q_same)
  have hn1 : n1 ∈ M.segmentAtoms (M.portEdge f1) := hf1 ▸ M.portAtom_mem_segmentAtoms f1
  have hn2 : n2 ∈ M.segmentAtoms (M.portEdge f1) := by
    rw [M.segmentAtoms_congr hf1f2]
    exact hf2 ▸ M.portAtom_mem_segmentAtoms f2
  have hr1both : ∀ x ∈ ({m, n} : Finset M.Atom), x ∈ M.segmentAtoms (M.portEdge r1) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hx | hx
    · rw [hx, ← hr1]; exact M.portAtom_mem_segmentAtoms r1
    · rw [Finset.mem_singleton] at hx
      rw [hx]
      exact M.mem_segmentAtoms_of_seesAtom hr1sees
  have hr1n1 : n1 ∈ M.segmentAtoms (M.portEdge r1) := hr1both n1 (by rw [← hset]; simp)
  have hr1n2 : n2 ∈ M.segmentAtoms (M.portEdge r1) := hr1both n2 (by rw [← hset]; simp)
  have hsame' := h104 n1 n2 hne (M.portEdge f1) (M.portEdge r1) hn1 hn2 hr1n1 hr1n2
  have hint := M.segmentIntact_of_piecePortForm_eq_bond hr1form
  have hpmem : d₁.p ∈ M.segmentAtoms (M.portEdge r1) := by
    rw [← M.segmentAtoms_congr hsame', M.segmentAtoms_congr d₁.q_same, ← d₁.q_atom]
    exact M.portAtom_mem_segmentAtoms d₁.q
  exact d₁.notMem_of_run hrun (hint hpmem)

/-! ## The two sub-cases -/

/-- **The near sub-case with distinct creators.**  The later creator's piece
is a good `{3}` or `{4}` molecule, its free end being near the earlier
creator's free end (Definition 9.4(3a)(i), (3e)(i)). -/
theorem goodPieceExists_of_earlier (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hfull : M.IsFull) {d : ℕ}
    (ctx : GoodnessContext d M) {steps pre post : List (UpState M × Finset M.Atom)}
    {stk : UpState M} {A : Finset M.Atom} (hsteps : steps = pre ++ (stk, A) :: post)
    {fE fL : M.Port} (dE : FixingData M fE pre) (dL : FixingData M fL pre)
    (hlt : dE.pre.length < dL.pre.length)
    (hnear : ctx.PositionsNear (M.portEdge dL.q) (M.portEdge dE.q)) :
    ∃ l₁ l₂ : M.CutMolecule, M.upRunPieces steps = l₁ ++ dL.piece :: l₂ ∧
      ctx.IsGood l₁ dL.piece := by
  classical
  have hdecomp : steps = dL.pre ++ (dL.stj, {dL.p}) :: (dL.post ++ (stk, A) :: post) := by
    have h := congrArg (fun l => l ++ (stk, A) :: post) dL.steps_eq
    simp only [List.append_assoc, List.cons_append] at h
    exact hsteps.trans h
  refine ⟨M.upRunPieces dL.pre, _,
    M.upRunPieces_eq_of_steps_eq hdecomp (Finset.singleton_ne_empty _), ?_⟩
  have hearlier : GoodnessContext.EarlierLivePort (M.upRunPieces dL.pre) dE.p dE.q :=
    ⟨dE.piece, M.mem_upRunPieces_of_mem (dE.mem_pre_of_lt dL hlt) (Finset.singleton_ne_empty _),
      by rw [FixingData.piece, CutComponent.piece_atoms]; simp, dE.q_atom,
      dE.isLivePort hpath hacyclic hreg⟩
  have hfree := dL.isFreePort hpath hacyclic hreg
  have hatoms : dL.piece.atoms = {dL.p} := by rw [FixingData.piece, CutComponent.piece_atoms]
  rcases dL.degree with h3 | h4
  · obtain ⟨g, hgfix, hgatom, hgser⟩ :=
      dL.exists_fixed_of_degree_three hpath hacyclic hreg htop hbottom hfull h3
    refine Or.inl ⟨?_, dL.p, hatoms, g, hgfix, hgatom, Or.inl ⟨dE.p, dE.q, hearlier,
      Or.inr ⟨dL.q, hfree, dL.q_atom, hgser, Or.inl hnear⟩⟩⟩
    exact (CutComponent.piece_remainderOf_isThree_iff M hpath hacyclic hreg _ _).mpr
      (M.pieceIsThree_of_degreeIn_eq_three hpath hreg h3)
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, dL.p, hatoms, Or.inl ⟨dE.p, dE.q, hearlier,
      dL.q, hfree, dL.q_atom, Or.inl hnear⟩⟩)))
    exact (CutComponent.piece_remainderOf_isFour_iff M hpath hacyclic hreg _ _).mpr
      (M.pieceIsFour_of_degreeIn_eq_four hpath hreg h4)

/-- **The near sub-case with a common creator.**  The creator's piece is a
good `{3}` or `{4}` molecule, its two free ends being near each other
(Definition 9.4(3a)(ii), (3e)(iii)). -/
theorem goodPieceExists_of_common (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hfull : M.IsFull) {d : ℕ}
    (ctx : GoodnessContext d M) {steps pre post : List (UpState M × Finset M.Atom)}
    {stk : UpState M} {A : Finset M.Atom} (hsteps : steps = pre ++ (stk, A) :: post)
    {f1 f2 : M.Port} (d₁ : FixingData M f1 pre) (d₂ : FixingData M f2 pre)
    (hst : d₁.stj = d₂.stj) (hp : d₁.p = d₂.p)
    (hnotsame : ¬ M.SameMaximalOvSegment (M.portEdge d₁.q) (M.portEdge d₂.q))
    (hnear : ctx.PositionsNear (M.portEdge d₁.q) (M.portEdge d₂.q)) :
    ∃ l₁ l₂ : M.CutMolecule, M.upRunPieces steps = l₁ ++ d₁.piece :: l₂ ∧
      ctx.IsGood l₁ d₁.piece := by
  classical
  have hdecomp : steps = d₁.pre ++ (d₁.stj, {d₁.p}) :: (d₁.post ++ (stk, A) :: post) := by
    have h := congrArg (fun l => l ++ (stk, A) :: post) d₁.steps_eq
    simp only [List.append_assoc, List.cons_append] at h
    exact hsteps.trans h
  refine ⟨M.upRunPieces d₁.pre, _,
    M.upRunPieces_eq_of_steps_eq hdecomp (Finset.singleton_ne_empty _), ?_⟩
  have hpiece : d₂.piece = d₁.piece := by
    unfold FixingData.piece
    rw [hst, hp]
  have hfree₁ := d₁.isFreePort hpath hacyclic hreg
  have hfree₂ : d₁.piece.IsFreePort d₂.q := by
    rw [← hpiece]; exact d₂.isFreePort hpath hacyclic hreg
  have hatoms : d₁.piece.atoms = {d₁.p} := by rw [FixingData.piece, CutComponent.piece_atoms]
  have hq2atom : M.portAtom d₂.q = d₁.p := d₂.q_atom.trans hp.symm
  have hpair : d₁.piece.EndPairAt d₁.p d₁.q d₂.q := by
    refine ⟨d₁.q_atom, hq2atom, ?_, ⟨hfree₁.1, .free, hfree₁.2⟩, ⟨hfree₂.1, .free, hfree₂.2⟩,
      ?_⟩
    · intro hEq
      exact hnotsame (hEq ▸ M.sameMaximalOvSegment_refl _)
    · intro hO hser
      exact hnotsame (M.sameMaximalOvSegment_of_serialPortsAt (by rw [d₁.q_atom]; exact hO) hser)
  rcases d₁.degree with h3 | h4
  · obtain ⟨g, hgfix, hgatom, _⟩ :=
      d₁.exists_fixed_of_degree_three hpath hacyclic hreg htop hbottom hfull h3
    refine Or.inl ⟨?_, d₁.p, hatoms, g, hgfix, hgatom, Or.inr ⟨d₁.q, d₂.q, hpair, Or.inr (Or.inl hnear)⟩⟩
    exact (CutComponent.piece_remainderOf_isThree_iff M hpath hacyclic hreg _ _).mpr
      (M.pieceIsThree_of_degreeIn_eq_three hpath hreg h3)
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, d₁.p, hatoms,
      Or.inr ⟨d₁.q, d₂.q, hpair, Or.inr (Or.inl hnear)⟩⟩)))
    exact (CutComponent.piece_remainderOf_isFour_iff M hpath hacyclic hreg _ _).mpr
      (M.pieceIsFour_of_degreeIn_eq_four hpath hreg h4)

/-- **The far sub-case.**  The `{33A}` piece itself is good (Definition
9.4(3b)), its fixed ends carrying the variables of the creators' free ends. -/
theorem goodPieceExists_of_far (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (hfull : M.IsFull) {d : ℕ}
    (ctx : GoodnessContext d M) (hconst : SegmentConstant M ctx.restriction)
    {steps pre post : List (UpState M × Finset M.Atom)} {stk : UpState M} {n1 n2 : M.Atom}
    (hsteps : steps = pre ++ (stk, {n1, n2}) :: post) (hne : n1 ≠ n2)
    (h33A : M.PieceIsThirtyThreeA stk.remaining {n1, n2}) {f1 f2 : M.Port}
    (hf1 : M.portAtom f1 = n1) (hf1fix : M.portForm stk.remaining f1 = .nonemptyEnd .fixed)
    (hf2 : M.portAtom f2 = n2) (hf2fix : M.portForm stk.remaining f2 = .nonemptyEnd .fixed)
    (d₁ : FixingData M f1 pre) (d₂ : FixingData M f2 pre)
    (hfar : ctx.PositionsFar (M.portEdge d₁.q) (M.portEdge d₂.q)) :
    ∃ l₁ l₂ : M.CutMolecule, M.upRunPieces steps =
      l₁ ++ (CutComponent.remainderOf M stk.remaining).piece {n1, n2} :: l₂ ∧
      ctx.IsGood l₁ ((CutComponent.remainderOf M stk.remaining).piece {n1, n2}) := by
  classical
  refine ⟨M.upRunPieces pre, _, M.upRunPieces_eq_of_steps_eq hsteps (by simp), ?_⟩
  have hfixed : ∀ f : M.Port, M.portForm stk.remaining f = .nonemptyEnd .fixed →
      M.portAtom f ∈ ({n1, n2} : Finset M.Atom) →
      ((CutComponent.remainderOf M stk.remaining).piece {n1, n2}).IsFixedPort f := by
    intro f hfix hmem
    refine ⟨by rw [CutComponent.piece_atoms]; exact hmem, ?_⟩
    have hbroken : ¬ M.SegmentIntact stk.remaining (M.portEdge f) := by
      intro hint
      rw [M.portForm_of_intact hint] at hfix
      exact (M.isFull_iff_no_fixedEnd.mp hfull) _ hfix
    rw [CutComponent.piece_remainderOf_portForm M hpath hacyclic hreg _ _ hmem,
      M.piecePortForm_of_broken hbroken]
    exact hfix
  refine Or.inr (Or.inl ⟨(CutComponent.piece_remainderOf_isThirtyThreeA_iff M hpath hacyclic
    hreg _ _).mpr h33A, n1, n2, hne, by rw [CutComponent.piece_atoms], f1, f2,
    hfixed f1 hf1fix (by rw [hf1]; simp), hf1, hfixed f2 hf2fix (by rw [hf2]; simp), hf2,
    Or.inl ?_⟩)
  intro z hz
  rw [hconst z hz _ _ d₁.q_same, hconst z hz _ _ d₂.q_same]
  exact hfar z hz

/-- **Proposition 12.2(4), the splitting.**  On a full connected molecule
without degree-2 atoms, every complete execution of UP that cuts a `{33}`
molecule determines two original edges, the free ends of the creators of the
first `{33}` piece's fixed ends, such that restricting the support to the
near or to the far side of the dichotomy `|x_{e′1} − x_{e′2}| ≤ ε^{1−υ}` makes
one of the pieces good. -/
theorem prop122_four_split (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hconn : M.IsOvConnected Finset.univ) (hfull : M.IsFull) (hnoTop : M.NoCTopFixedEnd)
    (hno2 : ∀ a : M.Atom, M.degreeIn Finset.univ a ≠ 2) {fin : UpState M}
    {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun M.initialUpState steps fin)
    (h33 : 1 ≤ M.toyUpCount M.PieceIsThirtyThree steps) :
    ∃ e1 e2 : M.Edge, ∀ {d : ℕ} (ctx : GoodnessContext d M),
      SegmentConstant M ctx.restriction →
        (ctx.PositionsNear e1 e2 → GoodPieceExists ctx steps) ∧
        (ctx.PositionsFar e1 e2 → GoodPieceExists ctx steps) := by
  classical
  obtain ⟨pre, stk, post, n1, n2, f1, f2, hsteps, hne, h33A, _, hrun₁, hf1, hf1fix, hf2,
    hf2fix, ⟨d₁⟩, ⟨d₂⟩⟩ :=
    M.exists_first_thirtyThree hpath hacyclic hreg htop hbottom h104 hconn hfull hnoTop hno2
      hrun h33
  refine ⟨M.portEdge d₁.q, M.portEdge d₂.q, fun {d} ctx hconst => ⟨?_, ?_⟩⟩
  · intro hnear
    rcases lt_trichotomy d₁.pre.length d₂.pre.length with hlt | heq | hgt
    · obtain ⟨l₁, l₂, hmol, hgood⟩ := M.goodPieceExists_of_earlier hpath hacyclic hreg htop
        hbottom hfull ctx hsteps d₁ d₂ hlt hnear.symm
      exact ⟨l₁, _, l₂, hmol, hgood⟩
    · obtain ⟨hst, hp⟩ := d₁.eq_of_length_eq d₂ heq
      obtain ⟨l₁, l₂, hmol, hgood⟩ := M.goodPieceExists_of_common hpath hacyclic hreg htop
        hbottom hfull ctx hsteps d₁ d₂ hst hp
        (M.not_same_of_common_creator h104 hrun₁ hne h33A.1 hf1 hf2 d₁ d₂) hnear
      exact ⟨l₁, _, l₂, hmol, hgood⟩
    · obtain ⟨l₁, l₂, hmol, hgood⟩ := M.goodPieceExists_of_earlier hpath hacyclic hreg htop
        hbottom hfull ctx hsteps d₂ d₁ hgt hnear
      exact ⟨l₁, _, l₂, hmol, hgood⟩
  · intro hfar
    obtain ⟨l₁, l₂, hmol, hgood⟩ := M.goodPieceExists_of_far hpath hacyclic hreg hfull ctx hconst
      hsteps hne h33A hf1 hf1fix hf2 hf2fix d₁ d₂ hfar
    exact ⟨l₁, _, l₂, hmol, hgood⟩

end Boltzmann.Molecule.RawIncidence
