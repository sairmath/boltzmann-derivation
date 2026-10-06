module

public import Boltzmann.Molecule.Cutting.Prop124
public import Boltzmann.Molecule.Cutting.RefinedLayers
public import Boltzmann.Molecule.Cutting.MonoDown
public import Boltzmann.Molecule.Cutting.Prop123

/-!
# Definition 12.16, Proposition 12.17, and the reduction to Proposition 12.18

Locked source: arXiv:2408.07818v3, printed pages 149--151.  Throughout, `e`
stands for the paper's scale and `v` for the constant `upsilon = 3^(-d-1)` of
Definition 9.4, so `e^v` is the threshold written there as `epsilon^upsilon`;
`zU` and `zD` stand for the thin layers `zeta_U` and `zeta_D` of Definition
12.12, and `rho'''` for the density `rho'''` selected there.

Printed page 149, the paragraph that introduces both results:

> "Now we can prove the next case of Proposition 9.7, namely Proposition 12.17
> below, which contains the initial link case (when `zD` is absent) and the
> weak degenerate case (where there are many weak degeneracies in `MD` as
> defined in Definition 12.16) below.  In the weakly degenerate case we choose
> Option 2 in Definition 12.14, which allows to gain from the weak degeneracy
> conditions at the `{3}` and `{4}` molecules in `MD`."

Printed page 150, Definition 12.16:

> "Define the atom pair `{n, n'}` to be weakly degenerate if they are
> ov-adjacent C-atoms, and we have the restriction (by indicator functions)
> `|t_n - t_n'| <= e^v`.  Define also one atom `n` to be weakly degenerate if
> it is C-atom and we have the restriction `|v_e - v_e'| <= e^v` for two
> distinct edges `(e, e')` at `n`."

Printed page 150, Proposition 12.17:

> "Suppose `M` satisfies the assumptions in Reduction 1, and we apply the layer
> selection process in Definition 12.12.  Then, Proposition 9.7 is true if `zD`
> is absent.
>   Moreover, recall the definition of weak degeneracy in Definition 12.16.  If
> `G <= (C3*)^(-1) · rho'''` (with `G` defined in Proposition 12.15) and we make
> the restriction that there exist at least `B := (C2*)^(-1) · rho'''` weakly
> degenerate atoms and atom pairs in `V` (by inserting an indicator function
> `1_wea.deg`), then Proposition 9.7 is also true."

Printed page 150, the two displayed conclusions of its proof:

> "In summary, from the `>= rho'''/4` particle lines `p` in Proposition 12.15
> (1), we obtain at least `rho'''/8` good molecules (each bottom end may be
> involved in two initial links).  This then leads to
>     `#good >= rho'''/8`,  `#{4} <= 200(C5*)^(-1) · rho'''`;
>     `rho''' >= (C7*)^(-10L) · rho`
> by the above arguments and Proposition 12.15 (1) and Definition 12.12.  This
> clearly implies (12.11)."

> "In either case, the `B` weakly degenerate atoms and pairs lead to at least
> `B/4` good molecules, thus
>     `#good >= (4C2*)^(-1) · rho'''`,  `#{4} <= 2(C3*)^(-1) · rho'''`;
>     `rho''' >= (C8*)^(-1) · rho`,
> which implies (12.11)."

Printed page 135, Reduction 1, for the target inequality (12.11):

> "As such, we see that Proposition 9.7 will follow if we can prove that
>     `(v/2) · (#good) - d · (#{4}) >= (C11*)^(-1) · rho`               (12.11)
> under the assumption that all `{33A}` molecules are good, which we will
> assume throughout the rest of the proof."

Printed page 150, the paragraph that summarises the cases left open:

> "Now, summarizing Propositions 12.3, 12.5, 12.11 and 12.17, we see that, for
> the rest of the proof of Proposition 9.7, we may assume that the assumptions
> in Reduction 1 are satisfied, that `zD` in Definition 12.12 exists, and that
> either `G >= (C3*)^(-1) · rho'''` with `G` defined in Proposition 12.15 or we
> can restrict the number of weakly degenerate atoms and pairs in `V` to be
> less than `(C2*)^(-1) · rho'''` (by inserting the indicator function
> `1 - 1_wea.deg` opposite to the one defined in Proposition 12.17)."

Printed page 151, the reduction paragraph that leads into Proposition 12.18:

> "We then apply Option 1 in Definition 12.14 and reduce to the molecule `MUD`
> that satisfies (3a)--(3c) of Proposition 12.15.  In particular the number of
> components of `MD` satisfies `#comp(MD) >= G` by (3b) of Proposition 12.15.
> Using also the upper bound on the contribution to `#{4}` of Option 1 in
> Definition 12.14 (proved in Proposition 12.15), we see that Proposition 9.7
> (i.e. (12.11)) now follows from the following"

Printed page 151, Proposition 12.18:

> "Let `MUD` be a molecule satisfying the properties (3a)--(3c) in Proposition
> 12.15 with some `rho''' >= (C8*)^(-1) · rho`.  Moreover assume that either the
> number of components of `MD` satisfies `#comp(MD) >= (C3*)^(-1) · rho'''`, or
> (we can restrict by some indicator function such that) the number of weakly
> degenerate atoms and pairs in `MD` is less than `(C2*)^(-1) · rho'''`.  Then
> in either case, we can cut `MUD` into elementary molecules such that
> `#{44} = 0` and each `{33B}` molecule is good, and moreover
>     `(v/2) · (#good) - d · (#{4}) >= (C4*)^(-1) · rho'''`,             (12.26)
> where we again understand that all `{33A}` molecules are good as in Reduction
> 1."

Printed page 151, the notion of UD molecule used by Section 13:

> "To simplify notation in this section, if a molecule `MUD = MU ∪ MD`
> satisfies that (a) each of `MU` and `MD` is a forest and has no deg 2 atoms,
> and (b) no atom in `MD` is parent of any atom in `MU`, then we say it is a UD
> molecule.  If in addition `MU` has no C-top fixed end and `MD` has no
> C-bottom fixed end, then we say `MUD` is canonical."

Printed page 151, Reduction 2:

> "Our proof below relies on the properties (3a)--(3c) in Proposition 12.15.
> For convenience we record them here:
>   (i) Each of `MU` and `MD` is a forest and has no deg 2 atoms.  No atom in
>       `MD` is a parent of any atom in `MU`, and `MU` (resp. `MD`) has no
>       C-top (resp. C-bottom) fixed end.
>  (ii) The number of full components of `MU` is at most
>       `10(C5*)^(-1) · rho'''`.  Each component in `MD` either has at least two
>       bonds connecting to `MU`, or has one bond connecting to `MU` and one
>       deg 3 atom.
> (iii) There exist at least `(rho'''/4)` many UD connections, such that each UD
>       connection is either connected to another UD connection via `MD`, or has
>       its `MD` endpoint belonging to component of `MD` that contains a deg 3
>       atom."

Printed page 147, Proposition 12.15(3c), for the two notions used by (iii):

> "Define the set of UD connections to be the set of bonds connecting an atom
> in `MU` and an atom in `MD`.  We say two UD connections are connected via
> `MD`, if the `MD` endpoints of them belong to the same connected component of
> `MD`."

## What is formalised here and what is not

Definition 12.16 is formalised in full: the analytic variables `t_n` and `v_e`
and the scale `e` are the fields of `SplittingData`, exactly as in Definition
9.4, and the restriction "we have the restriction (by indicator functions)" is
read pointwise, as it is there -- a `SplittingData` is one point of the
variable space on which the selected sub-case is supported.

The two steps of the proof of Proposition 12.17 that pass from a weak
degeneracy to Definition 9.4 are proved: a weakly degenerate atom cut as a
`{3}` molecule is good, and the second atom of a weakly degenerate pair is
good once the first has been cut.  So is the arithmetic that the paper calls
"this clearly implies (12.11)", and its counterpart for the reduction to
Proposition 12.18.

Proposition 12.17 itself is *not* proved.  Its statement is transcribed as the
definition-level predicates `proposition1217StatementInitialLink`,
`proposition1217StatementWeaklyDegenerate` and `proposition1217Statement`;
they are definitions, never theorems, and nothing in this file proves them.
The three hypotheses that name machinery this project does not yet carry --
"`M` satisfies the assumptions in Reduction 1", "we apply the layer selection
process in Definition 12.12", and the presence or absence of `zD` -- appear in
them as explicit propositional parameters, so that a reader can see precisely
which inputs are still abstract.

Proposition 12.18 is likewise not proved and is not ours to prove.  It appears
as `proposition1217Prop1218Obligation`, an explicit downstream obligation,
whose input is the record `proposition1217Prop1218Input`: the canonical UD
object of Reduction 2, the lower bound `rho''' >= (C8*)^(-1) · rho`, and the
alternative on `#comp(MD)` and on the number of weakly degenerate atoms and
pairs in `MD`.  Its conclusion is a complete cutting of that same `MUD`, not
of an unrelated molecule.  The cuttings Option 1 has already performed are
recorded alongside it in `proposition1217Residual`, as a run from the whole
molecule that leaves exactly `MUD` behind; the two compose into a complete
cutting of the whole molecule, which is what
`proposition1217_residual_equation1211` produces.

## How a cutting is recorded

A cutting is recorded as the molecule it cuts, given by its atom set, together
with the list of its steps, one step being the pair `(S, A)` of the surviving
atom set `S` just before the step and the piece `A` that the step cuts off as
free; this is the representation in which `PieceIsElementary`, `IsGoodPiece`
and `PieceIsFour` are already stated.  The record is tied to the molecule it
cuts: the first step is performed on that molecule, and each later step is
performed on exactly what its predecessor left behind, so no step can be
repeated.  A `proposition1217Run` may stop early, which is what the cuttings of
Option 1 do; a `proposition1217Tally` exhausts the molecule.  The paper's
`#good`, `#{4}`, `#{33B}` and `#{44}` are then the numbers of steps whose piece
has the corresponding property.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## Definition 12.16: weak degeneracy -/

/-- **Definition 12.16, first sentence.**

> "Define the atom pair `{n, n'}` to be weakly degenerate if they are
> ov-adjacent C-atoms, and we have the restriction (by indicator functions)
> `|t_n - t_n'| <= e^v`."

The paper writes the pair as `{n, n'}`, so the two atoms are distinct; the
restriction is read pointwise at the `SplittingData`, as in Definition 9.4. -/
def definition1216WeaklyDegeneratePair (M : RawIncidence) {d : ℕ}
    (D : M.SplittingData d) (n n' : M.Atom) : Prop :=
  n ≠ n' ∧ M.OvAdjacent n n' ∧ M.atomKind n = .C ∧ M.atomKind n' = .C ∧
    |D.t n - D.t n'| ≤ D.epsUpsilon

/-- **Definition 12.16, second sentence, with the witnessing edges named.**

> "Define also one atom `n` to be weakly degenerate if it is C-atom and we have
> the restriction `|v_e - v_e'| <= e^v` for two distinct edges `(e, e')` at
> `n`."

This is the same condition with the pair `(e, e')` displayed, which is what the
passage to Definition 9.4(3a) needs. -/
def definition1216WeaklyDegenerateAtomVia (M : RawIncidence) {d : ℕ}
    (D : M.SplittingData d) (n : M.Atom) (e e' : M.Edge) : Prop :=
  M.atomKind n = .C ∧ e ∈ M.edgesAtAtom n ∧ e' ∈ M.edgesAtAtom n ∧ e ≠ e' ∧
    dist (D.v e) (D.v e') ≤ D.epsUpsilon

/-- **Definition 12.16, second sentence.**

> "Define also one atom `n` to be weakly degenerate if it is C-atom and we have
> the restriction `|v_e - v_e'| <= e^v` for two distinct edges `(e, e')` at
> `n`." -/
def definition1216WeaklyDegenerateAtom (M : RawIncidence) {d : ℕ}
    (D : M.SplittingData d) (n : M.Atom) : Prop :=
  ∃ e e' : M.Edge, M.definition1216WeaklyDegenerateAtomVia D n e e'

/-- A named pair of witnessing edges makes the atom weakly degenerate. -/
theorem definition1216_weaklyDegenerateAtom_of_via {d : ℕ}
    {D : M.SplittingData d} {n : M.Atom} {e e' : M.Edge}
    (h : M.definition1216WeaklyDegenerateAtomVia D n e e') :
    M.definition1216WeaklyDegenerateAtom D n :=
  ⟨e, e', h⟩

/-- A weakly degenerate atom is a C-atom. -/
theorem definition1216_atomKind_of_weaklyDegenerateAtom {d : ℕ}
    {D : M.SplittingData d} {n : M.Atom}
    (h : M.definition1216WeaklyDegenerateAtom D n) : M.atomKind n = .C := by
  obtain ⟨_, _, hC, _⟩ := h
  exact hC

/-- Weak degeneracy of a pair is symmetric: ov-adjacency is symmetric and the
time condition is stated on an absolute value. -/
theorem definition1216_weaklyDegeneratePair_symm {d : ℕ}
    {D : M.SplittingData d} {n n' : M.Atom}
    (h : M.definition1216WeaklyDegeneratePair D n n') :
    M.definition1216WeaklyDegeneratePair D n' n := by
  obtain ⟨hne, hadj, hC, hC', ht⟩ := h
  refine ⟨hne.symm, M.ovAdjacent_symm hadj, hC', hC, ?_⟩
  rw [abs_sub_comm]
  exact ht

/-! ## Counting the weak degeneracies of Proposition 12.17 -/

/-- The weakly degenerate atoms of Definition 12.16 inside a selected atom
set; Proposition 12.17 counts them inside the set `V` of Definition 12.14. -/
noncomputable def definition1216WeaklyDegenerateAtoms (M : RawIncidence)
    {d : ℕ} (D : M.SplittingData d) (V : Finset M.Atom) : Finset M.Atom := by
  classical
  exact V.filter fun n => M.definition1216WeaklyDegenerateAtom D n

/-- Membership in the set of weakly degenerate atoms. -/
theorem definition1216_mem_weaklyDegenerateAtoms {d : ℕ}
    {D : M.SplittingData d} {V : Finset M.Atom} {n : M.Atom} :
    n ∈ M.definition1216WeaklyDegenerateAtoms D V ↔
      n ∈ V ∧ M.definition1216WeaklyDegenerateAtom D n := by
  classical
  simp [definition1216WeaklyDegenerateAtoms]

/-- The weakly degenerate atom pairs of Definition 12.16 inside a selected atom
set, recorded as the two-element subsets `{n, n'}` that the paper writes. -/
noncomputable def definition1216WeaklyDegeneratePairs (M : RawIncidence)
    {d : ℕ} (D : M.SplittingData d) (V : Finset M.Atom) :
    Finset (Finset M.Atom) := by
  classical
  exact (Finset.powersetCard 2 V).filter fun s =>
    ∃ n ∈ s, ∃ n' ∈ s, M.definition1216WeaklyDegeneratePair D n n'

/-- Membership in the set of weakly degenerate atom pairs. -/
theorem definition1216_mem_weaklyDegeneratePairs {d : ℕ}
    {D : M.SplittingData d} {V : Finset M.Atom} {s : Finset M.Atom} :
    s ∈ M.definition1216WeaklyDegeneratePairs D V ↔
      (s ⊆ V ∧ s.card = 2) ∧
        ∃ n ∈ s, ∃ n' ∈ s, M.definition1216WeaklyDegeneratePair D n n' := by
  classical
  simp [definition1216WeaklyDegeneratePairs, Finset.mem_powersetCard]

/-- **Proposition 12.17.**  "the number of weakly degenerate atoms and pairs in
`V`": the quantity compared with `B := (C2*)^(-1) · rho'''`. -/
noncomputable def definition1216WeakDegeneracyCount (M : RawIncidence) {d : ℕ}
    (D : M.SplittingData d) (V : Finset M.Atom) : ℕ :=
  (M.definition1216WeaklyDegenerateAtoms D V).card +
    (M.definition1216WeaklyDegeneratePairs D V).card

/-- Counting weak degeneracies is monotone in the selected atom set. -/
theorem definition1216_weakDegeneracyCount_mono {d : ℕ}
    {D : M.SplittingData d} {V W : Finset M.Atom} (hsub : V ⊆ W) :
    M.definition1216WeakDegeneracyCount D V ≤
      M.definition1216WeakDegeneracyCount D W := by
  classical
  have hatoms : (M.definition1216WeaklyDegenerateAtoms D V).card ≤
      (M.definition1216WeaklyDegenerateAtoms D W).card := by
    refine Finset.card_le_card fun n hn => ?_
    rw [definition1216_mem_weaklyDegenerateAtoms] at hn ⊢
    exact ⟨hsub hn.1, hn.2⟩
  have hpairs : (M.definition1216WeaklyDegeneratePairs D V).card ≤
      (M.definition1216WeaklyDegeneratePairs D W).card := by
    refine Finset.card_le_card fun s hs => ?_
    rw [definition1216_mem_weaklyDegeneratePairs] at hs ⊢
    exact ⟨⟨hs.1.1.trans hsub, hs.1.2⟩, hs.2⟩
  unfold definition1216WeakDegeneracyCount
  omega

/-! ## From Definition 12.16 to Definition 9.4 -/

/-- **The first step of Proof part 2 of Proposition 12.17.**

> "if `n` is a weakly degenerate atom then `{n}` is a good molecule by
> Definition 9.4"

A weakly degenerate atom is a C-atom, so the non-seriality proviso of
Definition 9.4(3a)(iii) is vacuous, and the velocity alternative of (9.46)
applies verbatim once the two witnessing edges are ends of the piece `{n}`. -/
theorem definition1216_goodThree_of_weaklyDegenerateAtom {d : ℕ}
    {D : M.SplittingData d} {S : Finset M.Atom} {n : M.Atom} {e e' : M.Edge}
    (hwd : M.definition1216WeaklyDegenerateAtomVia D n e e')
    (hdeg : M.pieceDegree S {n} n = 3) {p₁ pI pJ : M.Port}
    (hfix : M.PieceFixedEndAt S {n} n p₁)
    (hI : M.PieceEndAt S {n} n pI) (hJ : M.PieceEndAt S {n} n pJ)
    (hIe : M.portEdge pI = e) (hJe : M.portEdge pJ = e') :
    M.GoodThree S {n} D := by
  obtain ⟨hC, _, _, hne, hdist⟩ := hwd
  have hnotO : M.atomKind n ≠ .O := by
    rw [hC]
    exact fun h => AtomKind.noConfusion h
  refine ⟨n, rfl, hdeg, p₁, hfix, Or.inr (Or.inl ⟨pI, pJ, hI, hJ, ?_, ?_, ?_⟩)⟩
  · rw [hIe, hJe]
    exact hne
  · exact fun hO => absurd hO hnotO
  · rw [hIe, hJe]
    exact hdist

/-- The same step recorded as goodness of the piece. -/
theorem definition1216_isGoodPiece_of_weaklyDegenerateAtom {d : ℕ}
    {D : M.SplittingData d} {S : Finset M.Atom} {n : M.Atom} {e e' : M.Edge}
    (hwd : M.definition1216WeaklyDegenerateAtomVia D n e e')
    (hdeg : M.pieceDegree S {n} n = 3) {p₁ pI pJ : M.Port}
    (hfix : M.PieceFixedEndAt S {n} n p₁)
    (hI : M.PieceEndAt S {n} n pI) (hJ : M.PieceEndAt S {n} n pJ)
    (hIe : M.portEdge pI = e) (hJe : M.portEdge pJ = e') :
    M.IsGoodPiece S {n} D :=
  Or.inl (definition1216_goodThree_of_weaklyDegenerateAtom hwd hdeg hfix hI hJ
    hIe hJe)

/-- **The `{4}` counterpart of the same step.**  Proof part 2 of Proposition
12.17 excludes the atoms of `V` that belong to `{4}` molecules; when such an
atom is weakly degenerate, Definition 9.4(3e) applies with the same velocity
alternative (9.50). -/
theorem definition1216_goodFour_of_weaklyDegenerateAtom {d : ℕ}
    {D : M.SplittingData d} {S : Finset M.Atom} {n : M.Atom} {e e' : M.Edge}
    (hwd : M.definition1216WeaklyDegenerateAtomVia D n e e')
    (hdeg : M.pieceDegree S {n} n = 4) {pI pJ : M.Port}
    (hI : M.PieceEndAt S {n} n pI) (hJ : M.PieceEndAt S {n} n pJ)
    (hIe : M.portEdge pI = e) (hJe : M.portEdge pJ = e') :
    M.GoodFour S {n} D := by
  obtain ⟨hC, _, _, hne, hdist⟩ := hwd
  have hnotO : M.atomKind n ≠ .O := by
    rw [hC]
    exact fun h => AtomKind.noConfusion h
  refine ⟨n, rfl, hdeg, Or.inl ⟨pI, pJ, hI, hJ, ?_, ?_, ?_⟩⟩
  · rw [hIe, hJe]
    exact hne
  · exact fun hO => absurd hO hnotO
  · rw [hIe, hJe]
    exact hdist

/-- **The second step of Proof part 2 of Proposition 12.17.**

> "if `{n, n'}` is a weakly degenerate pair, and `n` is cut before `n'`, then
> `{n'}` is also a good molecule by Definition 9.4"

The time alternative of (9.46) is stated for an atom of an earlier molecule,
which is exactly `PriorAtom`; the absolute value is symmetric, so the pair
condition `|t_n - t_n'| <= e^v` of Definition 12.16 is the condition that
Definition 9.4(3a) asks of the piece `{n'}`. -/
theorem definition1216_goodThree_of_weaklyDegeneratePair {d : ℕ}
    {D : M.SplittingData d} {S : Finset M.Atom} {n n' : M.Atom}
    (hwd : M.definition1216WeaklyDegeneratePair D n n')
    (hprior : M.PriorAtom D {n'} n) (hdeg : M.pieceDegree S {n'} n' = 3)
    {p₁ : M.Port} (hfix : M.PieceFixedEndAt S {n'} n' p₁) :
    M.GoodThree S {n'} D := by
  obtain ⟨-, -, -, -, ht⟩ := hwd
  refine ⟨n', rfl, hdeg, p₁, hfix, Or.inl ⟨n, hprior, ?_⟩⟩
  rw [abs_sub_comm]
  exact ht

/-- The same step recorded as goodness of the piece. -/
theorem definition1216_isGoodPiece_of_weaklyDegeneratePair {d : ℕ}
    {D : M.SplittingData d} {S : Finset M.Atom} {n n' : M.Atom}
    (hwd : M.definition1216WeaklyDegeneratePair D n n')
    (hprior : M.PriorAtom D {n'} n) (hdeg : M.pieceDegree S {n'} n' = 3)
    {p₁ : M.Port} (hfix : M.PieceFixedEndAt S {n'} n' p₁) :
    M.IsGoodPiece S {n'} D :=
  Or.inl (definition1216_goodThree_of_weaklyDegeneratePair hwd hprior hdeg hfix)

/-! ## Recording a complete cutting and its tally -/

/-- The atom set left behind when the steps `steps` are performed starting from
the atom set `start`: each step removes the piece that it cuts off as free. -/
def proposition1217Remaining (M : RawIncidence) (start : Finset M.Atom)
    (steps : List (Finset M.Atom × Finset M.Atom)) : Finset M.Atom :=
  steps.foldl (fun S sa => S \ sa.2) start

/-- Performing the steps of one list and then those of another leaves behind
what the second list leaves from what the first list leaves. -/
theorem proposition1217_remaining_append (start : Finset M.Atom)
    (steps steps' : List (Finset M.Atom × Finset M.Atom)) :
    M.proposition1217Remaining start (steps ++ steps') =
      M.proposition1217Remaining (M.proposition1217Remaining start steps)
        steps' := by
  unfold proposition1217Remaining
  rw [List.foldl_append]

/-- **A run of cuttings of the molecule `start`.**  The steps are recorded in
the order in which they are performed, a step being the pair `(S, A)` of the
surviving atom set `S` just before the step and the piece `A` that the step
cuts off as free.  The record is tied to the molecule it cuts: the first step
is performed on `start` itself, and each later step is performed on exactly
what its predecessor left behind.  A run need not exhaust `start`; the runs
that do are the complete cuttings `proposition1217Tally`. -/
structure proposition1217Run (M : RawIncidence) where
  /-- The molecule that the run cuts, given by its atom set. -/
  start : Finset M.Atom
  /-- The steps of the run, in the order in which they are performed. -/
  steps : List (Finset M.Atom × Finset M.Atom)
  /-- A step cuts off part of the atom set that survives just before it. -/
  piece_subset : ∀ sa ∈ steps, sa.2 ⊆ sa.1
  /-- "we can cut `M` into elementary molecules": every step cuts off a piece
  that is elementary in the sense of Definition 8.11. -/
  elementary : ∀ sa ∈ steps, M.PieceIsElementary sa.1 sa.2
  /-- Consecutive steps are linked: the atom set surviving before a step is the
  atom set surviving before its predecessor with the predecessor's piece
  removed.  An elementary piece is nonempty, so no step can be repeated. -/
  chain : steps.IsChain fun s t => t.1 = s.1 \ s.2
  /-- The first step is performed on the molecule `start` itself. -/
  head : ∀ sa ∈ steps.head?, sa.1 = start

/-- The atom set that a run leaves behind. -/
def proposition1217Run.remaining (R : M.proposition1217Run) : Finset M.Atom :=
  M.proposition1217Remaining R.start R.steps

/-- What a run leaves behind, unfolded. -/
theorem proposition1217Run.remaining_eq (R : M.proposition1217Run) :
    R.remaining = M.proposition1217Remaining R.start R.steps := rfl

/-- **What a chain of steps leaves behind.**  Along a list of steps whose first
state is `start` and whose consecutive states are linked by the cut, the atom
set left behind is the state of the last step with its piece removed. -/
theorem proposition1217_remaining_eq_of_getLast
    {steps : List (Finset M.Atom × Finset M.Atom)} {start : Finset M.Atom}
    (hchain : steps.IsChain fun s t => t.1 = s.1 \ s.2)
    (hhead : ∀ sa ∈ steps.head?, sa.1 = start)
    {last : Finset M.Atom × Finset M.Atom} (hlast : last ∈ steps.getLast?) :
    M.proposition1217Remaining start steps = last.1 \ last.2 := by
  induction steps generalizing start with
  | nil => simp at hlast
  | cons sa rest ih =>
    have hstart : sa.1 = start := hhead sa (by simp)
    cases rest with
    | nil =>
        have hsa : sa = last := Option.mem_some_iff.mp (by simpa using hlast)
        rw [← hsa, ← hstart]
        rfl
    | cons sb rest' =>
        have hsplit := List.isChain_cons_cons.mp hchain
        have hhead' : ∀ x ∈ (sb :: rest').head?, x.1 = start \ sa.2 := by
          intro x hx
          have hxb : sb = x := Option.mem_some_iff.mp (by simpa using hx)
          rw [← hxb, hsplit.1, hstart]
        exact ih hsplit.2 (start := start \ sa.2) hhead'
          (by simpa using hlast)

/-- The atom set a nonempty run leaves behind is the state of its last step
with the piece of that step removed. -/
theorem proposition1217Run.remaining_of_getLast (R : M.proposition1217Run)
    {last : Finset M.Atom × Finset M.Atom} (hlast : last ∈ R.steps.getLast?) :
    R.remaining = last.1 \ last.2 :=
  proposition1217_remaining_eq_of_getLast R.chain R.head hlast

/-- The paper's `#good` for a run: the number of its steps whose piece is a
good molecule in the sense of Definition 9.4(3). -/
noncomputable def proposition1217Run.goodCount (R : M.proposition1217Run)
    {d : ℕ} (D : M.SplittingData d) : ℕ := by
  classical
  exact R.steps.countP fun sa => decide (M.IsGoodPiece sa.1 sa.2 D)

/-- The paper's `#{4}` for a run. -/
noncomputable def proposition1217Run.fourCount (R : M.proposition1217Run) :
    ℕ := by
  classical
  exact R.steps.countP fun sa => decide (M.PieceIsFour sa.1 sa.2)

/-- **A complete cutting of a molecule into elementary molecules**, recorded as
a run that exhausts the molecule it cuts. -/
structure proposition1217Tally (M : RawIncidence) extends
    M.proposition1217Run where
  /-- "we can cut `MUD` into elementary molecules": the steps exhaust the
  molecule, so no atom of `start` survives them all. -/
  complete : M.proposition1217Remaining start steps = ∅

/-- The paper's `#good` for a recorded cutting: the number of its steps whose
piece is a good molecule in the sense of Definition 9.4(3). -/
noncomputable def proposition1217Tally.goodCount (T : M.proposition1217Tally)
    {d : ℕ} (D : M.SplittingData d) : ℕ :=
  T.toproposition1217Run.goodCount D

/-- The paper's `#{4}` for a recorded cutting. -/
noncomputable def proposition1217Tally.fourCount (T : M.proposition1217Tally) :
    ℕ :=
  T.toproposition1217Run.fourCount

/-- The paper's `#{33B}` for a recorded cutting. -/
noncomputable def proposition1217Tally.thirtyThreeBCount
    (T : M.proposition1217Tally) : ℕ := by
  classical
  exact T.steps.countP fun sa => decide (M.PieceIsThirtyThreeB sa.1 sa.2)

/-- The paper's `#{44}` for a recorded cutting. -/
noncomputable def proposition1217Tally.fortyFourCount
    (T : M.proposition1217Tally) : ℕ := by
  classical
  exact T.steps.countP fun sa => decide (M.PieceIsFortyFour sa.1 sa.2)

/-! ## No step of a run can be repeated -/

/-- An elementary molecule of Definition 8.11 has at least one atom: each of
its five cases names the atoms of the piece. -/
theorem proposition1217_pieceIsElementary_nonempty {S A : Finset M.Atom}
    (h : M.PieceIsElementary S A) : A.Nonempty := by
  rcases h with ⟨n, hA, -⟩ | ⟨n, hA, -⟩ | ⟨n, hA, -⟩ | ⟨m, n, -, hA, -⟩ |
    ⟨m, n, -, hA, -⟩
  · exact hA ▸ Finset.singleton_nonempty n
  · exact hA ▸ Finset.singleton_nonempty n
  · exact hA ▸ Finset.singleton_nonempty n
  · exact hA ▸ Finset.insert_nonempty m {n}
  · exact hA ▸ Finset.insert_nonempty m {n}

/-- **Every state of a chain of steps sits inside the state it starts from.**
Each step passes on what it did not cut, so the atom sets only shrink. -/
theorem proposition1217_state_subset_of_mem
    {steps : List (Finset M.Atom × Finset M.Atom)} {start : Finset M.Atom}
    (hchain : steps.IsChain fun s t => t.1 = s.1 \ s.2)
    (hsub : ∀ sa ∈ steps, sa.2 ⊆ sa.1)
    (hhead : ∀ sa ∈ steps.head?, sa.1 = start)
    {sa : Finset M.Atom × Finset M.Atom} (hmem : sa ∈ steps) :
    sa.1 ⊆ start := by
  induction steps generalizing start with
  | nil => simp at hmem
  | cons s rest ih =>
      obtain ⟨hlink, htail⟩ := List.isChain_cons.mp hchain
      have hs : s.1 = start := hhead s (by simp)
      rcases List.mem_cons.mp hmem with h | h
      · rw [h, hs]
      · have hrest : sa.1 ⊆ s.1 \ s.2 :=
          ih (hchain := htail) (start := s.1 \ s.2)
            (hsub := fun y hy => hsub y (List.mem_cons_of_mem _ hy))
            (hhead := hlink) (hmem := h)
        rw [← hs]
        exact hrest.trans Finset.sdiff_subset

/-- **No step of a run of cuttings can be repeated.**  A step cuts a nonempty
piece out of the atom set that survives before it, and the next step is
performed on exactly what is left, so the states of the steps shrink strictly
and the steps are pairwise distinct.  This is what rules out a record that
performs one profitable cut over and over. -/
theorem proposition1217_steps_nodup
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (hchain : steps.IsChain fun s t => t.1 = s.1 \ s.2)
    (hsub : ∀ sa ∈ steps, sa.2 ⊆ sa.1)
    (hne : ∀ sa ∈ steps, sa.2.Nonempty) : steps.Nodup := by
  induction steps with
  | nil => exact List.nodup_nil
  | cons sa rest ih =>
      obtain ⟨hlink, htail⟩ := List.isChain_cons.mp hchain
      have hsub' : ∀ x ∈ rest, x.2 ⊆ x.1 :=
        fun x hx => hsub x (List.mem_cons_of_mem _ hx)
      refine List.nodup_cons.mpr
        ⟨?_, ih htail hsub' fun x hx => hne x (List.mem_cons_of_mem _ hx)⟩
      intro hmem
      obtain ⟨x, hx⟩ := hne sa List.mem_cons_self
      have hshrink : sa.1 ⊆ sa.1 \ sa.2 :=
        proposition1217_state_subset_of_mem htail hsub' hlink hmem
      have hx1 : x ∈ sa.1 := hsub sa List.mem_cons_self hx
      exact (Finset.mem_sdiff.mp (hshrink hx1)).2 hx

/-- **The steps of a run are pairwise distinct.**  The pieces it cuts are
elementary, hence nonempty, so no step of a run is ever repeated. -/
theorem proposition1217Run.steps_nodup (R : M.proposition1217Run) :
    R.steps.Nodup :=
  proposition1217_steps_nodup R.chain R.piece_subset fun sa hsa =>
    proposition1217_pieceIsElementary_nonempty (R.elementary sa hsa)

/-! ## Performing one cutting after another -/

/-- **Two cuttings performed one after the other.**  A complete cutting of what
a run leaves behind, performed after that run, is a complete cutting of the
molecule the run starts from. -/
def proposition1217Run.appendTally (R : M.proposition1217Run)
    (T : M.proposition1217Tally) (hmid : T.start = R.remaining) :
    M.proposition1217Tally where
  start := R.start
  steps := R.steps ++ T.steps
  piece_subset := fun sa hsa => by
    rcases List.mem_append.mp hsa with h | h
    · exact R.piece_subset sa h
    · exact T.piece_subset sa h
  elementary := fun sa hsa => by
    rcases List.mem_append.mp hsa with h | h
    · exact R.elementary sa h
    · exact T.elementary sa h
  chain := by
    refine R.chain.append T.chain ?_
    intro x hx y hy
    rw [T.head y hy, hmid, R.remaining_of_getLast hx]
  head := fun sa hsa => by
    cases hR : R.steps with
    | nil =>
        rw [hR, List.nil_append] at hsa
        rw [T.head sa hsa, hmid, R.remaining_eq, hR]
        rfl
    | cons s rest =>
        rw [hR, List.cons_append] at hsa
        have hs : s = sa := Option.mem_some_iff.mp (by simpa using hsa)
        rw [← hs]
        exact R.head s (by rw [hR]; rfl)
  complete := by
    rw [proposition1217_remaining_append, ← R.remaining_eq, ← hmid]
    exact T.complete

/-- The good molecules of two cuttings performed one after the other are those
of the first together with those of the second. -/
theorem proposition1217_appendTally_goodCount (R : M.proposition1217Run)
    (T : M.proposition1217Tally) (hmid : T.start = R.remaining) {d : ℕ}
    (D : M.SplittingData d) :
    (R.appendTally T hmid).goodCount D = R.goodCount D + T.goodCount D := by
  show List.countP _ (R.steps ++ T.steps) = _
  exact List.countP_append

/-- The `{4}` molecules of two cuttings performed one after the other are those
of the first together with those of the second. -/
theorem proposition1217_appendTally_fourCount (R : M.proposition1217Run)
    (T : M.proposition1217Tally) (hmid : T.start = R.remaining) :
    (R.appendTally T hmid).fourCount = R.fourCount + T.fourCount := by
  show List.countP _ (R.steps ++ T.steps) = _
  exact List.countP_append

/-- The molecule cut by two cuttings performed one after the other is the
molecule the first one starts from. -/
theorem proposition1217_appendTally_start (R : M.proposition1217Run)
    (T : M.proposition1217Tally) (hmid : T.start = R.remaining) :
    (R.appendTally T hmid).start = R.start := rfl

/-! ## The gain functional and the target inequality (12.11) -/

/-- The left-hand side of (12.11) and of (12.26): `(v/2) · #good - d · #{4}`,
with `v = upsilon d` the constant of Definition 9.4. -/
noncomputable def proposition1217Gain (d good four : ℕ) : ℝ :=
  upsilon d / 2 * (good : ℝ) - (d : ℝ) * (four : ℝ)

/-- **Inequality (12.11)**, printed page 135:

> "`(v/2) · (#good) - d · (#{4}) >= (C11*)^(-1) · rho`" -/
def proposition1217Equation1211 (d good four : ℕ) (cEleven rho : ℝ) : Prop :=
  cEleven⁻¹ * rho ≤ proposition1217Gain d good four

/-- **Inequality (12.26)**, printed page 151:

> "`(v/2) · (#good) - d · (#{4}) >= (C4*)^(-1) · rho'''`" -/
def proposition1217Equation1226 (d good four : ℕ) (cFour rho3 : ℝ) : Prop :=
  cFour⁻¹ * rho3 ≤ proposition1217Gain d good four

/-! ## "This clearly implies (12.11)" -/

/-- The arithmetic that both parts of the proof of Proposition 12.17 call
"this clearly implies (12.11)": a lower bound `a · rho'''` on `#good`, an upper
bound `b · rho'''` on `#{4}`, and a lower bound `c · rho` on `rho'''` combine
into a lower bound on the gain, provided the net coefficient
`(v/2) · a - d · b` is nonnegative. -/
theorem proposition1217_gain_of_bounds {d good four : ℕ}
    {a b c rho rho3 target : ℝ} (hgood : a * rho3 ≤ (good : ℝ))
    (hfour : (four : ℝ) ≤ b * rho3) (hrho3 : c * rho ≤ rho3)
    (hnet : 0 ≤ upsilon d / 2 * a - (d : ℝ) * b)
    (htarget : target ≤ (upsilon d / 2 * a - (d : ℝ) * b) * (c * rho)) :
    target ≤ proposition1217Gain d good four := by
  have hu2 : (0 : ℝ) ≤ upsilon d / 2 :=
    div_nonneg (upsilon_pos d).le (by norm_num)
  have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hstep : upsilon d / 2 * (a * rho3) - (d : ℝ) * (b * rho3) ≤
      proposition1217Gain d good four :=
    le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left hgood hu2) _)
      (sub_le_sub_left (mul_le_mul_of_nonneg_left hfour hd) _)
  calc target
      ≤ (upsilon d / 2 * a - (d : ℝ) * b) * (c * rho) := htarget
    _ ≤ (upsilon d / 2 * a - (d : ℝ) * b) * rho3 :=
        mul_le_mul_of_nonneg_left hrho3 hnet
    _ = upsilon d / 2 * (a * rho3) - (d : ℝ) * (b * rho3) := by
        rw [sub_mul, mul_assoc, mul_assoc]
    _ ≤ proposition1217Gain d good four := hstep

/-- **Proof part 1 of Proposition 12.17, the final step.**

> "`#good >= rho'''/8`, `#{4} <= 200(C5*)^(-1) · rho'''`;
> `rho''' >= (C7*)^(-10L) · rho` ... This clearly implies (12.11)."

The factor `cSevenPow` stands for the paper's `(C7*)^(-10L)`.  The two
hypotheses on the constants are the choice of `C11*`, which the paper leaves to
the convention of Definition 1.6(2). -/
theorem proposition1217_partOne_equation1211 {d good four : ℕ}
    {cFive cSevenPow cEleven rho rho3 : ℝ} (hgood : rho3 / 8 ≤ (good : ℝ))
    (hfour : (four : ℝ) ≤ 200 * cFive⁻¹ * rho3)
    (hrho3 : cSevenPow * rho ≤ rho3)
    (hnet : 0 ≤ upsilon d / 2 * (1 / 8) - (d : ℝ) * (200 * cFive⁻¹))
    (hconst : cEleven⁻¹ * rho ≤
      (upsilon d / 2 * (1 / 8) - (d : ℝ) * (200 * cFive⁻¹)) *
        (cSevenPow * rho)) :
    proposition1217Equation1211 d good four cEleven rho := by
  refine proposition1217_gain_of_bounds ?_ hfour hrho3 hnet hconst
  rw [one_div_mul_eq_div]
  exact hgood

/-- **Proof part 2 of Proposition 12.17, the final step.**

> "`#good >= (4C2*)^(-1) · rho'''`, `#{4} <= 2(C3*)^(-1) · rho'''`;
> `rho''' >= (C8*)^(-1) · rho`, which implies (12.11)." -/
theorem proposition1217_partTwo_equation1211 {d good four : ℕ}
    {cTwo cThree cEight cEleven rho rho3 : ℝ}
    (hgood : (4 * cTwo)⁻¹ * rho3 ≤ (good : ℝ))
    (hfour : (four : ℝ) ≤ 2 * cThree⁻¹ * rho3)
    (hrho3 : cEight⁻¹ * rho ≤ rho3)
    (hnet : 0 ≤ upsilon d / 2 * (4 * cTwo)⁻¹ - (d : ℝ) * (2 * cThree⁻¹))
    (hconst : cEleven⁻¹ * rho ≤
      (upsilon d / 2 * (4 * cTwo)⁻¹ - (d : ℝ) * (2 * cThree⁻¹)) *
        (cEight⁻¹ * rho)) :
    proposition1217Equation1211 d good four cEleven rho :=
  proposition1217_gain_of_bounds hgood hfour hrho3 hnet hconst

/-! ## The statement of Proposition 12.17 -/

/-- **Proposition 12.17, first sentence.**

> "Suppose `M` satisfies the assumptions in Reduction 1, and we apply the layer
> selection process in Definition 12.12.  Then, Proposition 9.7 is true if `zD`
> is absent."

This is a *statement*, not a theorem: nothing in this file proves it.  The
three hypotheses that name machinery this project does not carry appear as
explicit propositional parameters `reductionOne`, `layerSelection` and
`zetaDAbsent`; the conclusion "Proposition 9.7 is true" is (12.11) for some
complete cutting of `M` itself into elementary molecules, by Reduction 1. -/
def proposition1217StatementInitialLink (M : RawIncidence) {d : ℕ}
    (D : M.SplittingData d) (reductionOne layerSelection zetaDAbsent : Prop)
    (cEleven rho : ℝ) : Prop :=
  reductionOne → layerSelection → zetaDAbsent →
    ∃ T : M.proposition1217Tally, T.start = M.atomFinset ∧
      proposition1217Equation1211 d (T.goodCount D) T.fourCount cEleven rho

/-- **Proposition 12.17, second sentence.**

> "Moreover, recall the definition of weak degeneracy in Definition 12.16.  If
> `G <= (C3*)^(-1) · rho'''` (with `G` defined in Proposition 12.15) and we make
> the restriction that there exist at least `B := (C2*)^(-1) · rho'''` weakly
> degenerate atoms and atom pairs in `V` (by inserting an indicator function
> `1_wea.deg`), then Proposition 9.7 is also true."

This is a *statement*, not a theorem: nothing in this file proves it.  `G` and
`V` are the quantities of Definition 12.14, supplied here as parameters; the
number of weakly degenerate atoms and pairs in `V` is the count of Definition
12.16 formalised above, and the cutting produced is again a cutting of `M`
itself. -/
def proposition1217StatementWeaklyDegenerate (M : RawIncidence) {d : ℕ}
    (D : M.SplittingData d) (reductionOne layerSelection zetaDExists : Prop)
    (V : Finset M.Atom) (G : ℕ) (cTwo cThree cEleven rho rho3 : ℝ) : Prop :=
  reductionOne → layerSelection → zetaDExists →
    (G : ℝ) ≤ cThree⁻¹ * rho3 →
    cTwo⁻¹ * rho3 ≤ (M.definition1216WeakDegeneracyCount D V : ℝ) →
      ∃ T : M.proposition1217Tally, T.start = M.atomFinset ∧
        proposition1217Equation1211 d (T.goodCount D) T.fourCount cEleven rho

/-- **Proposition 12.17.**  The conjunction of its two sentences.

This is a *statement*, not a theorem: nothing in this file proves it, and no
declaration below may be read as a proof of it. -/
def proposition1217Statement (M : RawIncidence) {d : ℕ}
    (D : M.SplittingData d)
    (reductionOne layerSelection zetaDAbsent zetaDExists : Prop)
    (V : Finset M.Atom) (G : ℕ) (cTwo cThree cEleven rho rho3 : ℝ) : Prop :=
  M.proposition1217StatementInitialLink D reductionOne layerSelection
      zetaDAbsent cEleven rho ∧
    M.proposition1217StatementWeaklyDegenerate D reductionOne layerSelection
      zetaDExists V G cTwo cThree cEleven rho rho3

/-- **The alternative left open after Proposition 12.17**, printed page 150:

> "either `G >= (C3*)^(-1) · rho'''` with `G` defined in Proposition 12.15 or we
> can restrict the number of weakly degenerate atoms and pairs in `V` to be
> less than `(C2*)^(-1) · rho'''`". -/
def proposition1217RemainingAlternative (M : RawIncidence) {d : ℕ}
    (D : M.SplittingData d) (V : Finset M.Atom) (G : ℕ)
    (cTwo cThree rho3 : ℝ) : Prop :=
  cThree⁻¹ * rho3 ≤ (G : ℝ) ∨
    (M.definition1216WeakDegeneracyCount D V : ℝ) < cTwo⁻¹ * rho3

/-- The alternative of the summarising paragraph is exactly the failure of the
two hypotheses of the second sentence of Proposition 12.17. -/
theorem proposition1217_remainingAlternative_of_not_hypotheses {d : ℕ}
    {D : M.SplittingData d} {V : Finset M.Atom} {G : ℕ} {cTwo cThree rho3 : ℝ}
    (h : ¬ ((G : ℝ) ≤ cThree⁻¹ * rho3 ∧
      cTwo⁻¹ * rho3 ≤ (M.definition1216WeakDegeneracyCount D V : ℝ))) :
    M.proposition1217RemainingAlternative D V G cTwo cThree rho3 := by
  by_cases hG : (G : ℝ) ≤ cThree⁻¹ * rho3
  · refine Or.inr ?_
    by_contra hcount
    exact h ⟨hG, not_lt.mp hcount⟩
  · exact Or.inl (not_le.mp hG).le

/-! ## The UD molecule of Section 13 -/

/-- The two-layer molecule `MUD = MU ∪ MD` of Proposition 12.15(3), recorded as
the surviving atom set together with its decomposition. -/
structure proposition1217UD (M : RawIncidence) where
  /-- The surviving atom set `MUD` of the two-layer molecule. -/
  state : Finset M.Atom
  /-- The part `MU`. -/
  upper : Finset M.Atom
  /-- The part `MD`. -/
  lower : Finset M.Atom
  /-- "`MUD = MU ∪ MD`". -/
  union_eq : upper ∪ lower = state
  /-- "`MD := MUD \ MU`", so the two parts are disjoint. -/
  disjoint_parts : Disjoint upper lower

/-- The atoms of `MU` survive in `MUD`. -/
theorem proposition1217_upper_subset_state (U : M.proposition1217UD) :
    U.upper ⊆ U.state := by
  rw [← U.union_eq]
  exact Finset.subset_union_left

/-- The atoms of `MD` survive in `MUD`. -/
theorem proposition1217_lower_subset_state (U : M.proposition1217UD) :
    U.lower ⊆ U.state := by
  rw [← U.union_eq]
  exact Finset.subset_union_right

/-- **Section 13, the notion of UD molecule**, printed page 151:

> "if a molecule `MUD = MU ∪ MD` satisfies that (a) each of `MU` and `MD` is a
> forest and has no deg 2 atoms, and (b) no atom in `MD` is parent of any atom
> in `MU`, then we say it is a UD molecule."

"Has no deg 2 atoms" is read with the degree of Definition 8.1(2) in the state
`MUD`, which is the degree the paper uses throughout Section 12. -/
def proposition1217IsUDMolecule (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (U : M.proposition1217UD) : Prop :=
  M.IsForestIn hbond U.upper ∧ M.IsForestIn hbond U.lower ∧
    (∀ a ∈ U.upper, M.degreeIn U.state a ≠ 2) ∧
    (∀ a ∈ U.lower, M.degreeIn U.state a ≠ 2) ∧
    (∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)

/-- **Section 13, the notion of canonical UD molecule**, printed page 151:

> "If in addition `MU` has no C-top fixed end and `MD` has no C-bottom fixed
> end, then we say `MUD` is canonical." -/
def proposition1217IsCanonicalUD (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (U : M.proposition1217UD) : Prop :=
  M.proposition1217IsUDMolecule hbond U ∧
    M.NoCTopFixedEndIn U.state U.upper ∧
    M.NoCBottomFixedEndIn U.state U.lower

/-! ## UD connections -/

/-- **Proposition 12.15(3c).**

> "Define the set of UD connections to be the set of bonds connecting an atom
> in `MU` and an atom in `MD`."

A bond of the original molecule is still a bond of the state `MUD` exactly
when its maximal ov-segment is intact there. -/
def proposition1217IsUDConnection (M : RawIncidence) (U : M.proposition1217UD)
    (e : M.Edge) : Prop :=
  M.SegmentIntact U.state e ∧
    ∃ a ∈ U.upper, ∃ b ∈ U.lower, M.ParentVia e a b ∨ M.ParentVia e b a

/-- "its `MD` endpoint": the endpoint of a UD connection that lies in `MD`. -/
def proposition1217LowerEndpoint (M : RawIncidence) (U : M.proposition1217UD)
    (e : M.Edge) (b : M.Atom) : Prop :=
  b ∈ U.lower ∧ ∃ a ∈ U.upper, M.ParentVia e a b ∨ M.ParentVia e b a

/-- "belong to the same connected component of `MD`". -/
def proposition1217SameLowerComponent (M : RawIncidence)
    (U : M.proposition1217UD) (a b : M.Atom) : Prop :=
  ∃ ha : a ∈ U.lower, ∃ hb : b ∈ U.lower,
    M.SameBondComponentWithin U.lower ⟨a, ha⟩ ⟨b, hb⟩

/-- Every atom of `MD` lies in its own component of `MD`. -/
theorem proposition1217_sameLowerComponent_refl {U : M.proposition1217UD}
    {a : M.Atom} (ha : a ∈ U.lower) :
    M.proposition1217SameLowerComponent U a a :=
  ⟨ha, ha, Relation.EqvGen.refl _⟩

/-- Lying in the same component of `MD` is a symmetric relation. -/
theorem proposition1217_sameLowerComponent_symm {U : M.proposition1217UD}
    {a b : M.Atom} (h : M.proposition1217SameLowerComponent U a b) :
    M.proposition1217SameLowerComponent U b a := by
  obtain ⟨ha, hb, hrel⟩ := h
  exact ⟨hb, ha, Relation.EqvGen.symm _ _ hrel⟩

/-- **Proposition 12.15(3c).**

> "We say two UD connections are connected via `MD`, if the `MD` endpoints of
> them belong to the same connected component of `MD`." -/
def proposition1217ConnectedViaLower (M : RawIncidence)
    (U : M.proposition1217UD) (e e' : M.Edge) : Prop :=
  ∃ b b' : M.Atom, M.proposition1217LowerEndpoint U e b ∧
    M.proposition1217LowerEndpoint U e' b' ∧
    M.proposition1217SameLowerComponent U b b'

/-- **Reduction 2(iii), the property asked of each selected UD connection**:

> "each UD connection is either connected to another UD connection via `MD`, or
> has its `MD` endpoint belonging to component of `MD` that contains a deg 3
> atom." -/
def proposition1217IsGoodUDConnection (M : RawIncidence)
    (U : M.proposition1217UD) (e : M.Edge) : Prop :=
  M.proposition1217IsUDConnection U e ∧
    ((∃ e' : M.Edge, e' ≠ e ∧ M.proposition1217IsUDConnection U e' ∧
        M.proposition1217ConnectedViaLower U e e') ∨
      ∃ b : M.Atom, M.proposition1217LowerEndpoint U e b ∧
        ∃ a : M.Atom, M.proposition1217SameLowerComponent U a b ∧
          M.degreeIn U.state a = 3)

/-! ## Reduction 2 -/

/-- "The number of full components of `MU`": the components of the bond graph
induced by `MU` all of whose atoms still have degree 4 in `MUD`.  Definition
8.1(3) calls a molecule full when it has no fixed end, which for a surviving
atom is degree 4. -/
noncomputable def proposition1217FullComponentNumber (M : RawIncidence)
    (U : M.proposition1217UD) : ℕ :=
  Nat.card {c : M.BondComponent U.upper //
    ∀ a ∈ M.componentOfClass U.upper c, M.degreeIn U.state a = 4}

/-- **Reduction 2(ii), second half**:

> "Each component in `MD` either has at least two bonds connecting to `MU`, or
> has one bond connecting to `MU` and one deg 3 atom." -/
def proposition1217LowerComponentsCondition (M : RawIncidence)
    (U : M.proposition1217UD) : Prop :=
  ∀ b ∈ U.lower,
    (∃ e e' : M.Edge, e ≠ e' ∧
        (∃ n : M.Atom, M.proposition1217LowerEndpoint U e n ∧
          M.proposition1217SameLowerComponent U n b) ∧
        ∃ n' : M.Atom, M.proposition1217LowerEndpoint U e' n' ∧
          M.proposition1217SameLowerComponent U n' b) ∨
      ((∃ e : M.Edge, ∃ n : M.Atom, M.proposition1217LowerEndpoint U e n ∧
          M.proposition1217SameLowerComponent U n b) ∧
        ∃ a : M.Atom, M.proposition1217SameLowerComponent U a b ∧
          M.degreeIn U.state a = 3)

/-- **Reduction 2**, printed page 151: the properties (3a)--(3c) of Proposition
12.15 that the proof of Proposition 12.18 relies on. -/
structure proposition1217ReductionTwo (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (U : M.proposition1217UD)
    (rho3 cFive : ℝ) : Prop where
  /-- (i) "Each of `MU` and `MD` is a forest and has no deg 2 atoms.  No atom
  in `MD` is a parent of any atom in `MU`, and `MU` (resp. `MD`) has no C-top
  (resp. C-bottom) fixed end." -/
  canonical : M.proposition1217IsCanonicalUD hbond U
  /-- (ii), first half: "The number of full components of `MU` is at most
  `10(C5*)^(-1) · rho'''`." -/
  fullComponents :
    (M.proposition1217FullComponentNumber U : ℝ) ≤ 10 * cFive⁻¹ * rho3
  /-- (ii), second half: "Each component in `MD` either has at least two bonds
  connecting to `MU`, or has one bond connecting to `MU` and one deg 3
  atom." -/
  lowerComponents : M.proposition1217LowerComponentsCondition U
  /-- (iii) "There exist at least `(rho'''/4)` many UD connections, such that
  each UD connection is either connected to another UD connection via `MD`, or
  has its `MD` endpoint belonging to component of `MD` that contains a deg 3
  atom." -/
  connections : ∃ E : Finset M.Edge, rho3 / 4 ≤ (E.card : ℝ) ∧
    ∀ e ∈ E, M.proposition1217IsGoodUDConnection U e

/-! ## The residual interface into Proposition 12.18 -/

/-- Everything Proposition 12.18 consumes: the canonical UD object produced by
Option 1 of Definition 12.14 together with Reduction 2, the lower bound
`rho''' >= (C8*)^(-1) · rho`, and the alternative

> "either the number of components of `MD` satisfies
> `#comp(MD) >= (C3*)^(-1) · rho'''`, or (we can restrict by some indicator
> function such that) the number of weakly degenerate atoms and pairs in `MD`
> is less than `(C2*)^(-1) · rho'''`."

No field of this record asserts the conclusion (12.26); that conclusion is the
separate predicate `proposition1217Prop1218Conclusion`. -/
structure proposition1217Prop1218Input (M : RawIncidence) (d : ℕ)
    (hbond : M.BondOrientationWellFormed) where
  /-- The canonical UD object `MUD = MU ∪ MD`. -/
  ud : M.proposition1217UD
  /-- The selected sub-case, carrying the variables of Definition 7.3(1). -/
  data : M.SplittingData d
  /-- The density `rho` of Proposition 9.7. -/
  rho : ℝ
  /-- The density `rho'''` of Definition 12.12(3). -/
  rhoTriplePrime : ℝ
  /-- The constant `C2*`. -/
  cTwo : ℝ
  /-- The constant `C3*`. -/
  cThree : ℝ
  /-- The constant `C5*`. -/
  cFive : ℝ
  /-- The constant `C8*`. -/
  cEight : ℝ
  /-- "a molecule satisfying the properties (3a)--(3c) in Proposition
  12.15". -/
  reduction : M.proposition1217ReductionTwo hbond ud rhoTriplePrime cFive
  /-- "with some `rho''' >= (C8*)^(-1) · rho`". -/
  rhoTriplePrime_lower : cEight⁻¹ * rho ≤ rhoTriplePrime
  /-- "either `#comp(MD) >= (C3*)^(-1) · rho'''`, or ... the number of weakly
  degenerate atoms and pairs in `MD` is less than `(C2*)^(-1) · rho'''`". -/
  alternative :
    cThree⁻¹ * rhoTriplePrime ≤ (M.bondComponentNumber ud.lower : ℝ) ∨
      (M.definition1216WeakDegeneracyCount data ud.lower : ℝ) <
        cTwo⁻¹ * rhoTriplePrime

/-- **The conclusion of Proposition 12.18**, printed page 151:

> "we can cut `MUD` into elementary molecules such that `#{44} = 0` and each
> `{33B}` molecule is good, and moreover
> `(v/2) · (#good) - d · (#{4}) >= (C4*)^(-1) · rho'''`."

"we can cut `MUD`" is the first conjunct: the complete cutting produced is a
cutting of the two-layer molecule `U` itself, not of some unrelated
molecule. -/
def proposition1217Prop1218Conclusion (M : RawIncidence) {d : ℕ}
    (D : M.SplittingData d) (U : M.proposition1217UD) (cFour rho3 : ℝ) :
    Prop :=
  ∃ T : M.proposition1217Tally, T.start = U.state ∧ T.fortyFourCount = 0 ∧
    (∀ sa ∈ T.steps, M.PieceIsThirtyThreeB sa.1 sa.2 →
      M.IsGoodPiece sa.1 sa.2 D) ∧
    proposition1217Equation1226 d (T.goodCount D) T.fourCount cFour rho3

/-- **Proposition 12.18**, printed page 151.

This is the downstream obligation of this module: it is stated, never proved,
and no declaration in this file may be read as a proof of it.  It is the
implication from `proposition1217Prop1218Input` to
`proposition1217Prop1218Conclusion`. -/
def proposition1217Prop1218Obligation (M : RawIncidence) (d : ℕ)
    (hbond : M.BondOrientationWellFormed) (cFour : ℝ) : Prop :=
  ∀ I : M.proposition1217Prop1218Input d hbond,
    M.proposition1217Prop1218Conclusion I.data I.ud cFour I.rhoTriplePrime

/-- The residue that Option 1 of Definition 12.14 leaves behind: the cuttings
Option 1 has already performed, recorded as a run that starts from the whole
molecule `M` and leaves exactly `MUD` behind, together with the input of
Proposition 12.18 that `MUD` provides and the cost already paid, namely the
number of `{4}` molecules Option 1 has created, bounded by Proposition
12.15(1). -/
structure proposition1217Residual (M : RawIncidence) (d : ℕ)
    (hbond : M.BondOrientationWellFormed) where
  /-- The input of Proposition 12.18 produced by Option 1. -/
  input : M.proposition1217Prop1218Input d hbond
  /-- The cuttings performed by Option 1, in the order in which they are
  performed. -/
  optionOne : M.proposition1217Run
  /-- Option 1 cuts the molecule `M` of Proposition 9.7. -/
  optionOne_start : optionOne.start = M.atomFinset
  /-- "We then apply Option 1 in Definition 12.14 and reduce to the molecule
  `MUD`": what Option 1 leaves behind is exactly the two-layer molecule that
  Proposition 12.18 receives. -/
  optionOne_remaining : optionOne.remaining = input.ud.state
  /-- Proposition 12.15(1): "The contribution of cuttings in Option 1 to
  `#{4}` is at most `100(C5*)^(-1) · rho'''`." -/
  optionOneFour_le : (optionOne.fourCount : ℝ) ≤
    100 * input.cFive⁻¹ * input.rhoTriplePrime

/-! ## "(12.11) now follows from the following" -/

/-- The arithmetic of the reduction paragraph on printed page 151: (12.26) for
the UD part, plus the upper bound on the contribution of Option 1 to `#{4}`,
plus `rho''' >= (C8*)^(-1) · rho`, give (12.11) for the whole molecule. -/
theorem proposition1217_equation1211_of_equation1226
    {d goodTotal fourTotal goodUD fourUD optionFour : ℕ}
    {cFour cFive cEight cEleven rho rho3 : ℝ} (hgood : goodUD ≤ goodTotal)
    (hfour : (fourTotal : ℝ) ≤ (optionFour : ℝ) + (fourUD : ℝ))
    (hopt : (optionFour : ℝ) ≤ 100 * cFive⁻¹ * rho3)
    (h1226 : proposition1217Equation1226 d goodUD fourUD cFour rho3)
    (hrho3 : cEight⁻¹ * rho ≤ rho3)
    (hnet : 0 ≤ cFour⁻¹ - (d : ℝ) * (100 * cFive⁻¹))
    (hconst : cEleven⁻¹ * rho ≤
      (cFour⁻¹ - (d : ℝ) * (100 * cFive⁻¹)) * (cEight⁻¹ * rho)) :
    proposition1217Equation1211 d goodTotal fourTotal cEleven rho := by
  have hu2 : (0 : ℝ) ≤ upsilon d / 2 :=
    div_nonneg (upsilon_pos d).le (by norm_num)
  have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hcost : (d : ℝ) * (optionFour : ℝ) ≤ (d : ℝ) * (100 * cFive⁻¹ * rho3) :=
    mul_le_mul_of_nonneg_left hopt hd
  have hdrop : cFour⁻¹ * rho3 - (d : ℝ) * (100 * cFive⁻¹ * rho3) ≤
      proposition1217Gain d goodUD fourUD - (d : ℝ) * (optionFour : ℝ) :=
    le_trans (sub_le_sub_right h1226 _) (sub_le_sub_left hcost _)
  have hregroup : proposition1217Gain d goodUD fourUD -
        (d : ℝ) * (optionFour : ℝ) =
      upsilon d / 2 * (goodUD : ℝ) -
        ((d : ℝ) * (optionFour : ℝ) + (d : ℝ) * (fourUD : ℝ)) := by
    show upsilon d / 2 * (goodUD : ℝ) - (d : ℝ) * (fourUD : ℝ) -
        (d : ℝ) * (optionFour : ℝ) = _
    rw [sub_right_comm, sub_sub]
  have hfinal : upsilon d / 2 * (goodUD : ℝ) -
        ((d : ℝ) * (optionFour : ℝ) + (d : ℝ) * (fourUD : ℝ)) ≤
      proposition1217Gain d goodTotal fourTotal := by
    rw [← mul_add]
    exact le_trans
      (sub_le_sub_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hgood) hu2) _)
      (sub_le_sub_left (mul_le_mul_of_nonneg_left hfour hd) _)
  calc cEleven⁻¹ * rho
      ≤ (cFour⁻¹ - (d : ℝ) * (100 * cFive⁻¹)) * (cEight⁻¹ * rho) := hconst
    _ ≤ (cFour⁻¹ - (d : ℝ) * (100 * cFive⁻¹)) * rho3 :=
        mul_le_mul_of_nonneg_left hrho3 hnet
    _ = cFour⁻¹ * rho3 - (d : ℝ) * (100 * cFive⁻¹ * rho3) := by
        rw [sub_mul, mul_assoc]
    _ ≤ proposition1217Gain d goodUD fourUD - (d : ℝ) * (optionFour : ℝ) :=
        hdrop
    _ = upsilon d / 2 * (goodUD : ℝ) -
        ((d : ℝ) * (optionFour : ℝ) + (d : ℝ) * (fourUD : ℝ)) := hregroup
    _ ≤ proposition1217Gain d goodTotal fourTotal := hfinal

/-- **The reduction paragraph of printed page 151, as an implication.**

> "Using also the upper bound on the contribution to `#{4}` of Option 1 in
> Definition 12.14 (proved in Proposition 12.15), we see that Proposition 9.7
> (i.e. (12.11)) now follows from the following"

Granted the obligation of Proposition 12.18, the cuttings of Option 1 followed
by the cutting of `MUD` that the obligation supplies form a complete cutting of
the whole molecule `M` into elementary molecules, and that cutting satisfies
(12.11).  The two hypotheses on the constants are the choice of `C11*`. -/
theorem proposition1217_residual_equation1211 {d : ℕ}
    {hbond : M.BondOrientationWellFormed}
    (R : M.proposition1217Residual d hbond) {cFour cEleven : ℝ}
    (hobl : M.proposition1217Prop1218Obligation d hbond cFour)
    (hnet : 0 ≤ cFour⁻¹ - (d : ℝ) * (100 * R.input.cFive⁻¹))
    (hconst : cEleven⁻¹ * R.input.rho ≤
      (cFour⁻¹ - (d : ℝ) * (100 * R.input.cFive⁻¹)) *
        (R.input.cEight⁻¹ * R.input.rho)) :
    ∃ T : M.proposition1217Tally, T.start = M.atomFinset ∧
      proposition1217Equation1211 d (T.goodCount R.input.data) T.fourCount
        cEleven R.input.rho := by
  obtain ⟨TUD, hstart, -, -, h1226⟩ := hobl R.input
  have hmid : TUD.start = R.optionOne.remaining := by
    rw [hstart, R.optionOne_remaining]
  have hgood : TUD.goodCount R.input.data ≤
      (R.optionOne.appendTally TUD hmid).goodCount R.input.data := by
    rw [proposition1217_appendTally_goodCount]
    exact Nat.le_add_left _ _
  have hfour : ((R.optionOne.appendTally TUD hmid).fourCount : ℝ) ≤
      (R.optionOne.fourCount : ℝ) + (TUD.fourCount : ℝ) := by
    rw [proposition1217_appendTally_fourCount, Nat.cast_add]
  refine ⟨R.optionOne.appendTally TUD hmid, ?_, ?_⟩
  · rw [proposition1217_appendTally_start]
    exact R.optionOne_start
  · exact proposition1217_equation1211_of_equation1226 hgood hfour
      R.optionOneFour_le h1226 R.input.rhoTriplePrime_lower hnet hconst

end RawIncidence

end Boltzmann.Molecule
