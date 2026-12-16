module

public import Boltzmann.Molecule.Cutting.Section122
public import Boltzmann.Molecule.Cutting.GainBranches
public import Boltzmann.Molecule.Cutting.Splitting

/-!
# Lemma 12.6: non-primitive pairs cut as `{33A}` molecules

Locked source: arXiv:2408.07818v3 (Deng-Hani-Ma), printed page 135.

## The printed statement and proof, verbatim

> "Lemma 12.6.  For each `{33A}` molecule `{n, n'}` obtained in any cutting
> sequence after any deletion of O-atoms, if the atom pair `{n, n'}` is not
> primitive in `M` before any operation, then by splitting into 2 sub-cases,
> we can either make this `{33A}` molecule good, or cut it into a good `{3}`
> and a normal `{2}` molecule."

> "Proof.  Consider any `{33A}` molecule `{n, n'}` that is not primitive
> before any operation, and let `qj` be as in Definition 12.4.  Note that `n`
> and `n'` must belong to the same (original) layer `M_l'` (otherwise
> `{n, n'}` is good by Definition 9.4), and so does every `qj`.  Consider the
> cycle formed by the ov-segments from `qj` to `qj+1` (with `n = q0` and
> `n' = qr+1`) and from `n'` to `n`, which is contained in the single layer
> `M_l'`.  By Proposition 10.4 (3), we see that both `n` and `n'` must be
> C-atom.  Moreover the C-atoms `qj`, and the ov-adjacency relations between
> them, are not affected by deletion of O-atoms.  Now, consider the C-atom
> `q1` which is ov-child of `n`, and `qr` which is ov-parent of `n'` (they
> could be the same atom)."

> "   Consider any cutting sequence.  If `q1`, or any (O-) atom `r` in the
> ov-segment between `q1` and `n` is cut before `{n, n'}` (i.e. belongs to a
> molecule after cutting that is `<cut` `{n, n'}`), then we can make the
> splitting depending on whether (i) `|t_n - t_n'| >= e^v` or (ii)
> `|t_n - t_n'| <= e^v`.  In case (i) the `{n, n'}` is already good by
> Definition 9.4; in case (ii), due to the ov-child relations we have
>                    `t_n >= t_r >= t_q1 >= ... >= t_qr+1 = t_n'`,
> in particular `|t_n - t_n'| <= e^v` implies that
>                    `|t_n - t_r| <= e^v`,   `|t_n' - t_r| <= e^v`.
> Now we may cut either `n` or `n'` from `{n, n'}` as a `{3}` molecule such
> that the remaining atom becomes a `{2}` molecule (one of the two choices
> must be possible due to the definition of `{33A}` molecules), then this
> `{3}` molecule will be good by Definition 9.4, so the lemma is proved."

> "   In the same way, if `qr`, or any (O-) atom `r` in the ov-segment between
> `qr` and `n'` is cut before `{n, n'}`, then the lemma is also proved by the
> same arguments as above."

> "   Finally, if none of `q1`, `qr` and none of the above-mentioned O-atoms
> is cut before `{n, n'}`, then at the time `{n, n'}` is cut, the atom `n`
> cannot have any bottom fixed end (because it is ov-parent of `n'`, and the
> ov-segment between `n` and `q1` does not lead to any fixed end at `n` as the
> other atoms on this ov-segment are all cut after `n`); in the same way `n'`
> has no top fixed end at the time `{n, n'}` is cut.  However `{n, n'}` is a
> `{33}` molecule, which means that `n` must have a top fixed end and `n'` has
> a bottom fixed end, and thus `{n, n'}` will be a `{33B}` molecule instead of
> `{33A}`, contradiction.  This completes the proof."

## Definition 12.4, printed page 132, verbatim

> "We also define an atom pair `{n, n'}` in `M` to be primitive, if they are
> in the same layer (`l[n] = l[n']`), `n` is ov-parent of `n'`, and there do
> not exist C-atoms `qj` (`1 <= j <= r`) with `r >= 1`, such that `qj+1` is
> ov-child of `qj` for each `j` with `q0 = n` and `qr+1 = n'`."

Primitivity is `RawIncidence.IsPrimitivePair` of `RefinedLayers.lean`, whose
chain clause is `RawIncidence.HasCOvChain`.  What Lemma 12.6 uses is the
negation: for a pair in one layer with `n` an ov-parent of `n'`, failing to be
primitive is exactly the existence of the chain `q1, ..., qr`, which is
`l126_hasCOvChain_of_not_isPrimitivePair` below.

## Definition 9.4, printed page 83, the two clauses used

> "(3a) Any `{3}` molecule `X = {n}` with fixed end `e1`, where either the
> extra restriction includes one of the following conditions:
>   `|t_n - t_n'| <= e^v` or ...                                      (9.46)
>     Here in (9.46) we assume that (i) `n'` is an atom in a molecule `Y` with
> `Y <cut X` (Definition 8.16) ..."

> "(3b) Any `{33A}` molecule `X = {n1, n2}` with fixed ends `(e1, e7)`, where
> either the extra restriction includes one of the following conditions:
>   `|x_e1 - x_e7| >= e^(1-v)` or `|v_e1 - v_e7| >= e^(1-v)` or
>   `|t_n1 - t_n2| >= e^v`,                                           (9.47)
> or `l[n1] != l[n2]`."

> "(1a) Any `{2}` molecule." is normal, which is `IsNormalPiece` of
`Good.lean`.

## What this module adds

`Section122.lean` already carries the conclusion predicate
`RawIncidence.lemma126Outcome`, the two sub-cases as predicates, their
exhaustiveness, sub-case (i), the time estimate stated along the ancestor
order of Definition 3.5(2), and the assembly of sub-case (ii).  This module
adds the following, all with the tag `l126`:

* the printed splitting itself as an honest `RawIncidence.Splitting` on the
  configuration type, with its coverage proved rather than assumed and with
  each part tied to the printed sub-case it names (`l126TimeSplitting`,
  `l126_part_zero_iff`, `l126_caseTwo_of_part_one`,
  `l126_timeSplitting_covers`, `l126_timeSplitting_unique`);
* the time chain read along the **ov-child relations** the printed proof
  names, rather than along the ancestor order: `l126TimeMonotoneAlongOvChild`,
  `l126_t_le_of_transGen_ovCStep`, `l126_t_le_of_hasCOvChain`,
  `l126_t_le_of_transGen_ovParent`, `l126_time_gaps` and
  `l126_time_gaps_of_ovChain`;
* the fact that makes the `{3}` molecule of sub-case (ii) a `{3}` molecule,
  namely that an atom of a cut piece has the same degree in the piece and in
  the one-atom piece it is cut into (`l126_pieceDegree_eq_singleton`);
* the `{33B}` structural step of the final paragraph in full:
  `l126_not_pieceIsThirtyThreeA_of_sides` proves that a `{33}` molecule whose
  ov-parent atom carries a top fixed end and whose ov-child atom carries a
  bottom fixed end is a `{33B}` molecule, and `l126_false_of_uncut_ovSegments`
  derives the printed contradiction from the named input
  `l126NoFixedEndFromUncutSegment`, which is the other half of that paragraph
  and is NOT proved here;
* both printed "cut before" paragraphs, in one statement
  `l126_outcome_of_cut_before` whose atom `r` need only lie between `n` and
  `n'` along ov-parenthood, with the two paragraphs named separately as
  `l126_outcome_of_cut_ovChild` and `l126_outcome_of_cut_ovParent`, and with
  `l126_exists_qOne_between` and `l126_exists_qR_between` supplying the
  printed `q1` and `qr` in that form;
* the printed case exhaustion as one statement, stated about the printed
  atoms `q1` and `qr` (`l126ChainEnds`, `l126CutTrichotomy`,
  `l126_outcome_of_trichotomy`), and Lemma 12.6 itself as a single
  proposition (`l126_outcome_of_not_primitive`), in which the printed
  hypothesis "not primitive in `M` before any operation" does the work it
  does in print: it is the only source of the pair `(q1, qr)` that the case
  exhaustion speaks about, supplied by
  `l126_exists_chainEnds_of_hasCOvChain`.

Thirteen declarations below are used by no later proof in this module.  Five
of them are end statements the module is not meant to consume further:
`l126_timeSplitting_numCases`, `l126_timeSplitting_unique`,
`l126_outcome_of_cut_ovChild`, `l126_outcome_of_cut_ovParent` and
`l126_outcome_of_not_primitive` itself.  The other eight lie off the chain of
reasoning that reaches `l126_outcome_of_not_primitive`.  Two of those are
superseded and say so in their own docstrings:
`l126_goodThirtyThreeA_or_layer_eq`, whose disjunct is the layer equality
nothing here reads, and `l126_time_gaps_of_chain`, whose betweenness
hypothesis is too strong for the printed case `r = 1`.  The remaining six are
statements about printed objects kept for the record only:
`l126_transGen_ovParent_of_hasCOvChain`,
`l126_nonFixedPiecePortsIn_eq_singleton`,
`l126_exists_other_atom_of_seesAtom`, `l126_exists_normal_two`,
`l126_pieceIsThirtyThreeB_of_sides` and
`l126_exists_chain_of_not_primitive`.

## Gaps: printed clauses used as hypotheses and not proved here

* `l126BothCAtoms` is the printed sentence "By Proposition 10.4 (3), we see
  that both `n` and `n'` must be C-atom".  Proposition 10.4(3) is not
  formalized in this repository (it needs the cycle theory of a single layer
  and the cluster decomposition of Definition 3.11), so the conclusion is a
  named predicate, carried as a hypothesis by the theorems of the final
  branch, which are the ones that need it.  The predicate is WIDER than the
  printed import: the printed proof first builds "the cycle formed by the
  ov-segments from `qj` to `qj+1` (with `n = q0` and `n' = qr+1`) and from
  `n'` to `n`, which is contained in the single layer `M_l'`", and claims
  "and so does every `qj`" of that layer.  Neither the cycle nor the layer
  claim about the `qj` is formalized here, and assuming the conclusion of
  Proposition 10.4(3) outright swallows both.  The same printed proposition is
  imported elsewhere in this repository in a tighter style:
  `p125Prop104Three` of `Proposition125.lean` is stated for each printed
  descent and each O-atom on it, and concludes only the seriality that the
  printed "in particular" clause adds.  `l126BothCAtoms` is the looser of the
  two available styles: an unconditional conjunction about `n` and `n'` that
  mentions no cycle at all.
* `LayerData.SplittingLayerCompatible` identifies the two layer functions this
  development carries, `LayerData.atomLayer` (Definition 12.4, Definition
  12.8) and `SplittingData.layer` (Definition 9.4(3b)).  The printed `l[n]` is
  one function, but here the opening move "`n` and `n'` must belong to the
  same (original) layer `M_l'` (otherwise `{n, n'}` is good by Definition
  9.4)" needs the bridge before its conclusion can be fed to Definition 12.4.
  It is carried as a hypothesis by `l126_goodThirtyThreeA_or_atomLayer_eq`,
  `l126_goodThirtyThreeA_or_hasCOvChain` and `l126_outcome_of_not_primitive`,
  and it is not discharged anywhere in this repository.
  `l126_goodThirtyThreeA_or_layer_eq` avoids the bridge by producing the
  `SplittingData.layer` equality alone, which no other statement here reads.
* `l126TimeMonotoneAlongOvChild` is the printed "due to the ov-child relations
  we have `t_n >= t_r >= t_q1 >= ... >= t_qr+1 = t_n'`".  The time variable
  `t_n` of Definition 7.3(1) is an abstract field of `SplittingData`, so its
  decrease along ov-parenthood is an input, not a theorem.
* `l126CutBefore` is the printed "`q1`, or any (O-) atom `r` in the ov-segment
  between `q1` and `n` is cut before `{n, n'}` (i.e. belongs to a molecule
  after cutting that is `<cut` `{n, n'}`)".  It is stated with the abstract
  `SplittingData.precedesCut` that Definition 9.4(3a) itself reads.  Two
  deliberate departures from the printed text: the printed parenthesis orders
  the molecule of `r` before the PAIR `{n, n'}`, while the predicate orders it
  before each of the SINGLETON pieces `{n}` and `{n'}`, which are the pieces
  Definition 9.4(3a) is applied to after the cut, and `precedesCut` relates
  neither reading to the other; and the predicate does not require `r` to lie
  outside `A`, since `precedesCut` carries no irreflexivity that would make
  that automatic.  The degenerate instances are therefore not excluded by
  `l126CutBefore` itself; inside `l126_outcome_of_trichotomy` the first branch
  with `r = n` would in addition need `M.OvParent n n` and the second branch
  with `r = n'` would need `M.OvParent n' n'`, neither of which the hypotheses
  of that theorem refute, because no acyclicity of the parent order is assumed
  there.
* `l126NoFixedEndFromUncutSegment` is the printed parenthesis "the ov-segment
  between `n` and `q1` does not lead to any fixed end at `n` as the other
  atoms on this ov-segment are all cut after `n`".  It says of EVERY port of
  `n` on the relevant side -- the port facing `n'` included -- that its
  maximal ov-segment is still intact in the state and carries a second atom.
  Both conjuncts are assumed at every port, and neither is discharged
  anywhere in this module: `l126_exists_other_atom_of_seesAtom` shows that the
  second conjunct WOULD be automatic at the port facing `n'`, but no proof
  here performs that step, and the first conjunct at that same port does not
  follow from `n' ∈ S` either, since the segment may carry further O-atoms
  that the state has already lost.  Which segments a given cutting sequence
  has left intact is a fact about that sequence, which this development does
  not run, so the printed hypothesis "none of `q1`, `qr` and none of the
  above-mentioned O-atoms is cut before `{n, n'}`" is replaced here by this
  consequence of it.
* `l126CutTrichotomy` is the printed case exhaustion itself: "if `q1`, ... is
  cut before `{n, n'}`", "in the same way, if `qr`, ...", "finally, if none of
  `q1`, `qr` and none of the above-mentioned O-atoms is cut before
  `{n, n'}`".  All three branches speak about a cutting sequence, which this
  development has no semantics for, so the disjunction is an input; only the
  passage from each branch to the conclusion of the lemma is proved.  The
  three disjuncts are the three printed branches in order, each stated about
  the printed `q1` and `qr`, which enter as parameters and are supplied from
  the chain of Definition 12.4 in `l126_outcome_of_not_primitive`.  The first
  two disjuncts are WIDER than the printed branches -- they ask only that `r`
  lie at or above `q1` (resp. at or below `qr`) along ov-parenthood, not that
  it lie on the printed ov-segment -- so the assumed disjunction is weaker
  than the printed one and the theorems proved from it are correspondingly
  stronger.  Under the other hypotheses of `l126_outcome_of_trichotomy` the
  third disjunct is refutable by `l126_false_of_uncut_ovSegments`, so what
  the input really supplies is one of the first two branches; it is not the
  conclusion in disguise, since `lemma126Outcome` can also hold through
  `GoodThirtyThreeA` with no cut atom `r` at all.
* "Moreover the C-atoms `qj`, and the ov-adjacency relations between them, are
  not affected by deletion of O-atoms."  Deletion of O-atoms is not an
  operation on `RawIncidence` in this repository, so there is no second
  incidence structure to compare `M` with.  Every statement below reads the
  ov-relations of the one structure `M` while the piece `A` is cut out of a
  state `S`, which is precisely what that printed sentence licenses; nothing
  here proves it.
* The implicit WLOG that, of the two bonded atoms of the `{33}` molecule, `n`
  is the ov-parent of `n'` is an explicit hypothesis `M.OvParent n n'`
  wherever it is needed.  `PieceIsThirtyThree` carries `PieceBondBetween`,
  which together with the port sides would give ov-adjacency, but the
  direction is never derived here.
* The outer quantifier "for each `{33A}` molecule obtained in any cutting
  sequence after any deletion of O-atoms" is not formalized: a cutting
  sequence is the syntax of Definition 8.10 here and has no semantics, so
  every statement below is about one state `S` and one piece `A` of it.
* Reduction 1 of the same printed page -- "each `{33A}` molecule must be good
  with at most `(C12*)^(-1) rho` exceptions" -- is outside this module: it is
  `lemma126ExceptionBound` and `lemma126ReductionOne` of `Section122.lean`,
  where the bound is a real number and the reduction an assumption, not a
  cardinality of a finite set of molecules.  Nothing here counts molecules.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## Definition 12.4: primitivity as Lemma 12.6 uses it -/

/-- **Definition 12.4**, printed page 132, verbatim:

> "We also define an atom pair `{n, n'}` in `M` to be primitive, if they are
> in the same layer (`l[n] = l[n']`), `n` is ov-parent of `n'`, and there do
> not exist C-atoms `qj` (`1 <= j <= r`) with `r >= 1`, such that `qj+1` is
> ov-child of `qj` for each `j` with `q0 = n` and `qr+1 = n'`."

This is the reading of "the atom pair `{n, n'}` is not primitive in `M`" that
the proof of Lemma 12.6 uses: for a pair that already satisfies the first two
clauses, failing to be primitive is exactly the existence of the chain `qj`,
so the proof may "let `qj` be as in Definition 12.4". -/
theorem l126_hasCOvChain_of_not_isPrimitivePair (M : RawIncidence)
    {data : LayerData M} {n n' : M.Atom}
    (hlayer : data.atomLayer n = data.atomLayer n')
    (hov : M.OvParent n n') (h : ¬ M.IsPrimitivePair data n n') :
    M.HasCOvChain n n' := by
  by_contra hchain
  exact h ⟨hlayer, hov, hchain⟩

/-- **Lemma 12.6**, printed page 135, verbatim:

> "Now, consider the C-atom `q1` which is ov-child of `n`".

The chain of Definition 12.4 begins with a C-atom that is an ov-child of
`n`. -/
theorem l126_exists_qOne (M : RawIncidence) {n n' : M.Atom}
    (h : M.HasCOvChain n n') :
    ∃ q : M.Atom, M.OvParent n q ∧ M.atomKind q = .C :=
  M.exists_cOvChild_of_hasCOvChain h

/-- **Lemma 12.6**, printed page 135, verbatim:

> "and `qr` which is ov-parent of `n'` (they could be the same atom)".

The chain of Definition 12.4 ends with a C-atom that is an ov-parent of
`n'`. -/
theorem l126_exists_qR (M : RawIncidence) {n n' : M.Atom}
    (h : M.HasCOvChain n n') :
    ∃ q : M.Atom, M.OvParent q n' ∧ M.atomKind q = .C :=
  M.exists_cOvParent_of_hasCOvChain h

/-- Every ov-child step of the chain of Definition 12.4 is in particular one
ov-parenthood step, so a chain of such steps is a chain of ov-parenthoods. -/
theorem l126_reflTransGen_ovParent_of_ovCStep (M : RawIncidence)
    {a b : M.Atom} (h : Relation.ReflTransGen M.OvCStep a b) :
    Relation.ReflTransGen M.OvParent a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail hstep.1

/-- The same for a chain of at least one ov-child step. -/
theorem l126_transGen_ovParent_of_ovCStep (M : RawIncidence)
    {a b : M.Atom} (h : Relation.TransGen M.OvCStep a b) :
    Relation.TransGen M.OvParent a b := by
  induction h with
  | single hstep => exact Relation.TransGen.single hstep.1
  | tail _ hstep ih => exact ih.tail hstep.1

/-- The chain of Definition 12.4 makes `n'` a descendant of `n` along
ov-parenthood, through the C-atoms `q1, ..., qr`. -/
theorem l126_transGen_ovParent_of_hasCOvChain (M : RawIncidence)
    {a b : M.Atom} (h : M.HasCOvChain a b) :
    Relation.TransGen M.OvParent a b := by
  obtain ⟨q, hchain, hlast⟩ := h
  exact Relation.TransGen.tail'
    (M.l126_reflTransGen_ovParent_of_ovCStep hchain.to_reflTransGen) hlast

/-- **Lemma 12.6**, printed page 135: "the C-atom `q1` which is ov-child of
`n`", together with the rest of the printed chain
`t_q1 >= ... >= t_qr+1 = t_n'` read as ov-parenthood.  This is what the first
printed paragraph needs of `q1`: it lies between `n` and `n'`, one
ov-parenthood step below `n`. -/
theorem l126_exists_qOne_between (M : RawIncidence) {n n' : M.Atom}
    (h : M.HasCOvChain n n') :
    ∃ q : M.Atom, M.atomKind q = .C ∧ M.OvParent n q ∧
      Relation.TransGen M.OvParent q n' := by
  obtain ⟨q, hchain, hlast⟩ := h
  obtain ⟨q₁, hstep, hrest⟩ := Relation.TransGen.head'_iff.mp hchain
  exact ⟨q₁, hstep.2, hstep.1, Relation.TransGen.tail'
    (M.l126_reflTransGen_ovParent_of_ovCStep hrest) hlast⟩

/-- **Lemma 12.6**, printed page 135: "`qr` which is ov-parent of `n'` (they
could be the same atom)", with the printed chain from `n` down to `qr` read as
ov-parenthood.  This is what the second printed paragraph needs of `qr`: it
lies between `n` and `n'`, one ov-parenthood step above `n'`. -/
theorem l126_exists_qR_between (M : RawIncidence) {n n' : M.Atom}
    (h : M.HasCOvChain n n') :
    ∃ q : M.Atom, M.atomKind q = .C ∧
      Relation.TransGen M.OvParent n q ∧ M.OvParent q n' := by
  obtain ⟨q, hchain, hlast⟩ := h
  obtain ⟨_, _, hstep⟩ := Relation.TransGen.tail'_iff.mp hchain
  exact ⟨q, hstep.2, M.l126_transGen_ovParent_of_ovCStep hchain, hlast⟩

/-- **Lemma 12.6**, printed page 135, verbatim:

> "Note that `n` and `n'` must belong to the same (original) layer `M_l'`
> (otherwise `{n, n'}` is good by Definition 9.4)".

The opening dichotomy of the proof, read with the layer function that
Definition 9.4(3b) itself carries, `SplittingData.layer`: either the `{33A}`
molecule is already good by that clause's fourth alternative
`l[n1] != l[n2]`, or the two atoms have the same `SplittingData.layer`.

The second disjunct is NOT the layer equality that the rest of this module
consumes, which is an equality of `LayerData.atomLayer`; crossing between the
two needs `LayerData.SplittingLayerCompatible`, and the version carrying that
bridge is `l126_goodThirtyThreeA_or_atomLayer_eq` below. -/
theorem l126_goodThirtyThreeA_or_layer_eq (M : RawIncidence)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S A : Finset M.Atom} {n n' : M.Atom} {d : ℕ} (D : M.SplittingData d)
    (h33A : M.PieceIsThirtyThreeA S A) (hne : n ≠ n') (hA : A = {n, n'})
    (hdeg : M.pieceDegree S A n = 3) (hdeg' : M.pieceDegree S A n' = 3) :
    M.GoodThirtyThreeA S A D ∨ D.layer n = D.layer n' := by
  by_cases hlayer : D.layer n = D.layer n'
  · exact Or.inr hlayer
  · exact Or.inl
      (M.goodThirtyThreeA_of_layer_ne htop hbottom D h33A hne hA hdeg hdeg'
        hlayer)

/-- **Lemma 12.6**, printed page 135, verbatim:

> "Note that `n` and `n'` must belong to the same (original) layer `M_l'`
> (otherwise `{n, n'}` is good by Definition 9.4)".

The same dichotomy, with its second disjunct stated for the layering
`LayerData.atomLayer` that Definition 12.4 reads, which is the layer equality
the rest of this module consumes.  The bridge between the two layer functions
of this development is the hypothesis `hcompat`; it is an input, recorded in
the module header. -/
theorem l126_goodThirtyThreeA_or_atomLayer_eq (M : RawIncidence)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S A : Finset M.Atom} {n n' : M.Atom} {d : ℕ} {data : LayerData M}
    (D : M.SplittingData d) (hcompat : data.SplittingLayerCompatible D)
    (h33A : M.PieceIsThirtyThreeA S A) (hne : n ≠ n') (hA : A = {n, n'})
    (hdeg : M.pieceDegree S A n = 3) (hdeg' : M.pieceDegree S A n' = 3) :
    M.GoodThirtyThreeA S A D ∨ data.atomLayer n = data.atomLayer n' := by
  by_cases hlayer : data.atomLayer n = data.atomLayer n'
  · exact Or.inr hlayer
  · exact Or.inl (M.goodThirtyThreeA_of_atomLayer_ne htop hbottom D hcompat
      h33A hne hA hdeg hdeg' hlayer)

/-- **Lemma 12.6**, printed page 135, the opening move complete.  For a pair
whose ov-parenthood direction is `n` over `n'` and which is not primitive,
either the `{33A}` molecule is already good by Definition 9.4(3b), or the
chain `q1, ..., qr` of Definition 12.4 exists and "the rest of the proof"
genuinely applies.  This is the form of the opening dichotomy that the later
branches of this module consume. -/
theorem l126_goodThirtyThreeA_or_hasCOvChain (M : RawIncidence)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S A : Finset M.Atom} {n n' : M.Atom} {d : ℕ} {data : LayerData M}
    (D : M.SplittingData d) (hcompat : data.SplittingLayerCompatible D)
    (h33A : M.PieceIsThirtyThreeA S A) (hne : n ≠ n') (hA : A = {n, n'})
    (hdeg : M.pieceDegree S A n = 3) (hdeg' : M.pieceDegree S A n' = 3)
    (hov : M.OvParent n n') (hprim : ¬ M.IsPrimitivePair data n n') :
    M.GoodThirtyThreeA S A D ∨ M.HasCOvChain n n' := by
  rcases M.l126_goodThirtyThreeA_or_atomLayer_eq htop hbottom D hcompat h33A
      hne hA hdeg hdeg' with hgood | hlayer
  · exact Or.inl hgood
  · exact Or.inr (M.l126_hasCOvChain_of_not_isPrimitivePair hlayer hov hprim)

/-! ## Proposition 10.4(3): the printed input that both atoms are C-atoms -/

/-- **Lemma 12.6**, printed page 135, verbatim:

> "Consider the cycle formed by the ov-segments from `qj` to `qj+1` (with
> `n = q0` and `n' = qr+1`) and from `n'` to `n`, which is contained in the
> single layer `M_l'`.  By Proposition 10.4 (3), we see that both `n` and `n'`
> must be C-atom."

This is a NAMED INPUT, not a theorem.  Proposition 10.4(3), printed page 96,
reads

> "Any cycle in a single layer `M_l'` must be formed by ov-segments connecting
> C-atoms in the same cluster",

and it is not formalized in this repository: it needs the cycles of a single
layer and the clusters of Definition 3.11, neither of which is available
here.  Every statement below that needs the two atoms to be C-atoms carries
this predicate as a hypothesis. -/
def l126BothCAtoms (M : RawIncidence) (n n' : M.Atom) : Prop :=
  M.atomKind n = .C ∧ M.atomKind n' = .C

/-- The first half of the Proposition 10.4(3) input. -/
theorem l126_cAtom_left (M : RawIncidence) {n n' : M.Atom}
    (h : M.l126BothCAtoms n n') : M.atomKind n = .C := h.1

/-- The second half of the Proposition 10.4(3) input. -/
theorem l126_cAtom_right (M : RawIncidence) {n n' : M.Atom}
    (h : M.l126BothCAtoms n n') : M.atomKind n' = .C := h.2

/-! ## The splitting into the two printed sub-cases -/

/-- **Lemma 12.6**, printed page 135: "by splitting into 2 sub-cases". -/
def l126SubCaseCount : ℕ := 2

/-- **Lemma 12.6**, printed page 135, verbatim:

> "then we can make the splitting depending on whether (i)
> `|t_n - t_n'| >= e^v` or (ii) `|t_n - t_n'| <= e^v`."

This is that splitting as an actual splitting in the sense of Definition 8.9:
a decomposition of the constant function `1` into two indicator functions.
The configuration type is `SplittingData`, which CARRIES the variables
`(x_e, v_e, t_n)` of the integral (7.6) that Definition 9.4 reads, but is not
that variable space: it also carries `eps`, the initial links, the cut order
`precedesCut`, the layer index `layer` and the free-end-or-bond data, none of
which are variables of (7.6).  The splitting classifies a `SplittingData` by
which of the two printed inequalities its time variables satisfy.

Coverage and disjointness are then theorems, `Splitting.exists_part` and
`Splitting.part_unique` of `Splitting.lean`.  Part `0` is identified with the
printed sub-case (i) by `l126_part_zero_iff`, an equivalence.  For part `1`
only one implication is available, `l126_caseTwo_of_part_one`, and no
equivalence can exist: the printed sub-cases (i) `|t_n - t_n'| >= e^v` and
(ii) `|t_n - t_n'| <= e^v` OVERLAP where `|t_n - t_n'| = e^v`, while the parts
of a splitting are disjoint, so the splitting has to assign that overlap to
one of them and assigns it to part `0`. -/
noncomputable def l126TimeSplitting (M : RawIncidence) {d : ℕ}
    (n n' : M.Atom) : Splitting (M.SplittingData d) where
  numCases := 2
  subCase D := if D.epsUpsilon ≤ |D.t n - D.t n'| then 0 else 1

/-- The splitting of Lemma 12.6 has exactly the two printed sub-cases. -/
theorem l126_timeSplitting_numCases (M : RawIncidence) {d : ℕ}
    (n n' : M.Atom) :
    (M.l126TimeSplitting (d := d) n n').numCases = l126SubCaseCount := rfl

/-- The sub-case a point of the variable space is assigned to, computed. -/
theorem l126_subCase_eq (M : RawIncidence) {d : ℕ} (n n' : M.Atom)
    (D : M.SplittingData d) :
    (M.l126TimeSplitting n n').subCase D =
      if D.epsUpsilon ≤ |D.t n - D.t n'| then (0 : Fin 2) else 1 := rfl

/-- The first part of the splitting is exactly the printed sub-case (i),
`|t_n - t_n'| >= e^v`. -/
theorem l126_part_zero_iff (M : RawIncidence) {d : ℕ} (n n' : M.Atom)
    (D : M.SplittingData d) :
    (M.l126TimeSplitting n n').Part (0 : Fin 2) D ↔
      M.lemma126CaseOne D n n' := by
  unfold Splitting.Part lemma126CaseOne
  rw [M.l126_subCase_eq n n']
  by_cases hc : D.epsUpsilon ≤ |D.t n - D.t n'|
  · rw [ite_eq_left hc]
    exact ⟨fun _ => hc, fun _ => rfl⟩
  · rw [ite_eq_right hc]
    refine ⟨fun h => ?_, fun h => absurd h hc⟩
    have h2 : (1 : Fin 2) = 0 := h
    exact absurd h2 (by decide)

/-- The second part of the splitting gives the printed sub-case (ii),
`|t_n - t_n'| <= e^v`.  Only this implication holds, because the two printed
sub-cases overlap where `|t_n - t_n'| = e^v` while the parts of a splitting
are disjoint; the splitting resolves the overlap in favour of sub-case (i). -/
theorem l126_caseTwo_of_part_one (M : RawIncidence) {d : ℕ} (n n' : M.Atom)
    (D : M.SplittingData d)
    (h : (M.l126TimeSplitting n n').Part (1 : Fin 2) D) :
    M.lemma126CaseTwo D n n' := by
  unfold Splitting.Part at h
  unfold lemma126CaseTwo
  rw [M.l126_subCase_eq n n'] at h
  by_cases hc : D.epsUpsilon ≤ |D.t n - D.t n'|
  · rw [ite_eq_left hc] at h
    have h2 : (0 : Fin 2) = 1 := h
    exact absurd h2 (by decide)
  · exact le_of_lt (not_le.mp hc)

/-- **Coverage of the splitting of Lemma 12.6.**  Every point of the variable
space lies in a part of the splitting, and the part it lies in decides which
printed sub-case it satisfies: part `0` is exactly sub-case (i), and part `1`
gives sub-case (ii).  Coverage is proved here, not assumed: it is
`Splitting.exists_part` of `Splitting.lean`, which holds because a splitting
is stored as the classifying map of the decomposition `1 = sum_j 1_{S_j}`, and
the index is pinned down by `Splitting.part_unique`. -/
theorem l126_timeSplitting_covers (M : RawIncidence) {d : ℕ} (n n' : M.Atom)
    (D : M.SplittingData d) :
    ∃ j : Fin 2, (M.l126TimeSplitting n n').Part j D ∧
        ((j = 0 ∧ M.lemma126CaseOne D n n') ∨
          (j = 1 ∧ M.lemma126CaseTwo D n n')) := by
  obtain ⟨j, hj⟩ := (M.l126TimeSplitting (d := d) n n').exists_part D
  by_cases hc : D.epsUpsilon ≤ |D.t n - D.t n'|
  · have hzero : (M.l126TimeSplitting n n').Part (0 : Fin 2) D :=
      (M.l126_part_zero_iff n n' D).mpr hc
    exact ⟨j, hj, Or.inl
      ⟨(M.l126TimeSplitting (d := d) n n').part_unique D hj hzero, hc⟩⟩
  · have hone : (M.l126TimeSplitting n n').Part (1 : Fin 2) D := by
      unfold Splitting.Part
      rw [M.l126_subCase_eq n n', ite_eq_right hc]
    exact ⟨j, hj, Or.inr
      ⟨(M.l126TimeSplitting (d := d) n n').part_unique D hj hone,
        M.l126_caseTwo_of_part_one n n' D hone⟩⟩

/-- **Disjointness for the splitting of Lemma 12.6.**  A point of the variable
space lies in only one part, so the two sub-cases really are a decomposition
of `1` into two indicator functions. -/
theorem l126_timeSplitting_unique (M : RawIncidence) {d : ℕ} (n n' : M.Atom)
    (D : M.SplittingData d)
    {j k : Fin 2} (hj : (M.l126TimeSplitting n n').Part j D)
    (hk : (M.l126TimeSplitting n n').Part k D) : j = k :=
  (M.l126TimeSplitting (d := d) n n').part_unique D hj hk

/-! ## Sub-case (i): the `{33A}` molecule is already good -/

/-- **Lemma 12.6, sub-case (i)**, printed page 135, verbatim:

> "In case (i) the `{n, n'}` is already good by Definition 9.4".

The alternative used is the third one of (9.47), `|t_n1 - t_n2| >= e^v`, so
the conclusion is Definition 9.4(3b). -/
theorem l126_goodThirtyThreeA_of_part_zero (M : RawIncidence)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S A : Finset M.Atom} {n n' : M.Atom} {d : ℕ} {D : M.SplittingData d}
    (h33A : M.PieceIsThirtyThreeA S A) (hne : n ≠ n') (hA : A = {n, n'})
    (hdeg : M.pieceDegree S A n = 3) (hdeg' : M.pieceDegree S A n' = 3)
    (hpart : (M.l126TimeSplitting n n').Part (0 : Fin 2) D) :
    M.GoodThirtyThreeA S A D :=
  M.goodThirtyThreeA_of_time_gap htop hbottom D h33A hne hA hdeg hdeg'
    ((M.l126_part_zero_iff n n' D).mp hpart)

/-! ## Sub-case (ii): the chain of times along the ov-child relations -/

/-- **Lemma 12.6, sub-case (ii)**, printed page 135, verbatim:

> "due to the ov-child relations we have
>   `t_n >= t_r >= t_q1 >= ... >= t_qr+1 = t_n'`".

This is a NAMED INPUT, not a theorem: the time variable `t_n` of Definition
7.3(1) is an abstract field of `SplittingData`, so the statement that it
decreases from an atom to each of its ov-children has to be supplied.  It is
the only content the printed phrase "due to the ov-child relations" carries. -/
def l126TimeMonotoneAlongOvChild (M : RawIncidence) {d : ℕ}
    (D : M.SplittingData d) : Prop :=
  ∀ a b : M.Atom, M.OvParent a b → D.t b ≤ D.t a

/-- One step of the printed chain `t_qj >= t_qj+1`: an ov-child of an atom
carries a smaller time. -/
theorem l126_t_le_of_ovCStep (M : RawIncidence) {d : ℕ}
    {D : M.SplittingData d} (hmono : M.l126TimeMonotoneAlongOvChild D)
    {a b : M.Atom} (h : M.OvCStep a b) : D.t b ≤ D.t a :=
  hmono a b h.1

/-- The printed chain `t_q1 >= t_q2 >= ... >= t_qr` along the C-atoms of
Definition 12.4. -/
theorem l126_t_le_of_transGen_ovCStep (M : RawIncidence) {d : ℕ}
    {D : M.SplittingData d} (hmono : M.l126TimeMonotoneAlongOvChild D)
    {a b : M.Atom} (h : Relation.TransGen M.OvCStep a b) : D.t b ≤ D.t a := by
  induction h with
  | single hstep => exact M.l126_t_le_of_ovCStep hmono hstep
  | tail _ hstep ih =>
      exact le_trans (M.l126_t_le_of_ovCStep hmono hstep) ih

/-- The whole printed chain `t_q1 >= ... >= t_qr+1 = t_n'` of Definition
12.4, read from the chain condition that fails for a non-primitive pair. -/
theorem l126_t_le_of_hasCOvChain (M : RawIncidence) {d : ℕ}
    {D : M.SplittingData d} (hmono : M.l126TimeMonotoneAlongOvChild D)
    {a b : M.Atom} (h : M.HasCOvChain a b) : D.t b ≤ D.t a := by
  obtain ⟨q, hchain, hlast⟩ := h
  exact le_trans (hmono q b hlast)
    (M.l126_t_le_of_transGen_ovCStep hmono hchain)

/-- **Lemma 12.6, sub-case (ii)**, printed page 135, verbatim:

> "in particular `|t_n - t_n'| <= e^v` implies that
>   `|t_n - t_r| <= e^v`,   `|t_n' - t_r| <= e^v`."

The only inputs are the two halves of the printed chain that surround `r`,
namely `t_n >= t_r` and `t_r >= t_n'`, together with sub-case (ii). -/
theorem l126_time_gaps (M : RawIncidence) {d : ℕ} {D : M.SplittingData d}
    {n n' r : M.Atom} (hhigh : D.t r ≤ D.t n) (hlow : D.t n' ≤ D.t r)
    (hcase : M.lemma126CaseTwo D n n') :
    |D.t n - D.t r| ≤ D.epsUpsilon ∧ |D.t n' - D.t r| ≤ D.epsUpsilon := by
  have hgap : |D.t n - D.t n'| ≤ D.epsUpsilon := hcase
  have hkey : D.t n - D.t n' ≤ D.epsUpsilon :=
    le_trans (le_abs_self _) hgap
  constructor
  · rw [abs_of_nonneg (sub_nonneg.mpr hhigh)]
    exact le_trans (sub_le_sub_left hlow (D.t n)) hkey
  · rw [abs_of_nonpos (sub_nonpos.mpr hlow), neg_sub]
    exact le_trans (sub_le_sub_right hhigh (D.t n')) hkey

/-- **Lemma 12.6, sub-case (ii)**, the printed chain assembled in the special
case where the atom `r` is an ov-child of `n` and still carries a whole chain
of Definition 12.4 below it.  This is NOT the general printed configuration:
in the printed case `r = 1` the atom `q1 = qr` has only the single step
`M.OvParent q1 n'` below it, so the general form is
`l126_time_gaps_of_ovChain` below. -/
theorem l126_time_gaps_of_chain (M : RawIncidence) {d : ℕ}
    {D : M.SplittingData d} (hmono : M.l126TimeMonotoneAlongOvChild D)
    {n n' r : M.Atom} (hnr : M.OvParent n r) (hchain : M.HasCOvChain r n')
    (hcase : M.lemma126CaseTwo D n n') :
    |D.t n - D.t r| ≤ D.epsUpsilon ∧ |D.t n' - D.t r| ≤ D.epsUpsilon :=
  M.l126_time_gaps (hmono n r hnr) (M.l126_t_le_of_hasCOvChain hmono hchain)
    hcase

/-- The printed chain `t_n >= t_r >= ... >= t_n'` read along ov-parenthood
itself, which is the only relation the printed intermediate atom `r` is known
to enjoy: `r` may be the C-atom `q1`, or an O-atom of the ov-segment between
`n` and `q1`, and in either case each printed step is one ov-parenthood. -/
theorem l126_t_le_of_transGen_ovParent (M : RawIncidence) {d : ℕ}
    {D : M.SplittingData d} (hmono : M.l126TimeMonotoneAlongOvChild D)
    {a b : M.Atom} (h : Relation.TransGen M.OvParent a b) :
    D.t b ≤ D.t a := by
  induction h with
  | single hstep => exact hmono _ _ hstep
  | tail _ hstep ih => exact le_trans (hmono _ _ hstep) ih

/-- **Lemma 12.6, sub-case (ii)**, the printed chain assembled in the
generality in which the printed proof uses it: the atom `r` lies between `n`
and `n'` along ov-parenthood.  Both printed paragraphs are instances -- `r`
between `n` and `q1` in the first, `r` between `qr` and `n'` in the second --
and so is the printed case `r = 1`, where `q1 = qr` is one C-atom. -/
theorem l126_time_gaps_of_ovChain (M : RawIncidence) {d : ℕ}
    {D : M.SplittingData d} (hmono : M.l126TimeMonotoneAlongOvChild D)
    {n n' r : M.Atom} (hnr : Relation.TransGen M.OvParent n r)
    (hrn' : Relation.TransGen M.OvParent r n')
    (hcase : M.lemma126CaseTwo D n n') :
    |D.t n - D.t r| ≤ D.epsUpsilon ∧ |D.t n' - D.t r| ≤ D.epsUpsilon :=
  M.l126_time_gaps (M.l126_t_le_of_transGen_ovParent hmono hnr)
    (M.l126_t_le_of_transGen_ovParent hmono hrn') hcase

/-! ## Sub-case (ii): cutting one atom out as a `{3}` molecule -/

/-- **Lemma 12.6, sub-case (ii)**, printed page 135, verbatim:

> "If `q1`, or any (O-) atom `r` in the ov-segment between `q1` and `n` is cut
> before `{n, n'}` (i.e. belongs to a molecule after cutting that is `<cut`
> `{n, n'}`)".

This is a NAMED INPUT.  The relation `<cut` is Definition 8.16, carried by
`SplittingData.precedesCut`, and `RawIncidence.PriorAtom` of `Good.lean` is
what Definition 9.4(3a) reads.  The predicate below is NOT literally the
printed parenthesis, and the difference is recorded rather than hidden: the
printed text orders the molecule of `r` before the PAIR `{n, n'}`, while this
predicate orders it before each of the SINGLETON pieces `{n}` and `{n'}`,
which are the pieces Definition 9.4(3a) is applied to once the `{33A}`
molecule has been cut.  Since `precedesCut` is an unconstrained field, neither
condition implies the other.  For the same reason the predicate does not
exclude `r` from `A`: nothing in `precedesCut` is irreflexive, so the
degenerate instance `r = n` is not ruled out by the statement.  Which atoms a
given cutting sequence cuts first is not something this development
computes. -/
def l126CutBefore (M : RawIncidence) {d : ℕ} (D : M.SplittingData d)
    (A : Finset M.Atom) (r : M.Atom) : Prop :=
  ∀ a ∈ A, M.PriorAtom D {a} r

/-- Cutting one more atom away from a piece does not change the non-fixed
ports that a surviving atom of the piece has: both the piece `A` and the
one-atom piece `{n}` show the non-fixed ports of `n` in the state `S`.

This is a corollary of `nonFixedPiecePortsIn_eq` of `PieceShape.lean`, applied
twice; it is stated here because it is the form the printed step "cut either
`n` or `n'` from `{n, n'}` as a `{3}` molecule" uses. -/
theorem l126_nonFixedPiecePortsIn_eq_singleton (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    {S A : Finset M.Atom} {n : M.Atom} (hn : n ∈ A) :
    M.nonFixedPiecePortsIn S A n = M.nonFixedPiecePortsIn S {n} n :=
  (M.nonFixedPiecePortsIn_eq hpath hreg hn).trans
    (M.nonFixedPiecePortsIn_eq hpath hreg (Finset.mem_singleton_self n)).symm

/-- An atom of a cut piece has the same degree in that piece and in the
one-atom piece that cutting it alone produces.

This is the fact that makes the printed "cut either `n` or `n'` from
`{n, n'}` as a `{3}` molecule" produce a `{3}` molecule: the atom had degree 3
inside the `{33A}` molecule, and it still has degree 3 as a one-atom piece.
Both sides equal the degree of `n` in the state `S`: the left by
`pieceDegree_eq_degreeIn` of `PieceShape.lean`, the right by
`pieceDegree_singleton` of `CutSingle.lean`. -/
theorem l126_pieceDegree_eq_singleton (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    {S A : Finset M.Atom} {n : M.Atom} (hn : n ∈ A) :
    M.pieceDegree S A n = M.pieceDegree S {n} n :=
  (M.pieceDegree_eq_degreeIn hpath hreg hn).trans
    (M.pieceDegree_singleton hpath hreg S n).symm

/-- Both atoms of a `{33}` molecule have degree 3 in it, whichever of the two
names is used. -/
theorem l126_pieceDegree_eq_three_of_mem (M : RawIncidence)
    {S A : Finset M.Atom} (h : M.PieceIsThirtyThree S A) {a : M.Atom}
    (ha : a ∈ A) : M.pieceDegree S A a = 3 := by
  obtain ⟨m, k, -, hA, -, hm, hk⟩ := h
  rw [hA, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact hm
  · exact hk

/-- **Lemma 12.6, sub-case (ii)**, printed page 135, verbatim:

> "then this `{3}` molecule will be good by Definition 9.4".

The clause used is Definition 9.4(3a) with its first alternative
`|t_n - t_n'| <= e^v`, the prior atom being the atom `r` that was cut before
`{n, n'}`. -/
theorem l126_goodThree_of_time_gap (M : RawIncidence)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S : Finset M.Atom} {m r : M.Atom} {d : ℕ} {D : M.SplittingData d}
    (hdeg : M.pieceDegree S {m} m = 3) (hprior : M.PriorAtom D {m} r)
    (htime : |D.t m - D.t r| ≤ D.epsUpsilon) : M.GoodThree S {m} D := by
  obtain ⟨p₁, hp₁⟩ :=
    M.exists_pieceFixedEndAt_of_degree_three_refined htop hbottom S {m} m hdeg
  exact ⟨m, rfl, hdeg, p₁, hp₁, Or.inl ⟨r, hprior, htime⟩⟩

/-- **Definition 9.4(1a)**, printed page 83: "Any `{2}` molecule" is normal.
This is the second half of the printed conclusion "cut it into a good `{3}`
and a normal `{2}` molecule". -/
theorem l126_isNormalPiece_of_pieceIsTwoAt (M : RawIncidence)
    {S : Finset M.Atom} {k : M.Atom} {d : ℕ} {D : M.SplittingData d}
    (h : M.PieceIsTwoAt S {k} k) : M.IsNormalPiece S {k} D :=
  Or.inl ⟨k, rfl, h⟩

/-- **Lemma 12.6, sub-case (ii)**, printed page 135, verbatim:

> "Now we may cut either `n` or `n'` from `{n, n'}` as a `{3}` molecule such
> that the remaining atom becomes a `{2}` molecule (one of the two choices
> must be possible due to the definition of `{33A}` molecules), then this
> `{3}` molecule will be good by Definition 9.4, so the lemma is proved."

The choice of which atom to cut is the existential of Definition 8.11(4), the
degree of the cut atom is `l126_pieceDegree_eq_singleton`, its goodness is
Definition 9.4(3a), and the remaining `{2}` molecule is normal by Definition
9.4(1a). -/
theorem l126_outcome_of_part_one (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S A : Finset M.Atom} {r : M.Atom} {d : ℕ} {D : M.SplittingData d}
    (h33A : M.PieceIsThirtyThreeA S A) (hcut : M.l126CutBefore D A r)
    (htime : ∀ a ∈ A, |D.t a - D.t r| ≤ D.epsUpsilon) :
    M.lemma126Outcome S A D := by
  obtain ⟨h33, m, k, hmk, hA, htwo⟩ := h33A
  have hmA : m ∈ A := by
    rw [hA]; exact Finset.mem_insert_self m {k}
  have hdegm : M.pieceDegree S {m} m = 3 := by
    rw [← M.l126_pieceDegree_eq_singleton hpath hreg hmA]
    exact M.l126_pieceDegree_eq_three_of_mem h33 hmA
  exact Or.inr ⟨m, k, hmk, hA,
    M.l126_goodThree_of_time_gap htop hbottom hdegm (hcut m hmA)
      (htime m hmA), htwo⟩

/-- **Lemma 12.6, sub-case (ii)**, the `{2}` molecule of the conclusion
named separately, so that "a normal `{2}` molecule" is visible as Definition
9.4(1a) and not only as the `{33A}` clause of Definition 8.11(4). -/
theorem l126_exists_normal_two (M : RawIncidence) {S A : Finset M.Atom}
    {d : ℕ} {D : M.SplittingData d} (h : M.PieceIsThirtyThreeA S A) :
    ∃ m k : M.Atom, m ≠ k ∧ A = {m, k} ∧
      M.IsNormalPiece (S.erase m) {k} D := by
  obtain ⟨-, m, k, hmk, hA, htwo⟩ := h
  exact ⟨m, k, hmk, hA, M.l126_isNormalPiece_of_pieceIsTwoAt htwo⟩

/-! ## The final paragraph: the `{33B}` contradiction -/

/-- **Lemma 12.6**, printed page 135, verbatim:

> "the ov-segment between `n` and `q1` does not lead to any fixed end at `n`
> as the other atoms on this ov-segment are all cut after `n`".

This is a NAMED INPUT.  It says of every port of `n` on the given side that
its maximal ov-segment is still intact in the state `S`, that is, all of its
atoms are still to be cut, and that the segment really leads to another atom,
as the segment from `n` to `q1` does and as the segment from `n` to `n'`
does.  Which segments a given cutting sequence has left intact when it reaches
`{n, n'}` is a fact about that sequence, which this development does not run;
`l126_no_fixedEnd_of_uncut` shows that this is all the printed step needs. -/
def l126NoFixedEndFromUncutSegment (M : RawIncidence) (S : Finset M.Atom)
    (n : M.Atom) (side : Side) : Prop :=
  ∀ p : M.Port, M.portAtom p = n → M.portSide p = side →
    M.SegmentIntact S (M.portEdge p) ∧
      ∃ c : M.Atom, c ∈ M.segmentAtoms (M.portEdge p) ∧ c ≠ n

/-- An intact maximal ov-segment carrying a second atom carries no fixed end
of a cut piece, whatever the piece is.

Either the segment leaves the piece, and then Definition 8.3 puts the new
fixed end on the other side of the cut, so the piece sees a bond or a free
end; or the segment stays inside the piece, and then the piece sees the edge
form of the molecule itself, which is not a fixed end because a fixed end is a
single edge at a single atom while this segment carries two. -/
theorem l126_piecePortForm_ne_fixed_of_two_atoms (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    {S A : Finset M.Atom} {p : M.Port} {c : M.Atom}
    (hintact : M.SegmentIntact S (M.portEdge p))
    (hc : c ∈ M.segmentAtoms (M.portEdge p)) (hcne : c ≠ M.portAtom p) :
    M.piecePortForm S A p ≠ .nonemptyEnd .fixed := by
  by_cases hA : M.SegmentIntact A (M.portEdge p)
  · rw [M.piecePortForm_of_inside hintact hA]
    exact M.edgeForm_ne_fixed_of_two_atoms hpath hreg
      (M.portAtom_mem_segmentAtoms p) hc (Ne.symm hcne)
      (M.sameMaximalOvSegment_refl _)
  · exact M.piecePortForm_ne_fixed_of_affected hintact hA

/-- The printed input `l126NoFixedEndFromUncutSegment` gives exactly what the
printed proof claims: no fixed end of the piece on that side of that atom. -/
theorem l126_no_fixedEnd_of_uncut (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    {S A : Finset M.Atom} {n : M.Atom} {side : Side}
    (h : M.l126NoFixedEndFromUncutSegment S n side) :
    ∀ p : M.Port, M.PieceFixedEndAt S A n p → M.portSide p ≠ side := by
  intro p hp hside
  obtain ⟨hintact, c, hc, hcn⟩ := h p hp.1 hside
  exact M.l126_piecePortForm_ne_fixed_of_two_atoms hpath hreg hintact hc
    (by rw [hp.1]; exact hcn) hp.2

/-- The ov-segment from an atom to an ov-neighbour always carries that
neighbour, so the second half of `l126NoFixedEndFromUncutSegment` is automatic
at the port that faces the partner atom of the `{33}` molecule. -/
theorem l126_exists_other_atom_of_seesAtom (M : RawIncidence)
    {p : M.Port} {n b : M.Atom} (hsees : M.SeesAtom p b) (hne : b ≠ n) :
    ∃ c : M.Atom, c ∈ M.segmentAtoms (M.portEdge p) ∧ c ≠ n :=
  ⟨b, M.mem_segmentAtoms_of_seesAtom hsees, hne⟩

/-- **Lemma 12.6**, printed page 135, verbatim:

> "However `{n, n'}` is a `{33}` molecule, which means that `n` must have a
> top fixed end".

An atom of degree 3 in a piece carries exactly one fixed end, so if none of
its fixed ends is a bottom end then it has a top fixed end. -/
theorem l126_exists_top_fixedEnd_of_no_bottom (M : RawIncidence)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S A : Finset M.Atom} {n : M.Atom} (hdeg : M.pieceDegree S A n = 3)
    (hno : ∀ p : M.Port, M.PieceFixedEndAt S A n p →
      M.portSide p ≠ Side.bottom) :
    ∃ p : M.Port, M.PieceFixedEndAt S A n p ∧ M.portSide p = Side.top := by
  obtain ⟨p, hp⟩ :=
    M.exists_pieceFixedEndAt_of_degree_three_refined htop hbottom S A n hdeg
  refine ⟨p, hp, ?_⟩
  cases hs : M.portSide p with
  | bottom => exact absurd hs (hno p hp)
  | top => rfl

/-- **Lemma 12.6**, printed page 135, verbatim:

> "and `n'` has a bottom fixed end". -/
theorem l126_exists_bottom_fixedEnd_of_no_top (M : RawIncidence)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S A : Finset M.Atom} {n : M.Atom} (hdeg : M.pieceDegree S A n = 3)
    (hno : ∀ p : M.Port, M.PieceFixedEndAt S A n p →
      M.portSide p ≠ Side.top) :
    ∃ p : M.Port, M.PieceFixedEndAt S A n p ∧ M.portSide p = Side.bottom := by
  obtain ⟨p, hp⟩ :=
    M.exists_pieceFixedEndAt_of_degree_three_refined htop hbottom S A n hdeg
  refine ⟨p, hp, ?_⟩
  cases hs : M.portSide p with
  | bottom => rfl
  | top => exact absurd hs (hno p hp)

/-- **Definition 8.4(1)**, printed page 69: an ov-parent reaches its ov-child
from a bottom port, and that port sees the child along its own maximal
ov-segment. -/
theorem l126_exists_bottom_port_seeing_child (M : RawIncidence)
    {n n' : M.Atom} (h : M.OvParent n n') :
    ∃ q : M.Port, M.portAtom q = n ∧ M.portSide q = Side.bottom ∧
      M.SeesAtom q n' := by
  obtain ⟨upper, lower, hupper, hlower, hchain⟩ := h
  obtain ⟨q, hqatom, hqside, hqedge⟩ := M.exists_port_of_edgeAtAtomOnSide hupper
  refine ⟨q, hqatom, hqside, Or.inl ⟨hqside, lower, hlower, ?_⟩⟩
  rw [hqedge]
  exact hchain

/-- **Definition 8.4(1)**, printed page 69: an ov-child reaches its ov-parent
from a top port, and that port sees the parent along its own maximal
ov-segment. -/
theorem l126_exists_top_port_seeing_parent (M : RawIncidence)
    {n n' : M.Atom} (h : M.OvParent n n') :
    ∃ q : M.Port, M.portAtom q = n' ∧ M.portSide q = Side.top ∧
      M.SeesAtom q n := by
  obtain ⟨upper, lower, hupper, hlower, hchain⟩ := h
  obtain ⟨q, hqatom, hqside, hqedge⟩ := M.exists_port_of_edgeAtAtomOnSide hlower
  refine ⟨q, hqatom, hqside, Or.inr ⟨hqside, upper, hupper, ?_⟩⟩
  rw [hqedge]
  exact hchain

/-- A fixed end of a C-atom of a cut piece is still a fixed end after the
partner atom has also been cut away.

Either the maximal ov-segment was already broken in the state, and then it is
broken after the further cut as well; or it was intact and stayed inside the
piece, and then it either meets the partner atom, and is broken by the further
cut, or it lies inside the atom alone and keeps the fixed end it already
carried. -/
theorem l126_piecePortForm_fixed_erase (M : RawIncidence)
    {S A : Finset M.Atom} {a b : M.Atom} (hab : a ≠ b) (haS : a ∈ S)
    (hC : M.atomKind a = .C) (hAsub : A ⊆ {a, b}) {p : M.Port}
    (hp : M.PieceFixedEndAt S A a p) :
    M.piecePortForm (S.erase b) {a} p = .nonemptyEnd .fixed := by
  classical
  obtain ⟨hatom, hfix⟩ := hp
  have hCp : M.atomKind (M.portAtom p) = .C := by rw [hatom]; exact hC
  by_cases hS : M.SegmentIntact S (M.portEdge p)
  · have hA : M.SegmentIntact A (M.portEdge p) := by
      by_contra hA
      exact M.piecePortForm_ne_fixed_of_affected hS hA hfix
    by_cases hb : b ∈ M.segmentAtoms (M.portEdge p)
    · have hbroken : ¬ M.SegmentIntact (S.erase b) (M.portEdge p) := by
        intro hI
        exact (Finset.notMem_erase b S) (hI hb)
      rw [M.piecePortForm_of_broken hbroken,
        M.portForm_of_broken_cAtom hbroken hCp]
    · have hsub : M.segmentAtoms (M.portEdge p) ⊆ {a} := by
        intro c hc
        have hmem := hAsub (hA hc)
        rw [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with hca | hcb
        · exact Finset.mem_singleton.mpr hca
        · exact absurd (hcb ▸ hc) hb
      have hsingle : M.SegmentIntact {a} (M.portEdge p) := hsub
      have hSe : M.SegmentIntact (S.erase b) (M.portEdge p) := by
        intro c hc
        have hmem := hsub hc
        rw [Finset.mem_singleton] at hmem
        exact hmem ▸ Finset.mem_erase.mpr ⟨hab, haS⟩
      rw [M.piecePortForm_of_inside hSe hsingle]
      rw [M.piecePortForm_of_inside hS hA] at hfix
      exact hfix
  · have hbroken : ¬ M.SegmentIntact (S.erase b) (M.portEdge p) := by
      intro hI
      exact hS (hI.mono (Finset.erase_subset b S))
    rw [M.piecePortForm_of_broken hbroken,
      M.portForm_of_broken_cAtom hbroken hCp]

/-- Cutting the partner atom away turns the port that faced it into a fixed
end at a C-atom: the maximal ov-segment through that port contains the partner
and is therefore broken. -/
theorem l126_piecePortForm_facing_fixed (M : RawIncidence)
    {S : Finset M.Atom} {a b : M.Atom} (hC : M.atomKind a = .C) {q : M.Port}
    (hqatom : M.portAtom q = a) (hsees : M.SeesAtom q b) :
    M.piecePortForm (S.erase b) {a} q = .nonemptyEnd .fixed := by
  classical
  have hb : b ∈ M.segmentAtoms (M.portEdge q) :=
    M.mem_segmentAtoms_of_seesAtom hsees
  have hbroken : ¬ M.SegmentIntact (S.erase b) (M.portEdge q) := by
    intro hI
    exact (Finset.notMem_erase b S) (hI hb)
  have hCq : M.atomKind (M.portAtom q) = .C := by rw [hqatom]; exact hC
  rw [M.piecePortForm_of_broken hbroken,
    M.portForm_of_broken_cAtom hbroken hCq]

/-- **Definition 8.11(1)**, printed page 71: a `{2}` molecule at a C-atom has
"both fixed ends being top (or both being bottom)".

So a C-atom that keeps a fixed end on one side and gains a fixed end on the
other side when its partner is cut away does not become a `{2}` molecule. -/
theorem l126_not_pieceIsTwoAt_erase (M : RawIncidence)
    {S A : Finset M.Atom} {a b : M.Atom} (hab : a ≠ b) (haS : a ∈ S)
    (hC : M.atomKind a = .C) (hAsub : A ⊆ {a, b}) {p q : M.Port}
    (hp : M.PieceFixedEndAt S A a p) (hqatom : M.portAtom q = a)
    (hsees : M.SeesAtom q b) (hside : M.portSide p ≠ M.portSide q) :
    ¬ M.PieceIsTwoAt (S.erase b) {a} a := by
  classical
  intro htwo
  have hpmem : p ∈ M.fixedPiecePortsAt (S.erase b) {a} a :=
    (M.mem_fixedPiecePortsAt _ _ _ _).mpr
      ⟨hp.1, M.l126_piecePortForm_fixed_erase hab haS hC hAsub hp⟩
  have hqmem : q ∈ M.fixedPiecePortsAt (S.erase b) {a} a :=
    (M.mem_fixedPiecePortsAt _ _ _ _).mpr
      ⟨hqatom, M.l126_piecePortForm_facing_fixed hC hqatom hsees⟩
  rcases htwo.2.1 hC with hall | hall
  · exact hside ((hall p hpmem).trans (hall q hqmem).symm)
  · exact hside ((hall p hpmem).trans (hall q hqmem).symm)

/-- Two unordered pairs of distinct atoms that name the same piece name it in
one of the two possible orders. -/
theorem l126_pair_cases (M : RawIncidence) {A : Finset M.Atom}
    {m k n n' : M.Atom} (hmk : m ≠ k) (h₁ : A = {m, k}) (h₂ : A = {n, n'}) :
    (m = n ∧ k = n') ∨ (m = n' ∧ k = n) := by
  classical
  have h : ({m, k} : Finset M.Atom) = {n, n'} := h₁ ▸ h₂
  have hm : m ∈ ({n, n'} : Finset M.Atom) := by
    rw [← h]; exact Finset.mem_insert_self m {k}
  have hk : k ∈ ({n, n'} : Finset M.Atom) := by
    rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self k)
  rw [Finset.mem_insert, Finset.mem_singleton] at hm hk
  rcases hm with hm | hm
  · rcases hk with hk | hk
    · exact absurd (hm.trans hk.symm) hmk
    · exact Or.inl ⟨hm, hk⟩
  · rcases hk with hk | hk
    · exact Or.inr ⟨hm, hk⟩
    · exact absurd (hm.trans hk.symm) hmk

/-- **Lemma 12.6**, printed page 135, verbatim:

> "However `{n, n'}` is a `{33}` molecule, which means that `n` must have a
> top fixed end and `n'` has a bottom fixed end, and thus `{n, n'}` will be a
> `{33B}` molecule instead of `{33A}`."

This is the whole structural step, proved in full.  Cutting `n'` away gives
`n` a bottom fixed end at the port that faced `n'`, since `n` is the ov-parent
and a C-atom, while `n` keeps its top fixed end; the two sides differ, so `n`
is not a `{2}` molecule.  Cutting `n` away gives `n'` a top fixed end at the
port that faced `n`, while `n'` keeps its bottom fixed end, so `n'` is not a
`{2}` molecule either.  Definition 8.11(4) has no other choice to offer. -/
theorem l126_not_pieceIsThirtyThreeA_of_sides (M : RawIncidence)
    {S A : Finset M.Atom} {n n' : M.Atom} (hne : n ≠ n') (hA : A = {n, n'})
    (hnS : n ∈ S) (hn'S : n' ∈ S) (hC : M.l126BothCAtoms n n')
    (hov : M.OvParent n n') {p₁ p₇ : M.Port}
    (hp₁ : M.PieceFixedEndAt S A n p₁) (hs₁ : M.portSide p₁ = Side.top)
    (hp₇ : M.PieceFixedEndAt S A n' p₇) (hs₇ : M.portSide p₇ = Side.bottom) :
    ¬ M.PieceIsThirtyThreeA S A := by
  classical
  obtain ⟨q, hqatom, hqside, hqsees⟩ :=
    M.l126_exists_bottom_port_seeing_child hov
  obtain ⟨q', hq'atom, hq'side, hq'sees⟩ :=
    M.l126_exists_top_port_seeing_parent hov
  have hsubL : A ⊆ ({n, n'} : Finset M.Atom) := by rw [hA]
  have hsubR : A ⊆ ({n', n} : Finset M.Atom) := by
    rw [hA, Finset.pair_comm]
  have hfirst : ¬ M.PieceIsTwoAt (S.erase n') {n} n :=
    M.l126_not_pieceIsTwoAt_erase hne hnS (M.l126_cAtom_left hC) hsubL hp₁
      hqatom hqsees (by rw [hs₁, hqside]; exact fun h => Side.noConfusion h)
  have hsecond : ¬ M.PieceIsTwoAt (S.erase n) {n'} n' :=
    M.l126_not_pieceIsTwoAt_erase (Ne.symm hne) hn'S (M.l126_cAtom_right hC)
      hsubR hp₇ hq'atom hq'sees
      (by rw [hs₇, hq'side]; exact fun h => Side.noConfusion h)
  rintro ⟨-, m, k, hmk, hA', htwo⟩
  rcases M.l126_pair_cases hmk hA' hA with ⟨hm, hk⟩ | ⟨hm, hk⟩
  · rw [hm, hk] at htwo
    exact hsecond htwo
  · rw [hm, hk] at htwo
    exact hfirst htwo

/-- **Lemma 12.6**, printed page 135: the same step read positively, "thus
`{n, n'}` will be a `{33B}` molecule instead of `{33A}`". -/
theorem l126_pieceIsThirtyThreeB_of_sides (M : RawIncidence)
    {S A : Finset M.Atom} {n n' : M.Atom} (h33 : M.PieceIsThirtyThree S A)
    (hne : n ≠ n') (hA : A = {n, n'}) (hnS : n ∈ S) (hn'S : n' ∈ S)
    (hC : M.l126BothCAtoms n n') (hov : M.OvParent n n') {p₁ p₇ : M.Port}
    (hp₁ : M.PieceFixedEndAt S A n p₁) (hs₁ : M.portSide p₁ = Side.top)
    (hp₇ : M.PieceFixedEndAt S A n' p₇) (hs₇ : M.portSide p₇ = Side.bottom) :
    M.PieceIsThirtyThreeB S A :=
  ⟨h33, M.l126_not_pieceIsThirtyThreeA_of_sides hne hA hnS hn'S hC hov hp₁ hs₁
    hp₇ hs₇⟩

/-- **Lemma 12.6**, printed page 135, verbatim:

> "Finally, if none of `q1`, `qr` and none of the above-mentioned O-atoms is
> cut before `{n, n'}`, then at the time `{n, n'}` is cut, the atom `n` cannot
> have any bottom fixed end (because it is ov-parent of `n'`, and the
> ov-segment between `n` and `q1` does not lead to any fixed end at `n` as the
> other atoms on this ov-segment are all cut after `n`); in the same way `n'`
> has no top fixed end at the time `{n, n'}` is cut.  However `{n, n'}` is a
> `{33}` molecule, which means that `n` must have a top fixed end and `n'` has
> a bottom fixed end, and thus `{n, n'}` will be a `{33B}` molecule instead of
> `{33A}`, contradiction."

The branch in full: from no bottom fixed end at `n` and no top fixed end at
`n'`, the unique fixed end of each atom of the `{33}` molecule is forced, and
then the piece cannot be a `{33A}` molecule, contradicting the hypothesis of
the lemma. -/
theorem l126_false_of_uncut_ovSegments (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S A : Finset M.Atom} {n n' : M.Atom}
    (h33A : M.PieceIsThirtyThreeA S A) (hne : n ≠ n') (hA : A = {n, n'})
    (hnS : n ∈ S) (hn'S : n' ∈ S) (hC : M.l126BothCAtoms n n')
    (hov : M.OvParent n n')
    (hnobot : M.l126NoFixedEndFromUncutSegment S n Side.bottom)
    (hnotop : M.l126NoFixedEndFromUncutSegment S n' Side.top) : False := by
  have hnA : n ∈ A := by
    rw [hA]; exact Finset.mem_insert_self n {n'}
  have hn'A : n' ∈ A := by
    rw [hA]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self n')
  have hdeg : M.pieceDegree S A n = 3 :=
    M.l126_pieceDegree_eq_three_of_mem h33A.1 hnA
  have hdeg' : M.pieceDegree S A n' = 3 :=
    M.l126_pieceDegree_eq_three_of_mem h33A.1 hn'A
  obtain ⟨p₁, hp₁, hs₁⟩ :=
    M.l126_exists_top_fixedEnd_of_no_bottom htop hbottom hdeg
      (M.l126_no_fixedEnd_of_uncut hpath hreg hnobot)
  obtain ⟨p₇, hp₇, hs₇⟩ :=
    M.l126_exists_bottom_fixedEnd_of_no_top htop hbottom hdeg'
      (M.l126_no_fixedEnd_of_uncut hpath hreg hnotop)
  exact M.l126_not_pieceIsThirtyThreeA_of_sides hne hA hnS hn'S hC hov hp₁ hs₁
    hp₇ hs₇ h33A

/-! ## Lemma 12.6 assembled over the splitting -/

/-- **Lemma 12.6**, printed page 135, the conclusion of the two sub-cases.

> "then by splitting into 2 sub-cases, we can either make this `{33A}`
> molecule good, or cut it into a good `{3}` and a normal `{2}` molecule."

The disjunction is `RawIncidence.lemma126Outcome`.  The hypotheses are: the
piece is a `{33A}` molecule named by two distinct atoms `n` and `n'`; the time
variable decreases along the ov-child relations, which is the named input
`l126TimeMonotoneAlongOvChild`; an atom `r` lies between `n` and `n'` along
ov-parenthood; and `r` was cut before the two singleton pieces in the sense of
`l126CutBefore`.

The betweenness hypothesis is deliberately weak, because the printed `r` is
weak.  It is "`q1`, or any (O-) atom `r` in the ov-segment between `q1` and
`n`" in the first paragraph and "`qr`, or any (O-) atom `r` in the ov-segment
between `qr` and `n'`" in the second, so `r` need be neither a C-atom nor an
atom of the chain of Definition 12.4, whose `qj` are C-atoms by construction.
In particular the printed case `r = 1`, where `q1 = qr` is a single C-atom
with `M.OvParent n q1` and `M.OvParent q1 n'`, is covered: nothing here
demands a further C-atom strictly below `r`.

The splitting is `l126TimeSplitting`, and the part it assigns is used: part
`0` through `l126_goodThirtyThreeA_of_part_zero`, part `1` through its
sub-case.

The remaining branch of the printed proof, where no such `r` exists, is the
contradiction `l126_false_of_uncut_ovSegments` above; the branches are
combined in `l126_outcome_of_trichotomy`. -/
theorem l126_outcome_of_cut_before (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S A : Finset M.Atom} {n n' r : M.Atom} {d : ℕ} {D : M.SplittingData d}
    (h33A : M.PieceIsThirtyThreeA S A) (hne : n ≠ n') (hA : A = {n, n'})
    (hmono : M.l126TimeMonotoneAlongOvChild D)
    (hnr : Relation.TransGen M.OvParent n r)
    (hrn' : Relation.TransGen M.OvParent r n')
    (hcut : M.l126CutBefore D A r) :
    M.lemma126Outcome S A D := by
  have hnA : n ∈ A := by
    rw [hA]; exact Finset.mem_insert_self n {n'}
  have hn'A : n' ∈ A := by
    rw [hA]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self n')
  obtain ⟨j, hpart, hsplit⟩ := M.l126_timeSplitting_covers n n' D
  rcases hsplit with ⟨hj, -⟩ | ⟨-, hcase⟩
  · subst hj
    exact Or.inl (M.l126_goodThirtyThreeA_of_part_zero htop hbottom h33A hne hA
      (M.l126_pieceDegree_eq_three_of_mem h33A.1 hnA)
      (M.l126_pieceDegree_eq_three_of_mem h33A.1 hn'A) hpart)
  · obtain ⟨hgapn, hgapn'⟩ := M.l126_time_gaps_of_ovChain hmono hnr hrn' hcase
    refine M.l126_outcome_of_part_one hpath hreg htop hbottom h33A hcut ?_
    intro a ha
    rw [hA, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hgapn
    · exact hgapn'

/-- **Lemma 12.6**, printed page 135, the first "cut before" paragraph,
verbatim:

> "If `q1`, or any (O-) atom `r` in the ov-segment between `q1` and `n` is cut
> before `{n, n'}` (i.e. belongs to a molecule after cutting that is `<cut`
> `{n, n'}`), then ... so the lemma is proved."

Every atom named there -- the C-atom `q1` and every O-atom of the ov-segment
between `n` and `q1` -- is an ov-child of `n` in the sense of
`RawIncidence.OvParent`, so on that side the hypothesis is a single
ov-parenthood step.

That step is an INHERITED READING, not a direct reading of the printed clause,
and it is recorded here rather than hidden.  Definition 8.4(1), printed page
69, says two atoms are ov-adjacent "if they are connected by an ov-segment",
and an O-atom in the interior of the segment from `n` to `q1` is connected to
`n` by a PART of that ov-segment, not by a whole one; under a maximal-segment
reading of the printed clause it would be ov-adjacent to neither endpoint.
`OvNotions.lean` commits to the permissive reading in its header, where
ov-parenthood is "a descent from a bottom edge of the ancestor to a top edge
of the descendant through finitely many serial passages at O-atoms", and a
partial descent is again one.  That is the only reading under which the
printed chain `t_n >= t_r >= t_q1` is a statement about ov-child relations at
all, which is how the printed proof justifies it. -/
theorem l126_outcome_of_cut_ovChild (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S A : Finset M.Atom} {n n' r : M.Atom} {d : ℕ} {D : M.SplittingData d}
    (h33A : M.PieceIsThirtyThreeA S A) (hne : n ≠ n') (hA : A = {n, n'})
    (hmono : M.l126TimeMonotoneAlongOvChild D) (hnr : M.OvParent n r)
    (hrn' : Relation.TransGen M.OvParent r n')
    (hcut : M.l126CutBefore D A r) :
    M.lemma126Outcome S A D :=
  M.l126_outcome_of_cut_before hpath hreg htop hbottom h33A hne hA hmono
    (Relation.TransGen.single hnr) hrn' hcut

/-- **Lemma 12.6**, printed page 135, the second "cut before" paragraph,
verbatim:

> "In the same way, if `qr`, or any (O-) atom `r` in the ov-segment between
> `qr` and `n'` is cut before `{n, n'}`, then the lemma is also proved by the
> same arguments as above."

Every atom named there is an ov-parent of `n'` in the sense of
`RawIncidence.OvParent`, so on that side the hypothesis is a single
ov-parenthood step, and "the same arguments as above" is literally the same
theorem.  The reading of the printed Definition 8.4(1) used for the interior
O-atoms is the inherited permissive one, recorded in the docstring of
`l126_outcome_of_cut_ovChild` above. -/
theorem l126_outcome_of_cut_ovParent (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S A : Finset M.Atom} {n n' r : M.Atom} {d : ℕ} {D : M.SplittingData d}
    (h33A : M.PieceIsThirtyThreeA S A) (hne : n ≠ n') (hA : A = {n, n'})
    (hmono : M.l126TimeMonotoneAlongOvChild D)
    (hnr : Relation.TransGen M.OvParent n r) (hrn' : M.OvParent r n')
    (hcut : M.l126CutBefore D A r) :
    M.lemma126Outcome S A D :=
  M.l126_outcome_of_cut_before hpath hreg htop hbottom h33A hne hA hmono hnr
    (Relation.TransGen.single hrn') hcut

/-- **Lemma 12.6**, printed page 135, verbatim:

> "Now, consider the C-atom `q1` which is ov-child of `n`, and `qr` which is
> ov-parent of `n'` (they could be the same atom)."

The two atoms the printed case exhaustion is stated about, as properties of
the pair `(q, q')`: `q` is the C-atom `q1`, one ov-parenthood step below `n`
and still above `n'`, and `q'` is the C-atom `qr`, one ov-parenthood step
above `n'` and still below `n`.  The printed case `r = 1`, where "they could
be the same atom", is `q = q'`, and nothing here excludes it.

The only source of such a pair in this module is the chain of Definition 12.4,
through `l126_exists_chainEnds_of_hasCOvChain`.  The only atoms the other
hypotheses of Lemma 12.6 name are `n` and `n'`, and neither can fill either
role: `q = n` needs `M.OvParent n n`, `q = n'` needs
`Relation.TransGen M.OvParent n' n'`, `q' = n` needs
`Relation.TransGen M.OvParent n n`, `q' = n'` needs `M.OvParent n' n'`, and no
hypothesis there supplies a cycle of ov-parenthood. -/
def l126ChainEnds (M : RawIncidence) (n n' q q' : M.Atom) : Prop :=
  (M.atomKind q = .C ∧ M.OvParent n q ∧
      Relation.TransGen M.OvParent q n') ∧
    (M.atomKind q' = .C ∧ Relation.TransGen M.OvParent n q' ∧
      M.OvParent q' n')

/-- **Lemma 12.6**, printed page 135: "let `qj` be as in Definition 12.4 ...
Now, consider the C-atom `q1` which is ov-child of `n`, and `qr` which is
ov-parent of `n'`".

The chain of Definition 12.4, which exists exactly because the pair is not
primitive, names the two atoms the printed case exhaustion is about. -/
theorem l126_exists_chainEnds_of_hasCOvChain (M : RawIncidence)
    {n n' : M.Atom} (h : M.HasCOvChain n n') :
    ∃ q q' : M.Atom, M.l126ChainEnds n n' q q' := by
  obtain ⟨q, hqC, hnq, hqn'⟩ := M.l126_exists_qOne_between h
  obtain ⟨q', hq'C, hnq', hq'n'⟩ := M.l126_exists_qR_between h
  exact ⟨q, q', ⟨hqC, hnq, hqn'⟩, hq'C, hnq', hq'n'⟩

/-- **Lemma 12.6**, printed page 135, the case exhaustion of the proof:

> "If `q1`, or any (O-) atom `r` in the ov-segment between `q1` and `n` is cut
> before `{n, n'}` ...  In the same way, if `qr`, or any (O-) atom `r` in the
> ov-segment between `qr` and `n'` is cut before `{n, n'}` ...  Finally, if
> none of `q1`, `qr` and none of the above-mentioned O-atoms is cut before
> `{n, n'}` ..."

This is a NAMED INPUT.  Which atoms a cutting sequence cuts before `{n, n'}`
is not computed in this development, so the trichotomy itself is assumed; only
the passage from each branch to the conclusion of the lemma is proved.  The
three disjuncts are the three printed branches, in order, and each is stated
about the printed atoms `q1` and `qr`, which enter as the parameters `q` and
`q'`.

How faithful each disjunct is, stated exactly:

* first disjunct: every atom the printed first branch names satisfies it.
  For `r = q1` the two clauses are the printed "`q1` which is ov-child of `n`"
  and the reflexive chain; for an O-atom `r` of the ov-segment between `n` and
  `q1`, `M.OvParent n r` and `M.OvParent r q1` both hold,
  because `RawIncidence.OvParent` is the descent through serial passages of
  `OvNotions.lean` and a partial descent is again one.  The converse fails:
  `r` is only required to be an ov-child of `n` lying at or above `q1` along
  ov-parenthood, and such an `r` need not lie on the printed ov-segment.  So
  the disjunct is WIDER than the printed branch, the assumed disjunction is
  correspondingly WEAKER than the printed one, and the theorems proved from it
  are correspondingly stronger.
* second disjunct: the mirror statement about `qr` and `n'`, wider in the same
  way.
* third disjunct: the intactness input `l126NoFixedEndFromUncutSegment`, which
  replaces the printed "none ... is cut before `{n, n'}`"; the gap is recorded
  in the module header.

Under the other hypotheses of `l126_outcome_of_trichotomy` the third disjunct
is refutable by `l126_false_of_uncut_ovSegments`, so what the assumption really
supplies is one of the first two branches.  It is not the conclusion in
disguise: `lemma126Outcome` can also hold through `GoodThirtyThreeA` with no
cut atom `r` at all, which is exactly what the sub-case (i) branch of
`l126_outcome_of_cut_before` produces. -/
def l126CutTrichotomy (M : RawIncidence) {d : ℕ} (D : M.SplittingData d)
    (S A : Finset M.Atom) (n n' q q' : M.Atom) : Prop :=
  (∃ r : M.Atom, M.OvParent n r ∧ Relation.ReflTransGen M.OvParent r q ∧
      M.l126CutBefore D A r) ∨
    (∃ r : M.Atom, Relation.ReflTransGen M.OvParent q' r ∧
      M.OvParent r n' ∧ M.l126CutBefore D A r) ∨
    (M.l126NoFixedEndFromUncutSegment S n Side.bottom ∧
      M.l126NoFixedEndFromUncutSegment S n' Side.top)

/-- **Lemma 12.6**, printed page 135: the three printed branches combined.
The first two give the conclusion through `l126_outcome_of_cut_before`, the
betweenness of `r` being assembled from the branch and from the position of
`q1` and `qr` recorded in `l126ChainEnds`; the third is impossible by
`l126_false_of_uncut_ovSegments`.  So the conclusion holds in every branch of
the printed case exhaustion. -/
theorem l126_outcome_of_trichotomy (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S A : Finset M.Atom} {n n' q q' : M.Atom} {d : ℕ}
    {D : M.SplittingData d}
    (h33A : M.PieceIsThirtyThreeA S A) (hne : n ≠ n') (hA : A = {n, n'})
    (hnS : n ∈ S) (hn'S : n' ∈ S) (hC : M.l126BothCAtoms n n')
    (hov : M.OvParent n n') (hmono : M.l126TimeMonotoneAlongOvChild D)
    (hends : M.l126ChainEnds n n' q q')
    (htri : M.l126CutTrichotomy D S A n n' q q') :
    M.lemma126Outcome S A D := by
  rcases htri with ⟨r, hnr, hrq, hcut⟩ | ⟨r, hq'r, hrn', hcut⟩ |
    ⟨hnobot, hnotop⟩
  · exact M.l126_outcome_of_cut_before hpath hreg htop hbottom h33A hne hA
      hmono (Relation.TransGen.single hnr)
      (Relation.TransGen.trans_right hrq hends.1.2.2) hcut
  · exact M.l126_outcome_of_cut_before hpath hreg htop hbottom h33A hne hA
      hmono (Relation.TransGen.trans_left hends.2.2.1 hq'r)
      (Relation.TransGen.single hrn') hcut
  · exact (M.l126_false_of_uncut_ovSegments hpath hreg htop hbottom h33A hne hA
      hnS hn'S hC hov hnobot hnotop).elim

/-- **Lemma 12.6**, printed page 135, as one proposition, verbatim:

> "For each `{33A}` molecule `{n, n'}` obtained in any cutting sequence after
> any deletion of O-atoms, if the atom pair `{n, n'}` is not primitive in `M`
> before any operation, then by splitting into 2 sub-cases, we can either make
> this `{33A}` molecule good, or cut it into a good `{3}` and a normal `{2}`
> molecule."

What the printed hypothesis `hprim` does here, and why it cannot be dropped.
The printed case exhaustion is not a statement about `n` and `n'` alone: its
first two branches are about the C-atoms `q1` and `qr` of Definition 12.4 and
about the O-atoms of the two ov-segments that join them to `n` and `n'`.  So
the input `htri` is assumed for every pair `(q, q')` that can play the role of
`(q1, qr)`, and the proof has to produce one before it can use the assumption.
The only production is the chain of Definition 12.4, which exists exactly
because the pair fails to be primitive: `hprim` with the layer equality gives
`M.HasCOvChain n n'` through `l126_goodThirtyThreeA_or_hasCOvChain`, and
`l126_exists_chainEnds_of_hasCOvChain` reads `q1` and `qr` off it.  The layer
equality in turn is where the bridge `hcompat` is used, since Definition 12.4
reads `LayerData.atomLayer` while the opening dichotomy of the printed proof
produces `SplittingData.layer`.

Dropping `hprim` would leave `htri` uninstantiable: the other hypotheses give
only `M.OvParent n n'` and the two C-atom facts, so the only atoms they name
for `(q, q')` are `n` and `n'`, and every one of the four choices needs a cycle
of ov-parenthood at `n` or at `n'`, as the docstring of `l126ChainEnds` spells
out; no such cycle is available.

The remaining hypotheses are the named inputs listed in the module header:
both atoms are C-atoms (Proposition 10.4(3)), `n` is the ov-parent of `n'`,
the times decrease along ov-parenthood, and the case exhaustion itself.  The
outer quantifier over cutting sequences and over deletions of O-atoms is not
formalized: `S` is one state and `A` one piece of it. -/
theorem l126_outcome_of_not_primitive (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S A : Finset M.Atom} {n n' : M.Atom} {d : ℕ} {data : LayerData M}
    {D : M.SplittingData d} (hcompat : data.SplittingLayerCompatible D)
    (h33A : M.PieceIsThirtyThreeA S A) (hne : n ≠ n') (hA : A = {n, n'})
    (hnS : n ∈ S) (hn'S : n' ∈ S) (hC : M.l126BothCAtoms n n')
    (hov : M.OvParent n n') (hprim : ¬ M.IsPrimitivePair data n n')
    (hmono : M.l126TimeMonotoneAlongOvChild D)
    (htri : ∀ q q' : M.Atom, M.l126ChainEnds n n' q q' →
      M.l126CutTrichotomy D S A n n' q q') :
    M.lemma126Outcome S A D := by
  have hnA : n ∈ A := by
    rw [hA]; exact Finset.mem_insert_self n {n'}
  have hn'A : n' ∈ A := by
    rw [hA]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self n')
  rcases M.l126_goodThirtyThreeA_or_hasCOvChain htop hbottom D hcompat h33A hne
      hA (M.l126_pieceDegree_eq_three_of_mem h33A.1 hnA)
      (M.l126_pieceDegree_eq_three_of_mem h33A.1 hn'A) hov hprim with
    hgood | hchain
  · exact Or.inl hgood
  · obtain ⟨q, q', hends⟩ := M.l126_exists_chainEnds_of_hasCOvChain hchain
    exact M.l126_outcome_of_trichotomy hpath hreg htop hbottom h33A hne hA hnS
      hn'S hC hov hmono hends (htri q q' hends)

/-- **Lemma 12.6**, printed page 135, the hypothesis "the atom pair
`{n, n'}` is not primitive in `M` before any operation" put to work: for a
pair in one layer with `n` an ov-parent of `n'`, non-primitivity supplies the
chain of Definition 12.4, hence the C-atom `q1` that is an ov-child of `n`
and the C-atom `qr` that is an ov-parent of `n'`. -/
theorem l126_exists_chain_of_not_primitive (M : RawIncidence)
    {data : LayerData M} {n n' : M.Atom}
    (hlayer : data.atomLayer n = data.atomLayer n')
    (hov : M.OvParent n n') (h : ¬ M.IsPrimitivePair data n n') :
    (∃ q : M.Atom, M.OvParent n q ∧ M.atomKind q = .C) ∧
      ∃ q : M.Atom, M.OvParent q n' ∧ M.atomKind q = .C := by
  have hchain := M.l126_hasCOvChain_of_not_isPrimitivePair hlayer hov h
  exact ⟨M.l126_exists_qOne hchain, M.l126_exists_qR hchain⟩

end RawIncidence

end Boltzmann.Molecule
