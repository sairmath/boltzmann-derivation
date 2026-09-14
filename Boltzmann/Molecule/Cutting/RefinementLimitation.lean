import Boltzmann.Molecule.Cutting.Prop1213Bounds
import Boltzmann.Molecule.Cutting.Prop1215Counting

/-!
# The refinement limitation, kernel-checked

Locked source: arXiv:2408.07818v3 (Deng-Hani-Ma), printed pages 67, 137-138.

This file turns a limitation of this development, so far recorded in prose --
the docstrings of `RawIncidence.b1213Hypotheses` and
`RawIncidence.c1215Remark105`, and finding 49 of
`docs/CLAUDE_SECTION12_STATUS.md` -- into compiled theorems: a molecule, a
layer refinement over it that satisfies every clause of Definition 12.8 as
formalized here, and a proof that `RawIncidence.b1213Remark105` is FALSE of
that refinement's surviving atom set -- together with the other half, the
same molecule with the empty deletion set, where the same predicate is TRUE.
The limitation is therefore re-verified by every gate run instead of being
asserted in a document.

## What the limitation is

Definition 8.1(1), printed page 67, verbatim:

> "(1) Delete an O-atom. Let `o` be an O-atom with 4 edges `e_i`
>      (`1 <= i <= 4`) connected to other atoms `n_i`, where `e_1` and `e_3`
>      are serial and same for `e_2` and `e_4`. By deleting the O-atom `o`,
>      we remove `o` and the 4 edges `e_j` from `M`, and add two bonds `e'_1`
>      between `n_1` and `n_3`, and `e'_2` between `n_2` and `n_4`, with the
>      same top/bottom assignment as `(e_1, e_3)` and `(e_2, e_4)`. Here if
>      some `n_i` is absent, say `e_3` is a free end at `o`, then the bond
>      `(e_1, e_3)` should be replaced by a free end at `n_1`, etc."

This development models deleting by SHRINKING an atom set inside a fixed
ambient molecule.  A `LayerData.Refinement` is a `Finset` of deleted atoms
together with a thin layer index; `RawIncidence.BondAdjacent` is read in the
bond graph that the unchanged ambient `M` induces on the survivors; no edge
of `M` is ever added, removed or re-spliced.  The two replacement bonds
`e'_1` and `e'_2` are therefore never added.

Definition 12.8(1) refines a layer by deleting O-atoms in exactly the sense
of Definition 8.1(1).  Consequently two survivors of one particle line that
are separated only by deleted O-atoms are joined in the print and are NOT
joined here, and Remark 10.5(i), as formalized over ambient adjacency by
`RawIncidence.b1213Remark105`, can FAIL after refining.

## What is proved here

* `refLimitNoLineBridge` and `refLimitNotBondAdjacentViaLine`: the general
  claim, from `M.LinePathWellFormed` alone and for an arbitrary
  `M : RawIncidence`.  If `m` is the parent of `n` via `b1`, `n'` is the
  parent of `m` via `b2` and `b1`, `b2` lie on one particle line, then no
  edge OF THAT SAME LINE makes `n` and `n'` bond adjacent.  This is exactly
  the replacement bond of Definition 8.1(1) being absent.  It is a statement
  about the edges of the one line only: it does not by itself exclude an edge
  of some other line joining `n` and `n'`, which is why the concrete molecule
  below is also needed.
* `refLimitCX` with `refLimitTwoTop`, `refLimitTwoBottom`,
  `refLimitBondOrient`, `refLimitLineEnds`, `refLimitLinePath` and
  `refLimitDataWF`: a three-atom molecule whose first particle line runs, from
  bottom to top, C-atom `refLimitNa`, O-atom `refLimitMa`, C-atom
  `refLimitNpa`, carrying both valence certificates, the bond orientation
  certificate, the line end certificate, `LinePathWellFormed`, and a
  well-formed `LayerData`.
* `refLimitRfWF`: the refinement `refLimitRf`, which deletes exactly the
  interior O-atom `refLimitMa`, satisfies `Rf.WellFormed hbond gamma` for
  EVERY `gamma` -- every clause of Definition 12.8 this development states.
* `refLimitRemark105Survivors_false`: `b1213Remark105 refLimitRf.survivors`
  is FALSE.  The two surviving C-atoms lie in different bond components of
  the survivor set, and the one particle line meets both.
* `refLimitFailSurvivors`, `refLimitFailAboveU`, `refLimitFailAboveD_none`,
  `refLimitFailAboveD_some`, `refLimitFailClosed_none`,
  `refLimitFailClosed_some`, `refLimitFailHalfOpen_none`,
  `refLimitFailHalfOpen_some`, `refLimitFailMiddle_none` and
  `refLimitFailMiddle_some`: the same failure for each of the six
  survivors-built atom set families, in both branches of `zD`.
* `refLimitC1215Remark105Icc_false`: the same failure for `c1215Remark105`,
  at the thin layer interval `Rf.atomsThinIcc` where every use of that
  predicate occurs.
* `refLimitHypotheses_false`: `b1213Hypotheses` is uninhabitable over this
  molecule, this layer data and this refinement, for every `gamma`, every
  `LayerSelectionConstants` and every `Definition1212` -- the refuted field
  `remark105Survivors` mentions none of them.
* `refLimitRf0WF` and `refLimitRemark105Rf0_true`: THE OTHER HALF.  The same
  molecule with the EMPTY deletion set carries a refinement that is well
  formed for every `gamma` and whose survivors DO satisfy `b1213Remark105`.

## A narrowing, NOT a vacuity, and NOT unsoundness

Nothing here says that any theorem of this development is wrong.  The
theorems that take `b1213Hypotheses`, or `c1215Remark105`, are sound; what is
narrower than the print is their HYPOTHESIS SET.  `refLimitRf0WF` together
with `refLimitRemark105Rf0_true` is the proof that the narrowing is not a
collapse: the record is satisfiable, so the results are not proved over an
empty hypothesis.  What the compiled counterexample shows is that the
satisfying refinements are fewer than `Refinement.WellFormed` AS FORMALIZED
HERE allows: it admits refinements that separate two surviving atoms of one
particle line by a deleted O-atom, and those falsify the six fields.

The print does NOT admit them.  Printed Definition 12.8(1), page 137, deletes
O-atoms only "as long as each deletion disconnects two cyclic clusters `Q_j`
(i.e. these two clusters belong to different components after deletion)", and
`Refinement.WellFormed` of `RefinedLayers.lean` carries no such field --
`deleted_isOverlap` says only that deleted atoms are O-atoms.  So the gap
this module records is in this development's RENDERING of Definition 12.8(1),
not in the paper.

The molecule below makes the point sharply: its layer is a FOREST
(`refLimitRecollisionZero`), so it carries no cyclic cluster at all, and the
printed process would delete NOTHING in it.  The refinement `refLimitRf` is
therefore outside the printed process entirely rather than an illegal step
within it.

WHAT THIS MODULE DOES NOT SHOW, stated because it bounds the finding: it does
NOT exhibit a refinement that the PRINT permits and that falsifies the six
fields.  Whether one exists is OPEN.  Building it would need an O-atom
genuinely joining two cyclic clusters, which is not attempted here.

## Exactly which hypotheses inherit this

* The SIX survivors-based fields of `RawIncidence.b1213Hypotheses`
  (`Prop1213Bounds.lean`): `remark105Survivors`, `remark105AboveU`,
  `remark105AboveD`, `remark105Closed`, `remark105HalfOpen` and
  `remark105Middle`.  Each is `b1213Remark105` of a set carved out of
  `Rf.survivors`, and `refLimitIoi_eq`, `refLimitIio_eq`, `refLimitIic_eq`,
  `refLimitIcc_eq`, `refLimitIoc_eq` and `refLimitIoo_eq` show that over this
  molecule each of those sets IS `refLimitRf.survivors`.
* Every use of `RawIncidence.c1215Remark105` (`Prop1215Counting.lean`).  Each
  one is at `Rf.atomsThinIcc zeta zetaZero`, a closed thin layer interval of
  the survivors, and `refLimitC1215Remark105Icc_false` refutes it there.
* `remark105AtomsAt` is NOT affected.  It is `b1213Remark105` of
  `data.atomsAt sel.upper.layerOne`, and `LayerData.atomsAt` filters
  `M.atomFinset` by the atom's layer with no reference to deletion at all.
  `refLimitRemark105AtomsAt_true` confirms this on the counterexample itself:
  the unrefined layer still contains the O-atom, so its two C-atoms are in
  one bond component and Remark 10.5(i) holds there.

## One root cause, several consequences

The same omission is what costs Proposition 12.9(8), printed page 138, its
printed constant: the print reads "with at most `2R` exceptions", and the `2`
comes from the four neighbours of a deleted O-atom falling into at most two
components once `e'_1` and `e'_2` are added.  Without those bonds the four
neighbours can fall into four components, and what
`Boltzmann/Molecule/Cutting/Prop129Transfer.lean` proves instead is `6R`
(`tr129ClauseEightRho_six`).  The missing replacement bonds are therefore one
root cause with several separate consequences, of which the Remark 10.5(i)
failure compiled here is the one that reaches Propositions 12.13 and 12.15.

## Naming

Every declaration in this file carries the `refLimit` prefix.  None of them
is a general fact about molecules except `refLimitNoLineBridge` and
`refLimitNotBondAdjacentViaLine`, which are stated for an arbitrary
`M : RawIncidence` and say so; everything else is about the single
counterexample molecule `refLimitCX`.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace Boltzmann.Molecule

open RawIncidence

/-! ## The general claim: bond adjacency never bridges a deleted atom -/

section General

variable {M : RawIncidence}

/-- **The general claim, for an arbitrary molecule.**  Let `n`, `m`, `n'` be
consecutive on one particle line -- `m` the parent of `n` through the bond
`b1`, `n'` the parent of `m` through the bond `b2`, both bonds on the same
line -- with `n ≠ m`.  Then no edge `e` OF THAT SAME LINE makes `n` and `n'`
bond adjacent, in either orientation.

This is the replacement bond of Definition 8.1(1), printed page 67, being
absent: deleting `m` here leaves `n` and `n'` unjoined along their own line.

The only certificate used is `M.LinePathWellFormed`, through
`RawIncidence.serialAt_edges_eq_of_same_atom_line` (uniqueness of the serial
pair at one atom of one line) and
`RawIncidence.LinePathWellFormed.edgePrecedes_irrefl` (acyclicity of the
bottom-to-top edge order along a line), both consequences of the nodup
traversal in `RawIncidence.FormsOrientedLinePath`. -/
theorem refLimitNoLineBridge (hpath : M.LinePathWellFormed)
    {b1 b2 e : M.Edge} {m n n' : M.Atom}
    (hb1 : M.ParentVia b1 m n) (hb2 : M.ParentVia b2 n' m)
    (hline12 : M.lineOfEdge b1 = M.lineOfEdge b2)
    (hnm : n ≠ m)
    (hle : M.lineOfEdge e = M.lineOfEdge b1)
    (hbridge : M.ParentVia e n n' ∨ M.ParentVia e n' n) : False := by
  have hserial_m : M.SerialAt m b1 b2 := ⟨hb1.2.1, hb2.2.2, hline12⟩
  rcases hbridge with hB | hA
  · have hserial_n : M.SerialAt n e b1 := ⟨hB.2.1, hb1.2.2, hle⟩
    have hserial_np : M.SerialAt n' b2 e :=
      ⟨hb2.2.1, hB.2.2, (hline12.symm.trans hle.symm)⟩
    have h1 : M.EdgePrecedes e b1 := Relation.TransGen.single ⟨n, hserial_n⟩
    have h2 : M.EdgePrecedes b1 b2 := Relation.TransGen.single ⟨m, hserial_m⟩
    have h3 : M.EdgePrecedes b2 e := Relation.TransGen.single ⟨n', hserial_np⟩
    exact hpath.edgePrecedes_irrefl e ((h1.trans h2).trans h3)
  · obtain ⟨pe, hpeAtom, hpeSide, hpeEdge⟩ :=
      (M.edgeAtAtomOnSide_iff n' .bottom e).mp hA.2.1
    obtain ⟨pb, hpbAtom, hpbSide, hpbEdge⟩ :=
      (M.edgeAtAtomOnSide_iff n' .bottom b2).mp hb2.2.1
    obtain ⟨u1, hu1⟩ := hpath.exists_serialAt_portEdge
      (atom := n') (port := pe)
      ((M.mem_bottomPortsAt n' pe).mpr ⟨hpeAtom, hpeSide⟩)
    obtain ⟨u2, hu2⟩ := hpath.exists_serialAt_portEdge
      (atom := n') (port := pb)
      ((M.mem_bottomPortsAt n' pb).mpr ⟨hpbAtom, hpbSide⟩)
    rw [hpeEdge] at hu1
    rw [hpbEdge] at hu2
    have hedges := M.serialAt_edges_eq_of_same_atom_line hpath
      (line := M.lineOfEdge b2) (hle.trans hline12) rfl hu1 hu2
    have hEq : e = b2 := hedges.1
    subst hEq
    exact hnm (hpath.eq_atom_of_edgeAtAtomOnSide hA.2.2 hb2.2.2)

/-- **The general claim, restated as a non-existence.**  For an arbitrary
molecule: `n` and `n'`, separated on one particle line by the single atom
`m`, are joined by no edge of that line.  Bond adjacency in this model
therefore never bridges the atom between them. -/
theorem refLimitNotBondAdjacentViaLine (hpath : M.LinePathWellFormed)
    {b1 b2 : M.Edge} {m n n' : M.Atom}
    (hb1 : M.ParentVia b1 m n) (hb2 : M.ParentVia b2 n' m)
    (hline12 : M.lineOfEdge b1 = M.lineOfEdge b2) (hnm : n ≠ m) :
    ¬ ∃ e : M.Edge, M.lineOfEdge e = M.lineOfEdge b1 ∧
        (M.ParentVia e n n' ∨ M.ParentVia e n' n) := by
  rintro ⟨e, hle, hbridge⟩
  exact refLimitNoLineBridge hpath hb1 hb2 hline12 hnm hle hbridge

end General

/-! ## The counterexample molecule

`refLimitCX` has three atoms and four particle lines.  Its first line
`refLimitLine0` runs, from bottom to top, a free end, the C-atom
`refLimitNa`, the bond `refLimitE1`, the O-atom `refLimitMa`, the bond
`refLimitE2`, the C-atom `refLimitNpa`, a free end.  Each atom additionally
carries one private line made of one bottom and one top free end, so that
every atom has its four ports and both valence certificates hold. -/

/-- Edge index to particle line index: edges `0`-`3` form the three-atom
line, and the pairs `4,5`, `6,7`, `8,9` are the private lines of the three
atoms. -/
def refLimitLineIdx (n : ℕ) : ℕ :=
  if n < 4 then 0 else if n < 6 then 1 else if n < 8 then 2 else 3

/-- `refLimitLineIdx` lands in the four available line indices. -/
theorem refLimitLineIdx_lt (n : ℕ) : refLimitLineIdx n < 4 := by
  simp only [refLimitLineIdx]; split_ifs <;> omega

/-- Port index to edge index.  Ports `4a` and `4a+1` are the bottom ports of
atom `a`, ports `4a+2` and `4a+3` its top ports. -/
def refLimitPeIdx (p : ℕ) : ℕ :=
  if p = 0 then 0 else if p = 1 then 4 else if p = 2 then 1
  else if p = 3 then 5 else if p = 4 then 1 else if p = 5 then 6
  else if p = 6 then 2 else if p = 7 then 7 else if p = 8 then 2
  else if p = 9 then 8 else if p = 10 then 3 else 9

/-- `refLimitPeIdx` lands in the ten available edge indices. -/
theorem refLimitPeIdx_lt (p : ℕ) : refLimitPeIdx p < 10 := by
  simp only [refLimitPeIdx]; split_ifs <;> omega

/-- **The counterexample molecule.**  One particle line carrying, bottom to
top, `refLimitNa` (a C-atom), `refLimitMa` (an O-atom) and `refLimitNpa` (a
C-atom), joined by the two bonds `refLimitE1` and `refLimitE2`; each atom
carries a second particle line made of one bottom and one top free end. -/
def refLimitCX : RawIncidence where
  atomCount := 3
  edgeCount := 10
  portCount := 12
  lineCount := 4
  linkCount := 0
  atomKind a := if a.val.val = 1 then .O else .C
  edgeForm e :=
    if e.val.val = 1 ∨ e.val.val = 2 then .bond else .nonemptyEnd .free
  portEdge p := ⟨⟨refLimitPeIdx p.val.val, refLimitPeIdx_lt _⟩⟩
  portAtom p := ⟨⟨p.val.val / 4, by have := p.val.isLt; omega⟩⟩
  portSide p := if p.val.val % 4 < 2 then .bottom else .top
  lineOfEdge e := ⟨⟨refLimitLineIdx e.val.val, refLimitLineIdx_lt _⟩⟩

/-- The bottom C-atom of the three-atom line. -/
def refLimitNa : refLimitCX.Atom := ⟨⟨0, by change 0 < 3; omega⟩⟩

/-- The interior O-atom of the three-atom line: the atom the refinement
deletes. -/
def refLimitMa : refLimitCX.Atom := ⟨⟨1, by change 1 < 3; omega⟩⟩

/-- The top C-atom of the three-atom line. -/
def refLimitNpa : refLimitCX.Atom := ⟨⟨2, by change 2 < 3; omega⟩⟩

/-- The deleted atom really is an O-atom, as Definition 12.8(1) requires. -/
theorem refLimitMaIsO : refLimitCX.atomKind refLimitMa = .O := rfl

/-! ## The local claim on the counterexample, decided -/

/-- A decidable spelling of `RawIncidence.ParentVia` on `refLimitCX`. -/
def refLimitPV (e : refLimitCX.Edge) (x y : refLimitCX.Atom) : Prop :=
  refLimitCX.edgeForm e = .bond ∧
    (∃ p : refLimitCX.Port, refLimitCX.portAtom p = x ∧
      refLimitCX.portSide p = .bottom ∧ refLimitCX.portEdge p = e) ∧
    (∃ p : refLimitCX.Port, refLimitCX.portAtom p = y ∧
      refLimitCX.portSide p = .top ∧ refLimitCX.portEdge p = e)

/-- `refLimitPV` is decidable, which is what lets the bond structure of
`refLimitCX` be settled by `decide`. -/
instance refLimitDecidablePV (e : refLimitCX.Edge) (x y : refLimitCX.Atom) :
    Decidable (refLimitPV e x y) := by
  unfold refLimitPV; infer_instance

/-- `refLimitPV` is `RawIncidence.ParentVia`. -/
theorem refLimitParentVia_iff (e : refLimitCX.Edge)
    (x y : refLimitCX.Atom) :
    refLimitCX.ParentVia e x y ↔ refLimitPV e x y := by
  unfold RawIncidence.ParentVia refLimitPV
  rw [refLimitCX.edgeAtAtomOnSide_iff, refLimitCX.edgeAtAtomOnSide_iff]

/-- Bond adjacency on `refLimitCX`, in decidable form. -/
theorem refLimitBondAdj_iff (x y : refLimitCX.Atom) :
    refLimitCX.BondAdjacent x y ↔
      (∃ e : refLimitCX.Edge, refLimitPV e x y) ∨
        (∃ e : refLimitCX.Edge, refLimitPV e y x) := by
  unfold RawIncidence.BondAdjacent RawIncidence.Parent
  constructor
  · rintro (⟨e, h⟩ | ⟨e, h⟩)
    · exact Or.inl ⟨e, (refLimitParentVia_iff _ _ _).mp h⟩
    · exact Or.inr ⟨e, (refLimitParentVia_iff _ _ _).mp h⟩
  · rintro (⟨e, h⟩ | ⟨e, h⟩)
    · exact Or.inl ⟨e, (refLimitParentVia_iff _ _ _).mpr h⟩
    · exact Or.inr ⟨e, (refLimitParentVia_iff _ _ _).mpr h⟩

/-- The lower bond of the three-atom line is really there. -/
theorem refLimitBond_n_m : refLimitCX.BondAdjacent refLimitNa refLimitMa := by
  rw [refLimitBondAdj_iff]; decide

/-- The upper bond of the three-atom line is really there. -/
theorem refLimitBond_m_np :
    refLimitCX.BondAdjacent refLimitMa refLimitNpa := by
  rw [refLimitBondAdj_iff]; decide

/-- **The local claim on the counterexample.**  The two C-atoms, separated on
their particle line by the single O-atom `refLimitMa`, are NOT bond adjacent:
no replacement bond of Definition 8.1(1) exists, along their own line or any
other. -/
theorem refLimitNotBond_n_np :
    ¬ refLimitCX.BondAdjacent refLimitNa refLimitNpa := by
  rw [refLimitBondAdj_iff]; decide

/-! ## The molecule is a genuine molecule -/

/-- The bottom free end of the three-atom line. -/
def refLimitE0 : refLimitCX.Edge := ⟨⟨0, by change 0 < 10; omega⟩⟩
/-- The lower bond of the three-atom line. -/
def refLimitE1 : refLimitCX.Edge := ⟨⟨1, by change 1 < 10; omega⟩⟩
/-- The upper bond of the three-atom line. -/
def refLimitE2 : refLimitCX.Edge := ⟨⟨2, by change 2 < 10; omega⟩⟩
/-- The top free end of the three-atom line. -/
def refLimitE3 : refLimitCX.Edge := ⟨⟨3, by change 3 < 10; omega⟩⟩
/-- The bottom free end of the private line of `refLimitNa`. -/
def refLimitE4 : refLimitCX.Edge := ⟨⟨4, by change 4 < 10; omega⟩⟩
/-- The top free end of the private line of `refLimitNa`. -/
def refLimitE5 : refLimitCX.Edge := ⟨⟨5, by change 5 < 10; omega⟩⟩
/-- The bottom free end of the private line of `refLimitMa`. -/
def refLimitE6 : refLimitCX.Edge := ⟨⟨6, by change 6 < 10; omega⟩⟩
/-- The top free end of the private line of `refLimitMa`. -/
def refLimitE7 : refLimitCX.Edge := ⟨⟨7, by change 7 < 10; omega⟩⟩
/-- The bottom free end of the private line of `refLimitNpa`. -/
def refLimitE8 : refLimitCX.Edge := ⟨⟨8, by change 8 < 10; omega⟩⟩
/-- The top free end of the private line of `refLimitNpa`. -/
def refLimitE9 : refLimitCX.Edge := ⟨⟨9, by change 9 < 10; omega⟩⟩

/-- The three-atom particle line. -/
def refLimitLine0 : refLimitCX.Line := ⟨⟨0, by change 0 < 4; omega⟩⟩
/-- The private particle line of `refLimitNa`. -/
def refLimitLine1 : refLimitCX.Line := ⟨⟨1, by change 1 < 4; omega⟩⟩
/-- The private particle line of `refLimitMa`. -/
def refLimitLine2 : refLimitCX.Line := ⟨⟨2, by change 2 < 4; omega⟩⟩
/-- The private particle line of `refLimitNpa`. -/
def refLimitLine3 : refLimitCX.Line := ⟨⟨3, by change 3 < 4; omega⟩⟩

/-- The port of `refLimitCX` with index `k`. -/
def refLimitPt (k : ℕ) (h : k < 12) : refLimitCX.Port := ⟨⟨k, h⟩⟩

/-- Every atom of `refLimitCX` has exactly two top ports. -/
theorem refLimitTwoTop : refLimitCX.AtomsHaveTwoTopPorts := by
  intro a; revert a; decide

/-- Every atom of `refLimitCX` has exactly two bottom ports. -/
theorem refLimitTwoBottom : refLimitCX.AtomsHaveTwoBottomPorts := by
  intro a; revert a; decide

/-- Every bond of `refLimitCX` has one bottom and one top endpoint. -/
theorem refLimitBondOrient : refLimitCX.BondOrientationWellFormed := by
  constructor <;> (intro e he) <;> revert he <;> (rcases e with ⟨e⟩) <;>
    (fin_cases e) <;> decide

/-- Every particle line of `refLimitCX` has one bottom and one top end. -/
theorem refLimitLineEnds : refLimitCX.LineEndWellFormed := by
  constructor <;> decide

/-! ### The serial pairs along the four lines -/

/-- The serial pair of `refLimitLine0` at the bottom C-atom. -/
theorem refLimitSerialN :
    refLimitCX.SerialAt refLimitNa refLimitE0 refLimitE1 :=
  ⟨(refLimitCX.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨refLimitPt 0 (by omega), rfl, rfl, rfl⟩,
    (refLimitCX.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨refLimitPt 2 (by omega), rfl, rfl, rfl⟩, rfl⟩

/-- The serial pair of `refLimitLine0` at the interior O-atom. -/
theorem refLimitSerialM :
    refLimitCX.SerialAt refLimitMa refLimitE1 refLimitE2 :=
  ⟨(refLimitCX.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨refLimitPt 4 (by omega), rfl, rfl, rfl⟩,
    (refLimitCX.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨refLimitPt 6 (by omega), rfl, rfl, rfl⟩, rfl⟩

/-- The serial pair of `refLimitLine0` at the top C-atom. -/
theorem refLimitSerialNp :
    refLimitCX.SerialAt refLimitNpa refLimitE2 refLimitE3 :=
  ⟨(refLimitCX.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨refLimitPt 8 (by omega), rfl, rfl, rfl⟩,
    (refLimitCX.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨refLimitPt 10 (by omega), rfl, rfl, rfl⟩, rfl⟩

/-- The serial pair of the private line of `refLimitNa`. -/
theorem refLimitSerialNSide :
    refLimitCX.SerialAt refLimitNa refLimitE4 refLimitE5 :=
  ⟨(refLimitCX.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨refLimitPt 1 (by omega), rfl, rfl, rfl⟩,
    (refLimitCX.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨refLimitPt 3 (by omega), rfl, rfl, rfl⟩, rfl⟩

/-- The serial pair of the private line of `refLimitMa`. -/
theorem refLimitSerialMSide :
    refLimitCX.SerialAt refLimitMa refLimitE6 refLimitE7 :=
  ⟨(refLimitCX.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨refLimitPt 5 (by omega), rfl, rfl, rfl⟩,
    (refLimitCX.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨refLimitPt 7 (by omega), rfl, rfl, rfl⟩, rfl⟩

/-- The serial pair of the private line of `refLimitNpa`. -/
theorem refLimitSerialNpSide :
    refLimitCX.SerialAt refLimitNpa refLimitE8 refLimitE9 :=
  ⟨(refLimitCX.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨refLimitPt 9 (by omega), rfl, rfl, rfl⟩,
    (refLimitCX.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨refLimitPt 11 (by omega), rfl, rfl, rfl⟩, rfl⟩

/-- The lower bond: the O-atom is the parent of the bottom C-atom. -/
theorem refLimitPvB1 :
    refLimitCX.ParentVia refLimitE1 refLimitMa refLimitNa :=
  ⟨rfl, (refLimitCX.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨refLimitPt 4 (by omega), rfl, rfl, rfl⟩,
    (refLimitCX.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨refLimitPt 2 (by omega), rfl, rfl, rfl⟩⟩

/-- The upper bond: the top C-atom is the parent of the O-atom. -/
theorem refLimitPvB2 :
    refLimitCX.ParentVia refLimitE2 refLimitNpa refLimitMa :=
  ⟨rfl, (refLimitCX.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨refLimitPt 8 (by omega), rfl, rfl, rfl⟩,
    (refLimitCX.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨refLimitPt 6 (by omega), rfl, rfl, rfl⟩⟩

/-- The bottom end of the three-atom line. -/
theorem refLimitBottomLine0 :
    (refLimitLineEnds.bottomEndOf refLimitLine0).1 = refLimitE0 :=
  congrArg Subtype.val (refLimitLineEnds.bottomEndOf_lineOfEdge
    ⟨refLimitE0, by change refLimitE0 ∈ refLimitCX.bottomEndEdges; decide⟩)

/-- The top end of the three-atom line. -/
theorem refLimitTopLine0 :
    (refLimitLineEnds.topEndOf refLimitLine0).1 = refLimitE3 :=
  congrArg Subtype.val (refLimitLineEnds.topEndOf_lineOfEdge
    ⟨refLimitE3, by change refLimitE3 ∈ refLimitCX.topEndEdges; decide⟩)

/-- The bottom end of the private line of `refLimitNa`. -/
theorem refLimitBottomLine1 :
    (refLimitLineEnds.bottomEndOf refLimitLine1).1 = refLimitE4 :=
  congrArg Subtype.val (refLimitLineEnds.bottomEndOf_lineOfEdge
    ⟨refLimitE4, by change refLimitE4 ∈ refLimitCX.bottomEndEdges; decide⟩)

/-- The top end of the private line of `refLimitNa`. -/
theorem refLimitTopLine1 :
    (refLimitLineEnds.topEndOf refLimitLine1).1 = refLimitE5 :=
  congrArg Subtype.val (refLimitLineEnds.topEndOf_lineOfEdge
    ⟨refLimitE5, by change refLimitE5 ∈ refLimitCX.topEndEdges; decide⟩)

/-- The bottom end of the private line of `refLimitMa`. -/
theorem refLimitBottomLine2 :
    (refLimitLineEnds.bottomEndOf refLimitLine2).1 = refLimitE6 :=
  congrArg Subtype.val (refLimitLineEnds.bottomEndOf_lineOfEdge
    ⟨refLimitE6, by change refLimitE6 ∈ refLimitCX.bottomEndEdges; decide⟩)

/-- The top end of the private line of `refLimitMa`. -/
theorem refLimitTopLine2 :
    (refLimitLineEnds.topEndOf refLimitLine2).1 = refLimitE7 :=
  congrArg Subtype.val (refLimitLineEnds.topEndOf_lineOfEdge
    ⟨refLimitE7, by change refLimitE7 ∈ refLimitCX.topEndEdges; decide⟩)

/-- The bottom end of the private line of `refLimitNpa`. -/
theorem refLimitBottomLine3 :
    (refLimitLineEnds.bottomEndOf refLimitLine3).1 = refLimitE8 :=
  congrArg Subtype.val (refLimitLineEnds.bottomEndOf_lineOfEdge
    ⟨refLimitE8, by change refLimitE8 ∈ refLimitCX.bottomEndEdges; decide⟩)

/-- The top end of the private line of `refLimitNpa`. -/
theorem refLimitTopLine3 :
    (refLimitLineEnds.topEndOf refLimitLine3).1 = refLimitE9 :=
  congrArg Subtype.val (refLimitLineEnds.topEndOf_lineOfEdge
    ⟨refLimitE9, by change refLimitE9 ∈ refLimitCX.topEndEdges; decide⟩)

/-- `refLimitCX` has exactly the four listed particle lines. -/
theorem refLimitAllLines (line : refLimitCX.Line) :
    line = refLimitLine0 ∨ line = refLimitLine1 ∨ line = refLimitLine2 ∨
      line = refLimitLine3 := by
  revert line; decide

/-- **The particle-line certificate for `refLimitCX`.**  This is the single
hypothesis `refLimitNoLineBridge` runs on, so the counterexample is a
molecule of exactly the kind the general claim covers. -/
theorem refLimitLinePath : refLimitCX.LinePathWellFormed where
  bondOrientation := refLimitBondOrient
  nonemptyEndArity := by
    intro e status he
    revert he; rcases e with ⟨e⟩; fin_cases e <;> cases status <;> decide
  emptyEndArity := by
    intro e he
    revert he; rcases e with ⟨e⟩; fin_cases e <;> decide
  lineEnds := refLimitLineEnds
  formsPath := by
    intro line
    rcases refLimitAllLines line with rfl | rfl | rfl | rfl
    · unfold RawIncidence.FormsOrientedLinePath
      rw [refLimitBottomLine0, refLimitTopLine0]
      exact Or.inr ⟨by decide, by decide, refLimitNa,
        .step refLimitSerialN refLimitPvB1
          (.step refLimitSerialM refLimitPvB2 (.finish refLimitSerialNp)),
        by decide, by decide, by decide⟩
    · unfold RawIncidence.FormsOrientedLinePath
      rw [refLimitBottomLine1, refLimitTopLine1]
      exact Or.inr ⟨by decide, by decide, refLimitNa,
        .finish refLimitSerialNSide, by decide, by decide, by decide⟩
    · unfold RawIncidence.FormsOrientedLinePath
      rw [refLimitBottomLine2, refLimitTopLine2]
      exact Or.inr ⟨by decide, by decide, refLimitMa,
        .finish refLimitSerialMSide, by decide, by decide, by decide⟩
    · unfold RawIncidence.FormsOrientedLinePath
      rw [refLimitBottomLine3, refLimitTopLine3]
      exact Or.inr ⟨by decide, by decide, refLimitNpa,
        .finish refLimitSerialNpSide, by decide, by decide, by decide⟩

/-! ## Away from the deleted atom there are no bonds at all -/

/-- Every bond of `refLimitCX` has the O-atom `refLimitMa` as an endpoint, so
two atoms both different from it are never bond adjacent. -/
theorem refLimitNoBondOffM : ∀ x y : refLimitCX.Atom,
    x ≠ refLimitMa → y ≠ refLimitMa → ¬ refLimitCX.BondAdjacent x y := by
  have key : ∀ x y : refLimitCX.Atom, x ≠ refLimitMa → y ≠ refLimitMa →
      ¬ ((∃ e : refLimitCX.Edge, refLimitPV e x y) ∨
        (∃ e : refLimitCX.Edge, refLimitPV e y x)) := by decide
  intro x y hx hy h
  exact key x y hx hy ((refLimitBondAdj_iff x y).mp h)

/-- Inside a bond-free atom set of `refLimitCX`, connectivity is equality. -/
theorem refLimitNotSame {A : Finset refLimitCX.Atom}
    (hno : ∀ x y : refLimitCX.Atom, x ∈ A → y ∈ A →
      ¬ refLimitCX.BondAdjacent x y)
    {a b : refLimitCX.AtomIn A}
    (h : refLimitCX.SameBondComponentWithin A a b) : a = b := by
  induction h with
  | rel x y hxy => exact absurd hxy (hno x.1 y.1 x.2 y.2)
  | refl x => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A bond-free atom set of `refLimitCX` is a forest. -/
theorem refLimitForestOfNoBond {A : Finset refLimitCX.Atom}
    (hno : ∀ x y : refLimitCX.Atom, x ∈ A → y ∈ A →
      ¬ refLimitCX.BondAdjacent x y) :
    refLimitCX.IsForestIn refLimitBondOrient A := by
  classical
  have hbonds : refLimitCX.bondsWithin refLimitBondOrient A = ∅ := by
    ext bond
    simp only [Finset.notMem_empty, iff_false]
    intro hmem
    rw [refLimitCX.mem_bondsWithin] at hmem
    exact hno _ _ hmem.1 hmem.2
      (Or.inl ⟨bond.1, refLimitBondOrient.parentVia_endpoints bond⟩)
  have hinj : Function.Injective
      (Quotient.mk (refLimitCX.bondComponentSetoid A)) := by
    intro a b hab
    exact refLimitNotSame hno
      ((refLimitCX.bondComponentMk_eq_iff A a b).mp hab)
  have hbij : Function.Bijective
      (Quotient.mk (refLimitCX.bondComponentSetoid A)) :=
    ⟨hinj, Quotient.mk_surjective⟩
  have hsub : Nat.card {x : refLimitCX.Atom // x ∈ A} = A.card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_coe A
  have hcard : refLimitCX.bondComponentNumber A = A.card := by
    rw [refLimitCX.b1213BondComponentNumber_eq A]
    rw [← hsub]
    exact Nat.card_congr (Equiv.ofBijective _ hbij).symm
  unfold RawIncidence.IsForestIn RawIncidence.recollisionNumber
    RawIncidence.bondNumberWithin
  rw [hbonds, Finset.card_empty, hcard]
  omega

/-! ## The layer data and the refinement of Definition 12.8(1) -/

/-- The layer bounds of the counterexample. -/
def refLimitBounds : LayerBounds := ⟨0, 3, by omega⟩

/-- The start layer of every atom. -/
def refLimitLayer0 : AtomLayer refLimitBounds := ⟨0, by decide⟩

/-- The physical layer holding all three atoms. -/
def refLimitLayer2 : AtomLayer refLimitBounds := ⟨2, by decide⟩

/-- The layer data: all three atoms sit in the physical layer `2`. -/
def refLimitData : LayerData refLimitCX where
  bounds := refLimitBounds
  atomLayer _ := refLimitLayer2
  startLayer _ := refLimitLayer0
  finishLayer _ := .rootSentinel

/-- The layer data is well formed. -/
theorem refLimitDataWF : refLimitData.WellFormed where
  parentLayersMonotone := fun _ _ _ => Nat.le_refl _
  atomsWithinLifespans := fun _ _ _ => ⟨Nat.zero_le _, trivial⟩

/-- **The refinement.**  It deletes exactly the interior O-atom
`refLimitMa` of the line `refLimitLine0`; nothing is refined further, so
every surviving atom keeps the thin layer index `0`.

This deletion is admitted by `Refinement.WellFormed` -- see `refLimitRfWF` --
and is NOT one printed Definition 12.8(1) would make.  That definition
deletes only to disconnect two cyclic clusters, and this molecule has none:
its layer is a forest, `refLimitRecollisionZero`.  The printed process would
delete nothing here at all. -/
def refLimitRf : refLimitData.Refinement where
  deleted := {refLimitMa}
  index _ := 0

/-- The survivors are the two C-atoms. -/
theorem refLimitMem_surv (a : refLimitCX.Atom) :
    a ∈ refLimitRf.survivors ↔ a ≠ refLimitMa := by
  rw [LayerData.Refinement.mem_survivors]
  change a ∉ ({refLimitMa} : Finset refLimitCX.Atom) ↔ a ≠ refLimitMa
  simp

/-- The bottom C-atom survives. -/
theorem refLimitNaMem : refLimitNa ∈ refLimitRf.survivors :=
  (refLimitMem_surv refLimitNa).mpr (by decide)

/-- The top C-atom survives. -/
theorem refLimitNpaMem : refLimitNpa ∈ refLimitRf.survivors :=
  (refLimitMem_surv refLimitNpa).mpr (by decide)

/-- The O-atom does not survive. -/
theorem refLimitMaNotMem : refLimitMa ∉ refLimitRf.survivors :=
  fun h => ((refLimitMem_surv refLimitMa).mp h) rfl

/-- No two survivors are bond adjacent: the only bonds of `refLimitCX` run to
the deleted O-atom. -/
theorem refLimitHnoSurv : ∀ x y : refLimitCX.Atom,
    x ∈ refLimitRf.survivors → y ∈ refLimitRf.survivors →
      ¬ refLimitCX.BondAdjacent x y :=
  fun x y hx hy =>
    refLimitNoBondOffM x y ((refLimitMem_surv x).mp hx)
      ((refLimitMem_surv y).mp hy)

/-- No two atoms of any set of survivors are bond adjacent. -/
theorem refLimitHnoSub {A : Finset refLimitCX.Atom}
    (hA : A ⊆ refLimitRf.survivors) :
    ∀ x y : refLimitCX.Atom, x ∈ A → y ∈ A →
      ¬ refLimitCX.BondAdjacent x y :=
  fun x y hx hy => refLimitHnoSurv x y (hA hx) (hA hy)

/-- Each surviving layer consists of survivors. -/
theorem refLimitSurvivingLayerSubset (layer : AtomLayer refLimitData.bounds) :
    refLimitRf.survivingLayer layer ⊆ refLimitRf.survivors :=
  Finset.filter_subset _ _

/-- Each thin layer consists of survivors. -/
theorem refLimitAtomsAtThinSubset (zeta : ThinLayer refLimitData.bounds) :
    refLimitRf.atomsAtThin zeta ⊆ refLimitRf.survivors :=
  Finset.filter_subset _ _

/-- **The refinement is well formed**, for every `gamma`: it deletes only
O-atoms, uses only the thin layer index `0`, every thin layer it produces is
a forest, and the parent condition holds trivially.  So this refinement
satisfies every clause of Definition 12.8 that this development states. -/
theorem refLimitRfWF (gamma : ℕ) :
    refLimitRf.WellFormed refLimitBondOrient gamma where
  deleted_isOverlap := by decide
  index_le := fun _ => Nat.zero_le _
  index_eq_zero_iff := by
    intro layer a ha
    refine iff_of_true rfl ?_
    refine (refLimitCX.isForestIn_iff_not_isCyclic refLimitBondOrient _).mp
      (refLimitForestOfNoBond (refLimitHnoSub ?_))
    exact fun b hb => refLimitSurvivingLayerSubset layer
      (refLimitCX.componentOfAtomIn_subset _ ⟨a, ha⟩ hb)
  forest := fun zeta =>
    refLimitForestOfNoBond (refLimitHnoSub (refLimitAtomsAtThinSubset zeta))
  parent_index_le := fun _ _ _ _ _ _ => Nat.le_refl 0

/-! ## Remark 10.5(i) fails on the survivors -/

/-- The bond component of the bottom C-atom in the survivor set. -/
def refLimitCompN : refLimitCX.BondComponent refLimitRf.survivors :=
  refLimitCX.atomBondComponent refLimitRf.survivors
    ⟨refLimitNa, refLimitNaMem⟩

/-- The bond component of the top C-atom in the survivor set. -/
def refLimitCompNp : refLimitCX.BondComponent refLimitRf.survivors :=
  refLimitCX.atomBondComponent refLimitRf.survivors
    ⟨refLimitNpa, refLimitNpaMem⟩

/-- The two surviving C-atoms lie in DIFFERENT bond components of the
survivor set: the bond that would join them is the replacement bond of
Definition 8.1(1), which this model never adds. -/
theorem refLimitCompN_ne_CompNp : refLimitCompN ≠ refLimitCompNp := by
  intro h
  have hsame :=
    (refLimitCX.bondComponentMk_eq_iff refLimitRf.survivors _ _).mp h
  have := congrArg Subtype.val (refLimitNotSame refLimitHnoSurv hsame)
  exact absurd this (by decide)

/-- The bottom C-atom lies on the three-atom line. -/
theorem refLimitOnLineNa : refLimitCX.AtomOnLine refLimitNa refLimitLine0 :=
  ⟨refLimitPt 0 (by omega), rfl, rfl⟩

/-- The top C-atom lies on the three-atom line. -/
theorem refLimitOnLineNpa :
    refLimitCX.AtomOnLine refLimitNpa refLimitLine0 :=
  ⟨refLimitPt 10 (by omega), rfl, rfl⟩

/-- The three-atom line meets the component of the bottom C-atom. -/
theorem refLimitMeetsCompN :
    refLimitCX.LineIntersectsAtomSet
      (refLimitCX.componentOfClass refLimitRf.survivors refLimitCompN)
      refLimitLine0 :=
  ⟨refLimitNa, (refLimitCX.mem_componentOfClass _ _ _).mpr
    ⟨refLimitNaMem, rfl⟩, refLimitOnLineNa⟩

/-- The three-atom line meets the component of the top C-atom. -/
theorem refLimitMeetsCompNp :
    refLimitCX.LineIntersectsAtomSet
      (refLimitCX.componentOfClass refLimitRf.survivors refLimitCompNp)
      refLimitLine0 :=
  ⟨refLimitNpa, (refLimitCX.mem_componentOfClass _ _ _).mpr
    ⟨refLimitNpaMem, rfl⟩, refLimitOnLineNpa⟩

/-- **THE COUNTEREXAMPLE.**  Remark 10.5(i), as formalized by
`RawIncidence.b1213Remark105`, is FALSE for the surviving atom set of a
refinement that deletes one interior O-atom of a particle line -- even though
that refinement satisfies `Rf.WellFormed` for every `gamma`, by
`refLimitRfWF`.  The one particle line `refLimitLine0` meets both of the two
distinct components `refLimitCompN` and `refLimitCompNp`. -/
theorem refLimitRemark105Survivors_false :
    ¬ refLimitCX.b1213Remark105 refLimitRf.survivors :=
  fun h => refLimitCompN_ne_CompNp
    (h refLimitLine0 refLimitCompN refLimitCompNp refLimitMeetsCompN
      refLimitMeetsCompNp)

/-! ## Each of the six survivor-built set families carries the same failure

Every one of the six atom sets that the survivors-based `remark105...` fields
of `RawIncidence.b1213Hypotheses` are about equals `refLimitRf.survivors`
over this molecule, for a suitable choice of thin layers. -/

/-- The layer above every atom of the counterexample. -/
def refLimitLayer3 : AtomLayer refLimitBounds := ⟨3, by decide⟩

/-- The thin layer strictly below the atoms. -/
def refLimitZeta0 : ThinLayer refLimitBounds := ⟨refLimitLayer0, 0⟩

/-- The thin layer of all three atoms. -/
def refLimitZeta2 : ThinLayer refLimitBounds := ⟨refLimitLayer2, 0⟩

/-- The thin layer strictly above the atoms. -/
def refLimitZeta3 : ThinLayer refLimitBounds := ⟨refLimitLayer3, 0⟩

/-- `M~_>zU` is the whole survivor set here. -/
theorem refLimitIoi_eq :
    refLimitRf.atomsThinIoi refLimitZeta0 = refLimitRf.survivors := by
  ext a
  simp only [LayerData.Refinement.atomsThinIoi, Finset.mem_filter,
    and_iff_left_iff_imp]
  intro _
  exact Or.inl (by decide : (0:ℕ) < 2)

/-- `M~_<x` is the whole survivor set here. -/
theorem refLimitIio_eq :
    refLimitRf.atomsThinIio refLimitZeta3 = refLimitRf.survivors := by
  ext a
  simp only [LayerData.Refinement.atomsThinIio, Finset.mem_filter,
    and_iff_left_iff_imp]
  intro _
  exact Or.inl (by decide : (2:ℕ) < 3)

/-- `M~_<=x` is the whole survivor set here. -/
theorem refLimitIic_eq :
    layerSelectionAtomsThinIic refLimitRf refLimitZeta2 =
      refLimitRf.survivors := by
  ext a
  simp only [layerSelectionAtomsThinIic, Finset.mem_filter,
    and_iff_left_iff_imp]
  intro _
  exact Or.inr ⟨rfl, Nat.le_refl _⟩

/-- `M~_[zD:x]` is the whole survivor set here. -/
theorem refLimitIcc_eq :
    refLimitRf.atomsThinIcc refLimitZeta0 refLimitZeta2 =
      refLimitRf.survivors := by
  ext a
  simp only [LayerData.Refinement.atomsThinIcc, Finset.mem_filter,
    and_iff_left_iff_imp]
  intro _
  exact ⟨Or.inl (by decide : (0:ℕ) < 2), Or.inr ⟨rfl, Nat.le_refl _⟩⟩

/-- `M~_(zD:x]` is the whole survivor set here. -/
theorem refLimitIoc_eq :
    layerSelectionAtomsThinIoc refLimitRf refLimitZeta0 refLimitZeta2 =
      refLimitRf.survivors := by
  ext a
  simp only [layerSelectionAtomsThinIoc, Finset.mem_filter,
    and_iff_left_iff_imp]
  intro _
  exact ⟨Or.inl (by decide : (0:ℕ) < 2), Or.inr ⟨rfl, Nat.le_refl _⟩⟩

/-- `M~_(zD:zU)` is the whole survivor set here. -/
theorem refLimitIoo_eq :
    refLimitRf.atomsThinIoo refLimitZeta0 refLimitZeta3 =
      refLimitRf.survivors := by
  ext a
  simp only [LayerData.Refinement.atomsThinIoo, Finset.mem_filter,
    and_iff_left_iff_imp]
  intro _
  exact ⟨Or.inl (by decide : (0:ℕ) < 2), Or.inl (by decide : (2:ℕ) < 3)⟩

/-- The field `remark105Survivors` is false here. -/
theorem refLimitFailSurvivors :
    ¬ refLimitCX.b1213Remark105 refLimitRf.survivors :=
  refLimitRemark105Survivors_false

/-- The field `remark105AboveU` is false here, at `zU = (0,0)`. -/
theorem refLimitFailAboveU :
    ¬ refLimitCX.b1213Remark105
      (refLimitRf.atomsThinIoi refLimitZeta0) := by
  rw [refLimitIoi_eq]; exact refLimitRemark105Survivors_false

/-- The field `remark105AboveD` is false here when `zD` is absent. -/
theorem refLimitFailAboveD_none :
    ¬ refLimitCX.b1213Remark105
      (layerSelectionAboveZetaD refLimitRf none) :=
  refLimitRemark105Survivors_false

/-- The field `remark105AboveD` is false here when `zD` is present. -/
theorem refLimitFailAboveD_some :
    ¬ refLimitCX.b1213Remark105
      (layerSelectionAboveZetaD refLimitRf (some refLimitZeta0)) := by
  show ¬ refLimitCX.b1213Remark105 (refLimitRf.atomsThinIoi refLimitZeta0)
  exact refLimitFailAboveU

/-- The field `remark105Closed` is false here when `zD` is absent. -/
theorem refLimitFailClosed_none :
    ¬ refLimitCX.b1213Remark105
      (layerSelectionClosedBelow refLimitRf none refLimitZeta2) := by
  show ¬ refLimitCX.b1213Remark105
    (layerSelectionAtomsThinIic refLimitRf refLimitZeta2)
  rw [refLimitIic_eq]; exact refLimitRemark105Survivors_false

/-- The field `remark105Closed` is false here when `zD` is present. -/
theorem refLimitFailClosed_some :
    ¬ refLimitCX.b1213Remark105 (layerSelectionClosedBelow refLimitRf
      (some refLimitZeta0) refLimitZeta2) := by
  show ¬ refLimitCX.b1213Remark105
    (refLimitRf.atomsThinIcc refLimitZeta0 refLimitZeta2)
  rw [refLimitIcc_eq]; exact refLimitRemark105Survivors_false

/-- The field `remark105HalfOpen` is false here when `zD` is absent. -/
theorem refLimitFailHalfOpen_none :
    ¬ refLimitCX.b1213Remark105
      (layerSelectionHalfOpenBelow refLimitRf none refLimitZeta2) := by
  show ¬ refLimitCX.b1213Remark105
    (layerSelectionAtomsThinIic refLimitRf refLimitZeta2)
  rw [refLimitIic_eq]; exact refLimitRemark105Survivors_false

/-- The field `remark105HalfOpen` is false here when `zD` is present. -/
theorem refLimitFailHalfOpen_some :
    ¬ refLimitCX.b1213Remark105 (layerSelectionHalfOpenBelow refLimitRf
      (some refLimitZeta0) refLimitZeta2) := by
  show ¬ refLimitCX.b1213Remark105
    (layerSelectionAtomsThinIoc refLimitRf refLimitZeta0 refLimitZeta2)
  rw [refLimitIoc_eq]; exact refLimitRemark105Survivors_false

/-- The field `remark105Middle` is false here when `zD` is absent. -/
theorem refLimitFailMiddle_none :
    ¬ refLimitCX.b1213Remark105
      (layerSelectionMiddle refLimitRf none refLimitZeta3) := by
  show ¬ refLimitCX.b1213Remark105 (refLimitRf.atomsThinIio refLimitZeta3)
  rw [refLimitIio_eq]; exact refLimitRemark105Survivors_false

/-- The field `remark105Middle` is false here when `zD` is present. -/
theorem refLimitFailMiddle_some :
    ¬ refLimitCX.b1213Remark105 (layerSelectionMiddle refLimitRf
      (some refLimitZeta0) refLimitZeta3) := by
  show ¬ refLimitCX.b1213Remark105
    (refLimitRf.atomsThinIoo refLimitZeta0 refLimitZeta3)
  rw [refLimitIoo_eq]; exact refLimitRemark105Survivors_false

/-- **The same failure for `RawIncidence.c1215Remark105`.**  Every use of
that predicate in `Boltzmann/Molecule/Cutting/Prop1215Counting.lean` and
`Boltzmann/Molecule/Cutting/Prop1215ThreeC.lean` is at a closed thin layer
interval `Rf.atomsThinIcc zeta zetaZero` of the survivors, and over this
molecule that interval is the survivor set, on which the two C-atoms of one
particle line are not connected. -/
theorem refLimitC1215Remark105Icc_false :
    ¬ refLimitCX.c1215Remark105
      (refLimitRf.atomsThinIcc refLimitZeta0 refLimitZeta2) := by
  rw [refLimitIcc_eq]
  intro h
  have hsame := h refLimitLine0 ⟨refLimitNa, refLimitNaMem⟩
    ⟨refLimitNpa, refLimitNpaMem⟩ refLimitOnLineNa refLimitOnLineNpa
  have := congrArg Subtype.val (refLimitNotSame refLimitHnoSurv hsame)
  exact absurd this (by decide)

/-! ## The UNREFINED layer keeps Remark 10.5(i)

`refLimitData.atomsAt refLimitLayer2` still contains the deleted O-atom, so
the two C-atoms are in ONE component of it and the assumption holds there.
This is why the field `remark105AtomsAt` is not affected: `LayerData.atomsAt`
filters `M.atomFinset` by the atom's layer and never mentions deletion. -/

/-- The physical layer `2` contains every atom. -/
theorem refLimitAtomsAt_eq : refLimitData.atomsAt refLimitLayer2 =
    (Finset.univ : Finset refLimitCX.Atom) := by
  ext a
  simp only [Finset.mem_univ, iff_true, LayerData.atomsAt, Finset.mem_filter]
  exact ⟨refLimitCX.mem_atomFinset a, rfl⟩

/-- The O-atom is in the unrefined layer. -/
theorem refLimitMaMemAt : refLimitMa ∈ refLimitData.atomsAt refLimitLayer2 := by
  rw [refLimitAtomsAt_eq]; exact Finset.mem_univ _

/-- Every atom of the unrefined layer is bond connected to the O-atom. -/
theorem refLimitConnToM
    (z : refLimitCX.AtomIn (refLimitData.atomsAt refLimitLayer2)) :
    refLimitCX.SameBondComponentWithin
      (refLimitData.atomsAt refLimitLayer2) z ⟨refLimitMa, refLimitMaMemAt⟩ := by
  obtain ⟨z, hz⟩ := z
  have hcases : ∀ w : refLimitCX.Atom,
      w = refLimitNa ∨ w = refLimitMa ∨ w = refLimitNpa := by decide
  rcases hcases z with rfl | rfl | rfl
  · exact Relation.EqvGen.rel _ _ refLimitBond_n_m
  · exact Relation.EqvGen.refl _
  · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ refLimitBond_m_np)

/-- **`remark105AtomsAt` is NOT affected.**  The unrefined layer `M_l'` has
exactly one bond component, so Remark 10.5(i) HOLDS for it -- on the very
molecule that refutes the six survivors-based fields. -/
theorem refLimitRemark105AtomsAt_true :
    refLimitCX.b1213Remark105 (refLimitData.atomsAt refLimitLayer2) := by
  intro _ c d
  refine Quotient.inductionOn₂ c d ?_
  intro a b _ _
  exact Quotient.sound (Relation.EqvGen.trans _ _ _ (refLimitConnToM a)
    (Relation.EqvGen.symm _ _ (refLimitConnToM b)))

/-! ## The consequence for `b1213Hypotheses` -/

/-- **`b1213Hypotheses` is uninhabitable over this counterexample.**  No layer
selection over this molecule, this layer data and this refinement can satisfy
it, for any `gamma`, any `LayerSelectionConstants` and any `Definition1212`,
because the selection-independent field `remark105Survivors` is false --
even though the refinement itself satisfies `Rf.WellFormed` for every
`gamma`, by `refLimitRfWF`. -/
theorem refLimitHypotheses_false (gamma : ℕ) (K : LayerSelectionConstants)
    (sel : Definition1212 refLimitData refLimitBondOrient refLimitRf gamma K) :
    ¬ refLimitCX.b1213Hypotheses sel :=
  fun h => refLimitRemark105Survivors_false h.remark105Survivors

/-! ## THE OTHER HALF: the assumption is RESTRICTIVE, not vacuous

The same molecule with the EMPTY deletion set carries a well-formed
refinement whose survivors satisfy Remark 10.5(i).  So the six exposed fields
are satisfiable and the theorems that take `b1213Hypotheses` are not proved
over an empty hypothesis; what those fields exclude is exactly the
refinements that delete an interior O-atom of a particle line. -/

/-- The trivial refinement of the same layer data: nothing deleted. -/
def refLimitRf0 : refLimitData.Refinement where
  deleted := ∅
  index _ := 0

/-- With nothing deleted, every atom survives. -/
theorem refLimitSurv0 :
    refLimitRf0.survivors = (Finset.univ : Finset refLimitCX.Atom) := by
  ext a
  simp only [Finset.mem_univ, iff_true, LayerData.Refinement.mem_survivors]
  exact Finset.notMem_empty a

/-- In any atom set containing all three atoms, everything is bond
connected. -/
theorem refLimitConnOfAll {A : Finset refLimitCX.Atom}
    (hA : ∀ b : refLimitCX.Atom, b ∈ A) (x y : refLimitCX.AtomIn A) :
    refLimitCX.SameBondComponentWithin A x y := by
  have key : ∀ z : refLimitCX.AtomIn A,
      refLimitCX.SameBondComponentWithin A z ⟨refLimitMa, hA refLimitMa⟩ := by
    rintro ⟨z, _⟩
    have hcases : ∀ w : refLimitCX.Atom,
        w = refLimitNa ∨ w = refLimitMa ∨ w = refLimitNpa := by decide
    rcases hcases z with rfl | rfl | rfl
    · exact Relation.EqvGen.rel _ _ refLimitBond_n_m
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.symm _ _
        (Relation.EqvGen.rel _ _ refLimitBond_m_np)
  exact Relation.EqvGen.trans _ _ _ (key x) (Relation.EqvGen.symm _ _ (key y))

/-- Everything is bond connected inside the full atom set. -/
theorem refLimitConnUniv
    (x y : refLimitCX.AtomIn (Finset.univ : Finset refLimitCX.Atom)) :
    refLimitCX.SameBondComponentWithin Finset.univ x y :=
  refLimitConnOfAll (fun b => Finset.mem_univ b) x y

/-- Both bonds lie within the full atom set. -/
theorem refLimitBondsWithinUniv :
    refLimitCX.bondsWithin refLimitBondOrient
      (Finset.univ : Finset refLimitCX.Atom) = Finset.univ := by
  ext bond
  simp [refLimitCX.mem_bondsWithin]

/-- `refLimitCX` has exactly two bonds. -/
theorem refLimitCardBondEdge : Fintype.card refLimitCX.BondEdge = 2 := by
  decide

/-- The full atom set is one bond component. -/
theorem refLimitCompUniv :
    refLimitCX.bondComponentNumber
      (Finset.univ : Finset refLimitCX.Atom) = 1 := by
  rw [refLimitCX.b1213BondComponentNumber_eq]
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨?_⟩, ⟨refLimitCX.atomBondComponent Finset.univ
    ⟨refLimitMa, Finset.mem_univ _⟩⟩⟩
  intro c d
  refine Quotient.inductionOn₂ c d ?_
  intro a b
  exact Quotient.sound (refLimitConnUniv a b)

/-- The full atom set is a forest: three atoms, two bonds, one component. -/
theorem refLimitForestUniv :
    refLimitCX.IsForestIn refLimitBondOrient
      (Finset.univ : Finset refLimitCX.Atom) := by
  unfold RawIncidence.IsForestIn RawIncidence.recollisionNumber
    RawIncidence.bondNumberWithin
  rw [refLimitBondsWithinUniv, refLimitCompUniv, Finset.card_univ,
    Finset.card_univ, refLimitCardBondEdge]
  have hatoms : Fintype.card refLimitCX.Atom = 3 := by decide
  rw [hatoms]
  omega

/-- **The printed process would delete nothing here.**  The original layer of
this molecule has recollision number zero -- it is the whole atom set, which
`refLimitForestUniv` shows is a forest -- so it carries no cyclic cluster.
Printed Definition 12.8(1), page 137, deletes O-atoms only "as long as each
deletion disconnects two cyclic clusters", so in this molecule it deletes
none, and `refLimitRf` below is a refinement admitted by
`Refinement.WellFormed` that lies outside the printed process entirely.

This is the module carrying in Lean the reason its counterexample is not
print-legal, rather than leaving that to prose. -/
theorem refLimitRecollisionZero :
    refLimitCX.recollisionNumber refLimitBondOrient
      (refLimitData.atomsAt refLimitLayer2) = 0 := by
  rw [refLimitAtomsAt_eq]
  exact refLimitForestUniv

/-- The empty atom set is a forest. -/
theorem refLimitForestEmpty :
    refLimitCX.IsForestIn refLimitBondOrient (∅ : Finset refLimitCX.Atom) :=
  refLimitForestOfNoBond (fun x _ hx _ => absurd hx (Finset.notMem_empty x))

/-- A nonempty surviving layer of the trivial refinement holds every atom. -/
theorem refLimitSurvivingLayer0Mem (layer : AtomLayer refLimitData.bounds)
    (a : refLimitCX.Atom) (ha : a ∈ refLimitRf0.survivingLayer layer)
    (b : refLimitCX.Atom) : b ∈ refLimitRf0.survivingLayer layer := by
  have hL : layer = refLimitLayer2 :=
    ((refLimitRf0.mem_survivingLayer layer a).mp ha).2.symm
  subst hL
  exact (refLimitRf0.mem_survivingLayer refLimitLayer2 b).mpr
    ⟨Finset.notMem_empty b, rfl⟩

/-- Each thin layer of the trivial refinement is either everything or
nothing. -/
theorem refLimitAtomsAtThin0 (zeta : ThinLayer refLimitData.bounds) :
    refLimitRf0.atomsAtThin zeta = (Finset.univ : Finset refLimitCX.Atom) ∨
      refLimitRf0.atomsAtThin zeta = (∅ : Finset refLimitCX.Atom) := by
  by_cases h : zeta = ThinLayer.mk refLimitLayer2 0
  · left
    subst h
    ext b
    simp only [Finset.mem_univ, iff_true, refLimitRf0.mem_atomsAtThin]
    exact ⟨Finset.notMem_empty b, rfl⟩
  · right
    ext b
    simp only [Finset.notMem_empty, iff_false, refLimitRf0.mem_atomsAtThin,
      not_and]
    intro _ hb
    exact h hb.symm

/-- **The empty deletion carries a well-formed refinement**, for every
`gamma`: every clause of Definition 12.8 that this development states holds
for `refLimitRf0` over the same molecule and the same layer data. -/
theorem refLimitRf0WF (gamma : ℕ) :
    refLimitRf0.WellFormed refLimitBondOrient gamma where
  deleted_isOverlap := by decide
  index_le := fun _ => Nat.zero_le _
  index_eq_zero_iff := by
    intro layer a ha
    refine iff_of_true rfl ?_
    have hall : ∀ b : refLimitCX.Atom, b ∈ refLimitRf0.survivingLayer layer :=
      refLimitSurvivingLayer0Mem layer a ha
    have hcomp : refLimitCX.componentOfAtomIn
        (refLimitRf0.survivingLayer layer) ⟨a, ha⟩ =
          (Finset.univ : Finset refLimitCX.Atom) := by
      rw [Finset.eq_univ_iff_forall]
      intro b
      rw [refLimitCX.mem_componentOfAtomIn]
      exact ⟨hall b, refLimitConnOfAll hall _ _⟩
    rw [hcomp]
    exact (refLimitCX.isForestIn_iff_not_isCyclic refLimitBondOrient _).mp
      refLimitForestUniv
  forest := by
    intro zeta
    rcases refLimitAtomsAtThin0 zeta with h | h
    · rw [h]; exact refLimitForestUniv
    · rw [h]; exact refLimitForestEmpty
  parent_index_le := fun _ _ _ _ _ _ => Nat.le_refl 0

/-- **THE OTHER HALF.**  Remark 10.5(i) HOLDS for the survivors of the
well-formed refinement `refLimitRf0`.  Together with `refLimitRf0WF` this is
what makes the limitation a NARROWING and not a vacuity: the six
survivors-based fields of `RawIncidence.b1213Hypotheses` are satisfiable over
a well-formed refinement, so the theorems that take that record are not
proved over an empty hypothesis. -/
theorem refLimitRemark105Rf0_true :
    refLimitCX.b1213Remark105 refLimitRf0.survivors := by
  rw [refLimitSurv0, ← refLimitAtomsAt_eq]
  exact refLimitRemark105AtomsAt_true

end Boltzmann.Molecule
