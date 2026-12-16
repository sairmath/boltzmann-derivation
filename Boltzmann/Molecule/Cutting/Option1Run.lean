module

public import Boltzmann.Molecule.Cutting.UDMolecule
public import Boltzmann.Molecule.Cutting.ForestUnion
public import Boltzmann.Molecule.Cutting.MonoDown
public import Boltzmann.Molecule.Cutting.Definition128

/-!
# Definition 12.14 run as a cutting execution

Locked source: arXiv:2408.07818v3 (Deng-Hani-Ma), printed pages 145-148.

## Definition 12.14, Option 1, printed page 145, verbatim

> "Option 1.  We perform the following cutting operations (note that if
> `zetaD` is absent, then the steps here involving `M~_{zetaD}` and
> `M~_{<zetaD}` will be skipped); see Figure 52.
>    (i) We cut `M~_{[zetaD:zetaU]}` as free, then cut `M~_{>zetaU}` as free
>        from `M~_{>zetaU} u M~_{<zetaD}` and cut it into elementary molecules
>        using UP, then cut `M~_{<zetaD}` into elementary molecules using
>        DOWN.
>   (ii) We cut as free all the components of `M~_{(zetaD:zetaU)}` (or
>        `M~_{<zetaU}` if `zetaD` is absent) not in `Y`, and cut each of them
>        into elementary molecules using UP.  If any atom in `M~_{zetaU}` or
>        `M~_{zetaD}` becomes deg 2 then we cut it as free, and repeat until
>        there is no deg 2 atom in `M~_{zetaU}` and `M~_{zetaD}`.
>  (iii) We cut as free all components of `M~_{zetaD}` that are not connected
>        to `M~_{zetaU} u Y` by a bond, and cut each of them into elementary
>        molecules using DOWN.
>  After the cutting sequence in Option 1, define the remaining molecule to be
>  `M_UD` (or `M_U` if `zetaD` is absent); it contains parts of `M~_{zetaU}`,
>  `M~_{zetaD}` and `Y` and will be studied in Section 13."

## Definition 12.14, Option 2, printed page 145, verbatim

> "Option 2.  This cutting sequence applies only to the case where `zetaD`
> exists, and cuts `M` completely into elementary molecules.  We perform the
> following cutting operations, see Figure 53.
>    (i) With `V` defined as above, we cut
>        `M~_{zetaU} u M~_{(zetaD:zetaU)} u V` as free, then cut `M~_{>zetaU}`
>        as free from `M~_{<zetaD} u M~_{>zetaU} u (M~_{zetaD}\V)` and cut it
>        into elementary molecules using UP, then cut
>        `M~_{<zetaD} u (M~_{zetaD}\V)` into elementary molecules using DOWN.
>   (ii) If a component of `V` has only one bond connecting to
>        `M~_{zetaU} u M~_{(zetaD:zetaU)}`, then cut it as fixed, otherwise cut
>        it as free.  Then cut each component into elementary molecules using
>        DOWN, and then cut `M~_{zetaU} u M~_{(zetaD:zetaU)}` into elementary
>        molecules using UP."

## Proposition 12.15(3) and (3a), printed page 147, verbatim

> "(3) If `zetaD` exists, then after Option 1, the molecule `M_UD` consists of
>      parts of `M~_{zetaU}`, parts of `M~_{zetaD}`, and `Y`.  Define `M_U` to
>      be the union of `M~_{zetaU}` and `Y`, and all the components in
>      `M~_{zetaD}` that are full (after Option 1) and have exactly one bond
>      connecting to `M~_{zetaU} u Y`.  Let also `M_D := M_UD\M_U` (which is a
>      subset of `M~_{zetaD}`).  Then we have the following properties for
>      `M_U` and `M_D`:
>       (a) Each of `M_U` and `M_D` is a forest and has no deg 2 atoms.  No
>           atom in `M_D` is a parent of any atom in `M_U`, and `M_U` (resp.
>           `M_D`) has no C-top (resp. C-bottom) fixed end."

## The printed proof of (3a) and (3b), pages 147-148, verbatim

> "First, each of `M~_{zetaU}` and `M~_{zetaD}` is a forest and does not have
> deg 2 atoms, by layer refining and the operations of cutting deg 2 atoms in
> Option 1 (ii).  Moreover `M~_{zetaU}` (resp. `M~_{zetaD}`) does not have any
> C-top (resp. C-bottom) fixed end, because cutting as free any deg 2 atom in
> `M~_{zetaU}` (resp. `M~_{zetaD}`) does not generate any C-top (resp.
> C-bottom) fixed end in `M~_{zetaU}` (resp. `M~_{zetaD}`) if there is none
> initially (of course, cutting any atom in `M~_{(zetaD:zetaU)}` also does not
> create any C-top fixed end in `M~_{zetaU}` or C-bottom fixed end in
> `M~_{zetaD}`).  The fact that no atom in `M~_{zetaD}` can be parent of any
> atom in `M~_{zetaU}` is also clear from properties of the thin layers.
>   All the above properties are also preserved after adding `Y` to
> `M~_{zetaU}`, and adding to `M~_{zetaU} u Y` a full component in
> `M~_{zetaD}` that has only one bond connecting to `M~_{zetaU} u Y`.  For
> example, the forest property is preserved because each component of `Y` is a
> tree, and each component of `M~_{zetaD}` is also a tree, and each component
> of `Y` has exactly one bond connecting to `M~_{zetaU}`; the other properties
> are easy to prove, where we also note that `Y` has no fixed end, because
> cutting any atom in `M~_{(zetaD:zetaU)}\Y`, or any subsequent deg 2 atom in
> `M_U` or `M_D`, does not create a fixed end in `Y`. ...
>   Next, each component in `M_D` must have at least one bond connecting to
> `M_U` (otherwise it would have been cut in Option 1 (iii)), and it must
> either have 2 bonds connecting to `M_U`, or contain a deg 3 atom (otherwise
> it would have been included in `M_U` by the definition of `M_U`)."

## What this file contains

`UDMolecule.lean` records the cutting sequences of Definition 12.14 by the
atom sets each numbered step removes, and takes the deg-2 sweep of Option
1(ii) as an abstract parameter.  Here both options are run instead.

*The execution.*  `Opt1Step` is a legal-step relation on the configuration
`Opt1State`, whose stages are the numbered steps of Option 1 in the printed
order.  Each step cuts one named set as free and, where the print says so,
carries an execution of UP (`UpReaches`) or of DOWN (`DownReaches`) that cuts
that set into elementary molecules.  The sweep "If any atom in `M~_{zetaU}` or
`M~_{zetaD}` becomes deg 2 then we cut it as free, and repeat until there is
no deg 2 atom" is the pair of constructors `Opt1Step.sweepCut` and
`Opt1Step.sweepStop`: a genuine loop, whose termination is part of the
termination of the whole execution.  `opt1Measure` is strictly decreased by
every legal step (`Opt1Step.opt1Measure_lt`), every non-final configuration
has a legal step (`opt1_exists_step`), and
`opt1_exists_terminal_run_initial` produces an actual finite execution of
Option 1 from the whole refined molecule.  `Opt1OptionTwoStep` does the same
for Option 2, including its clause "If a component of `V` has only one bond
connecting to `M~_{zetaU} u M~_{(zetaD:zetaU)}`, then cut it as fixed,
otherwise cut it as free", and `opt1OptionTwo_exists_complete_run` runs it to
the end, where nothing of the molecule is left.

*The sweep runs on the whole surviving molecule.*  At the point where Option
1(ii) reaches its sweep, what survives is contained in
`M~_{zetaU} u M~_{zetaD} u Y` (`opt1_remaining_subset_band`), so the printed
"any atom in `M~_{zetaU}` or `M~_{zetaD}`" and "any atom of the surviving
molecule" differ exactly by the atoms of `Y`; Proposition 12.15(3a) asserts
that `M_U`, which contains `Y`, has no deg 2 atom, so the sweep is run on the
whole surviving molecule.  For the same reason the sweep is run once more
after step (iii): step (iii) cuts atoms of `M~_{zetaD}` and so can lower
degrees in what remains of `M~_{zetaD}`.

*What Option 1 leaves behind.*  `opt1_terminal_remaining_eq` is the first
sentence of Proposition 12.15(3): the molecule `M_UD` left by the execution is
exactly the union of the surviving parts of `M~_{zetaU}`, `M~_{zetaD}` and
`Y`.

*Proposition 12.15(3a).*  `opt1UDMolecule` builds the `UDMolecule` of
`UDMolecule.lean` on the sets `M_U` and `M_D` that Proposition 12.15(3)
defines from the state the execution leaves: every structural clause of (3a)
is discharged, the no-deg-2 clauses from the terminating sweep, the two
fixed-end clauses from the printed preservation argument, the parenthood
clause from the thin-layer order, and the forest clauses through the printed
one-bond condition and `forestUnion_isForestIn` of `ForestUnion.lean`.

*The printed sentence "`Y` has no fixed end".*  Printed page 148 asserts more
than the two C-clauses of (3a): not only that `Y` has no C-top and no C-bottom
fixed end, but that it has no fixed end at all, hence none at the ports of its
O-atoms either.  In this project Definition 8.3(2b) puts a fixed end on the
bottom port of an O-atom whose maximal ov-segment a cut breaks, so the half
the two C-clauses leave open is a bottom port of an O-atom of `Y`, and the
threat to it is the deg-2 sweep, which legitimately cuts atoms of
`M~_{zetaU}` and of `M~_{zetaD}` where Remark 8.7 protects only C-atoms.  The
full printed claim is nevertheless TRUE in this model, and
`yfe_segment_subset_ycomp` is the reason: at an O-atom a bottom port and its
serial partner carry edges of ONE maximal ov-segment, so that segment is at
the same time the segment at a bottom port of `Y u V` and the segment at a top
port of `Y u M~_{zetaU}`; the two segment clauses of `Opt1Geometry`, the very
ones the C-clauses already use and no new hypothesis, trap it in the
intersection of the two zones, and that intersection is `Y` because `zetaD`
and `zetaU` are different thin layers.  A surviving atom of `Y` that carries
no fixed end has degree four (`yfe_degreeIn_four`), so the sweep never reaches
one, that segment is never broken, and no fixed end ever appears in `Y`:
`yfe_step_noFixedEndIn` and `yfe_noFixedEndIn_of_reaches`.  The same degree
count shows that `Y` is never cut at all, `yfe_ycomp_subset_of_reaches`, which
is the printed "`M_UD` consists of parts of `M~_{zetaU}`, parts of
`M~_{zetaD}`, and `Y`" with no "parts of" in front of `Y`.
`yfe_exists_terminal_state_of_isFull` runs Option 1 from a full molecule and
obtains both conclusions with no fixed-end input at all: on a full molecule
the printed proviso "if there is none initially" is itself a theorem, since
every maximal ov-segment at a port of either zone stays inside that zone and
the refinement kept every atom of both (`yfe_noCTopFixedEndIn_start`,
`yfe_noCBottomFixedEndIn_start`, `yfe_noFixedEndIn_start`).

Footnote 15 of printed page 148, "each component of `Y` has exactly one bond
connecting to `M~_{zetaU}`", is NOT used for this.  It speaks of bonds and of
components, whereas what the argument needs is a statement about maximal
ov-segments, and the serial passage through an O-atom already supplies that.
The footnote stays what it is below: an input to the forest clause, recorded
in the gap list.

Nor does the result depend on the canonical choice `Cut.lean` makes for
Definition 8.3(2b), which of the two serial ports of an interior O-atom
carries the fixed end of the simple pair.  That choice decides which port of
an O-atom of `Y` the two C-clauses leave open, but the maximal ov-segment the
argument traps inside `Y` is one and the same for both ports of the pair, so
the opposite convention is settled by the same lemma with the two zones
exchanged.

*Proposition 12.15(3b), second sentence.*  `opt1_downSet_bond_to_upTarget` is
"each component in `M_D` must have at least one bond connecting to `M_U`
(otherwise it would have been cut in Option 1 (iii))" and
`opt1_downComponent_alternative` is "it must either have 2 bonds connecting to
`M_U`, or contain a deg 3 atom (otherwise it would have been included in `M_U`
by the definition of `M_U`)".  Both are bookkeeping about the execution above.

*The inputs.*  `Opt1Geometry` collects the facts about the thin layers, about
`Y` and about the maximal ov-segments that the printed proof appeals to
("clear from properties of the thin layers"); they are properties of the
molecule before Option 1 runs, never of the molecule it leaves.  The forest
inputs are read the same way: "each of `M~_{zetaU}` and `M~_{zetaD}` is a
forest ... by layer refining" and "each component of `Y` is a tree" are
hypotheses about the molecule before the run, and what the run leaves of them
is again a forest because a subset of a forest is a forest
(`opt1_isForestIn_of_subset`, from the circuit-rank monotonicity
`def128_recollisionNumber_subset_le` of Remark 3.14).

The printed one-bond inputs, "each component of `Y` has exactly one bond
connecting to `M~_{zetaU}`" (footnote 15 of printed page 148) and "a full
component in `M~_{zetaD}` that has only one bond connecting to
`M~_{zetaU} u Y`", enter as the structural predicate
`ForestUnionUniqueAttachment` of `ForestUnion.lean`: each component of the
attached part carries at most one bond joining it to the part it is attached
to.  `forestUnion_isForestIn` proves the printed implication from that
the structural condition to the forest property, so the forest clause of
12.15(3a) is derived here and not assumed in numeric costume.

## Gaps

* The two one-bond inputs are hypotheses, not theorems.  Footnote 15 of
  printed page 148 derives the first of them from "each component of `Y`
  contains an atom in a particle line in `S`" and Proposition 10.4(5);
  neither that footnote nor Proposition 12.13's definition of `Y` is
  formalized here.
* `ForestUnionUniqueAttachment` says "at most one joining bond per component
  of the attached part", whereas the print says "exactly one bond".  The
  existence half is not used by the forest argument and is not expressed.
* The second one-bond input is not derived from the definition of the added
  components, although Proposition 12.15(3) builds those from a bond count:
  `udFullOneBondPart` counts the bonds of the CUT state, one per component
  (`udIntactBondsBetween`), while the circuit rank behind `IsForestIn` counts
  the bonds of the uncut molecule (`bondsWithin`), of which there can be
  more.  Bridging the two needs the fact that no bond between `M~_{zetaD}`
  and `M~_{zetaU} u Y` is broken by Option 1, which is not proved here.
* The print says "each component of `Y` is a tree" and "each component of
  `M~_{zetaD}` is also a tree"; both enter here as `IsForestIn` of the whole
  set, the vanishing of Definition 3.13's circuit rank.  The direction the
  proofs below use, that a union of components of such a set is again one, is
  `opt1_isForestIn_of_componentClosed`; the per-component reading itself is
  not separately formalized.
* "Each of `M~_{zetaU}` and `M~_{zetaD}` is a forest ... by layer refining"
  is the forest half of Proposition 12.9(3)-(4), which
  `Refinement.WellFormed.forest` of `RefinedLayers.lean` assumes rather than
  proves; "each component of `Y` is a tree" is likewise a hypothesis here,
  taken from Proposition 12.13.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

/-! ## The stages of Option 1 -/

/-- The numbered steps of Definition 12.14, Option 1, as the stages of a
cutting execution.  `detachBand` is the first clause of (i), which separates
`M~_{[zetaD:zetaU]}` from the rest and removes nothing from it; `cutAbove` and
`cutBelow` are its remaining two clauses; `cutOutside` is the first clause of
(ii) and `sweep` its deg-2 loop; `cutIsolated` is (iii) and `closingSweep` the
deg-2 loop re-run after it. -/
inductive Opt1Stage
  /-- (i), first clause: cut `M~_{[zetaD:zetaU]}` as free. -/
  | detachBand
  /-- (i), second clause: cut `M~_{>zetaU}` as free and then with UP. -/
  | cutAbove
  /-- (i), third clause: cut `M~_{<zetaD}` into elementary molecules with
  DOWN. -/
  | cutBelow
  /-- (ii), first clause: cut the components of `M~_{(zetaD:zetaU)}` not in
  `Y` as free and then with UP. -/
  | cutOutside
  /-- (ii), second clause: the deg-2 loop. -/
  | sweep
  /-- (iii): cut the components of `M~_{zetaD}` not joined to
  `M~_{zetaU} u Y` as free and then with DOWN. -/
  | cutIsolated
  /-- The deg-2 loop re-run after (iii). -/
  | closingSweep
  /-- The whole cutting sequence of Option 1 has been performed. -/
  | finished
  deriving DecidableEq

/-- The stage part of the termination measure of Option 1: later stages get
smaller weights, so every stage change strictly decreases it. -/
def opt1StageWeight : Opt1Stage → ℕ
  | .detachBand => 8
  | .cutAbove => 7
  | .cutBelow => 6
  | .cutOutside => 5
  | .sweep => 4
  | .cutIsolated => 3
  | .closingSweep => 2
  | .finished => 0

/-- Every stage weight is at most eight. -/
theorem opt1StageWeight_le (s : Opt1Stage) : opt1StageWeight s ≤ 8 := by
  cases s <;> simp [opt1StageWeight]

namespace RawIncidence

variable {M : RawIncidence}

/-! ## The data that Definition 12.14 is run on -/

/-- The data that Definition 12.12, Proposition 12.13 and Definition 12.14
select before any cutting takes place: the bond orientation, the layering, the
refinement of Definition 12.8, the two thin layers `zetaD < zetaU`, and the
set `Y` of Proposition 12.13. -/
structure Opt1Setup (M : RawIncidence) where
  /-- The bond orientation certificate of Definition 3.1(1c). -/
  hbond : M.BondOrientationWellFormed
  /-- The layering of Definition 3.1(5). -/
  layers : LayerData M
  /-- The refinement into thin layers of Definition 12.8. -/
  refinement : layers.Refinement
  /-- The lower thin layer `zetaD` of Definition 12.12(3). -/
  zetaD : ThinLayer layers.bounds
  /-- The upper thin layer `zetaU` of Definition 12.12(2). -/
  zetaU : ThinLayer layers.bounds
  /-- The set `Y` of Proposition 12.13. -/
  Ycomp : Finset M.Atom

namespace Opt1Setup

/-- The atoms of `M~_{>zetaU}`, cut in Option 1(i). -/
def above (C : M.Opt1Setup) : Finset M.Atom :=
  C.refinement.atomsThinIoi C.zetaU

/-- The atoms of `M~_{<zetaD}`, cut in Option 1(i). -/
def below (C : M.Opt1Setup) : Finset M.Atom :=
  C.refinement.atomsThinIio C.zetaD

/-- The atoms of the components of `M~_{(zetaD:zetaU)}` that are not in `Y`,
cut in Option 1(ii). -/
def outside (C : M.Opt1Setup) : Finset M.Atom :=
  C.refinement.atomsThinIoo C.zetaD C.zetaU \ C.Ycomp

/-- The set `V` of Definition 12.14: the union of the components of
`M~_{zetaD}` that are connected to `M~_{zetaU} u Y` by a bond. -/
noncomputable def bandV (C : M.Opt1Setup) : Finset M.Atom :=
  M.definition1214LayerV C.hbond C.refinement C.zetaD C.zetaU C.Ycomp

/-- The atoms of the components of `M~_{zetaD}` that are not connected to
`M~_{zetaU} u Y` by a bond, cut in Option 1(iii). -/
noncomputable def isolated (C : M.Opt1Setup) : Finset M.Atom :=
  C.refinement.atomsAtThin C.zetaD \ C.bandV

/-- The atoms `M~_{zetaU} u M~_{zetaD} u Y` that Option 1 can leave behind. -/
def band (C : M.Opt1Setup) : Finset M.Atom :=
  C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsAtThin C.zetaD ∪
    C.Ycomp

/-- The atoms `Y u M~_{zetaU}` that carry the C-top fixed end clause of
Proposition 12.15(3a). -/
def upZone (C : M.Opt1Setup) : Finset M.Atom :=
  C.Ycomp ∪ C.refinement.atomsAtThin C.zetaU

/-- The atoms `Y u V` that carry the C-bottom fixed end clause of Proposition
12.15(3a). -/
noncomputable def downZone (C : M.Opt1Setup) : Finset M.Atom :=
  C.Ycomp ∪ C.bandV

end Opt1Setup

/-! ## The inputs of the printed proof -/

/-- The facts about the thin layers, about `Y` and about the maximal
ov-segments that the printed proof of Proposition 12.15(3a) appeals to.  Each
is a property of the refined molecule BEFORE Option 1 is run.

The two segment clauses are the formal content of the printed parenthesis "of
course, cutting any atom in `M~_{(zetaD:zetaU)}` also does not create any
C-top fixed end in `M~_{zetaU}` or C-bottom fixed end in `M~_{zetaD}`": by
Definition 8.3(2b) a cut creates a new end at a port only by breaking that
port's maximal ov-segment, so what the parenthesis asserts is that those
segments do not reach the atoms being cut. -/
structure Opt1Geometry (M : RawIncidence) (C : M.Opt1Setup) : Prop where
  /-- Definition 12.12 selects `zetaD` strictly below `zetaU`. -/
  zeta_lt : C.zetaD.Lt C.zetaU
  /-- Proposition 12.13: `Y` is a union of components of
  `M~_{(zetaD:zetaU)}`. -/
  ycomp_subset : C.Ycomp ⊆ C.refinement.atomsThinIoo C.zetaD C.zetaU
  /-- A maximal ov-segment at a top port of `Y u M~_{zetaU}` stays inside
  `Y u M~_{zetaU}`. -/
  topSegment : ∀ p : M.Port, M.portAtom p ∈ C.upZone →
    M.portSide p = .top → M.segmentAtoms (M.portEdge p) ⊆ C.upZone
  /-- A maximal ov-segment at a bottom port of `Y u V` stays inside
  `Y u V`. -/
  bottomSegment : ∀ p : M.Port, M.portAtom p ∈ C.downZone →
    M.portSide p = .bottom → M.segmentAtoms (M.portEdge p) ⊆ C.downZone
  /-- Definition 12.8 refines Definition 3.1(5c): a child never lies in a
  higher thin layer than its parent. -/
  parentThin : ∀ d u : M.Atom, M.Parent d u →
    (C.refinement.thinLayer u).Le (C.refinement.thinLayer d)

/-! ## Configurations and legal steps of Option 1 -/

/-- A configuration of the cutting sequence of Definition 12.14, Option 1: the
atoms not yet cut, and the stage of the printed sequence that comes next. -/
structure Opt1State (M : RawIncidence) where
  /-- The atoms that have not been cut yet. -/
  remaining : Finset M.Atom
  /-- The numbered step of Option 1 that is performed next. -/
  stage : Opt1Stage

/-- One legal step of Definition 12.14, Option 1, recording the subset it cuts
as free.  `detach`, `sweepStop` and `closingStop` cut nothing: the first is
the separation of `M~_{[zetaD:zetaU]}` from the rest, which removes no atom
from it, and the other two are the exits of the two deg-2 loops.  The three
steps that the print follows by "cut it into elementary molecules using UP"
(resp. "DOWN") carry an execution of UP (resp. of DOWN) of Definition 12.1
that cuts the piece completely. -/
inductive Opt1Step (M : RawIncidence) (C : M.Opt1Setup) :
    Opt1State M → Finset M.Atom → Opt1State M → Prop
  | detach {st : Opt1State M} :
      st.stage = .detachBand →
      Opt1Step M C st ∅ ⟨st.remaining, .cutAbove⟩
  | above {st : Opt1State M} {fin : UpState M} :
      st.stage = .cutAbove →
      M.UpReaches ⟨st.remaining ∩ C.above, ∅, ∅⟩ fin →
      fin.remaining = ∅ →
      Opt1Step M C st (st.remaining ∩ C.above)
        ⟨st.remaining \ C.above, .cutBelow⟩
  | below {st : Opt1State M} {fin : DownState M} :
      st.stage = .cutBelow →
      M.DownReaches ⟨st.remaining ∩ C.below, ∅, ∅⟩ fin →
      fin.remaining = ∅ →
      Opt1Step M C st (st.remaining ∩ C.below)
        ⟨st.remaining \ C.below, .cutOutside⟩
  | outside {st : Opt1State M} {fin : UpState M} :
      st.stage = .cutOutside →
      M.UpReaches ⟨st.remaining ∩ C.outside, ∅, ∅⟩ fin →
      fin.remaining = ∅ →
      Opt1Step M C st (st.remaining ∩ C.outside)
        ⟨st.remaining \ C.outside, .sweep⟩
  | sweepCut {st : Opt1State M} {n : M.Atom} :
      st.stage = .sweep → n ∈ st.remaining →
      M.degreeIn st.remaining n = 2 →
      Opt1Step M C st {n} ⟨st.remaining.erase n, .sweep⟩
  | sweepStop {st : Opt1State M} :
      st.stage = .sweep →
      (∀ n ∈ st.remaining, M.degreeIn st.remaining n ≠ 2) →
      Opt1Step M C st ∅ ⟨st.remaining, .cutIsolated⟩
  | isolated {st : Opt1State M} {fin : DownState M} :
      st.stage = .cutIsolated →
      M.DownReaches ⟨st.remaining ∩ C.isolated, ∅, ∅⟩ fin →
      fin.remaining = ∅ →
      Opt1Step M C st (st.remaining ∩ C.isolated)
        ⟨st.remaining \ C.isolated, .closingSweep⟩
  | closingCut {st : Opt1State M} {n : M.Atom} :
      st.stage = .closingSweep → n ∈ st.remaining →
      M.degreeIn st.remaining n = 2 →
      Opt1Step M C st {n} ⟨st.remaining.erase n, .closingSweep⟩
  | closingStop {st : Opt1State M} :
      st.stage = .closingSweep →
      (∀ n ∈ st.remaining, M.degreeIn st.remaining n ≠ 2) →
      Opt1Step M C st ∅ ⟨st.remaining, .finished⟩

/-- The one-step reachability relation of Definition 12.14, Option 1. -/
def Opt1Next (M : RawIncidence) (C : M.Opt1Setup)
    (st st' : Opt1State M) : Prop :=
  ∃ A : Finset M.Atom, M.Opt1Step C st A st'

/-- Reachability along legal steps of Definition 12.14, Option 1. -/
def Opt1Reaches (M : RawIncidence) (C : M.Opt1Setup) :
    Opt1State M → Opt1State M → Prop :=
  Relation.ReflTransGen (M.Opt1Next C)

/-! ## The termination measure -/

/-- The measure that every legal step of Option 1 strictly decreases.  The
factor nine exceeds every stage weight, so a step that removes an atom
decreases it however the stage changes. -/
def opt1Measure (M : RawIncidence) (st : Opt1State M) : ℕ :=
  9 * st.remaining.card + opt1StageWeight st.stage

/-- Every legal step of Option 1 strictly decreases the measure; in
particular both deg-2 loops terminate. -/
theorem Opt1Step.opt1Measure_lt {C : M.Opt1Setup} {st : Opt1State M}
    {A : Finset M.Atom} {st' : Opt1State M} (hstep : M.Opt1Step C st A st') :
    M.opt1Measure st' < M.opt1Measure st := by
  classical
  cases hstep with
  | detach hstage =>
      simp only [opt1Measure, hstage, opt1StageWeight]
      omega
  | above hstage _ _ =>
      have h : (st.remaining \ C.above).card ≤ st.remaining.card :=
        Finset.card_le_card Finset.sdiff_subset
      simp only [opt1Measure, hstage, opt1StageWeight]
      omega
  | below hstage _ _ =>
      have h : (st.remaining \ C.below).card ≤ st.remaining.card :=
        Finset.card_le_card Finset.sdiff_subset
      simp only [opt1Measure, hstage, opt1StageWeight]
      omega
  | outside hstage _ _ =>
      have h : (st.remaining \ C.outside).card ≤ st.remaining.card :=
        Finset.card_le_card Finset.sdiff_subset
      simp only [opt1Measure, hstage, opt1StageWeight]
      omega
  | @sweepCut n hstage hn _ =>
      have h : (st.remaining.erase n).card + 1 = st.remaining.card :=
        Finset.card_erase_add_one hn
      simp only [opt1Measure, hstage, opt1StageWeight]
      omega
  | sweepStop hstage _ =>
      simp only [opt1Measure, hstage, opt1StageWeight]
      omega
  | isolated hstage _ _ =>
      have h : (st.remaining \ C.isolated).card ≤ st.remaining.card :=
        Finset.card_le_card Finset.sdiff_subset
      simp only [opt1Measure, hstage, opt1StageWeight]
      omega
  | @closingCut n hstage hn _ =>
      have h : (st.remaining.erase n).card + 1 = st.remaining.card :=
        Finset.card_erase_add_one hn
      simp only [opt1Measure, hstage, opt1StageWeight]
      omega
  | closingStop hstage _ =>
      simp only [opt1Measure, hstage, opt1StageWeight]
      omega

/-! ## Progress -/

/-- Every configuration whose stage is not the last has a legal step of
Option 1: the cutting sequence never gets stuck.  The executions of UP and of
DOWN required by the three steps that call them are produced by
`exists_terminal_upRun` and `exists_terminal_downRun`. -/
theorem opt1_exists_step (M : RawIncidence) (hacyclic : M.ParentAcyclic)
    (C : M.Opt1Setup) (st : Opt1State M) (hstage : st.stage ≠ .finished) :
    ∃ (A : Finset M.Atom) (st' : Opt1State M), M.Opt1Step C st A st' := by
  classical
  have hup : ∀ X : Finset M.Atom, ∃ fin : UpState M,
      M.UpReaches ⟨X, ∅, ∅⟩ fin ∧ fin.remaining = ∅ := fun X =>
    M.exists_terminal_upRun hacyclic ⟨X, ∅, ∅⟩
      ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
        fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩
  have hdown : ∀ X : Finset M.Atom, ∃ fin : DownState M,
      M.DownReaches ⟨X, ∅, ∅⟩ fin ∧ fin.remaining = ∅ := fun X =>
    M.exists_terminal_downRun hacyclic ⟨X, ∅, ∅⟩
      ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
        fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩
  cases hs : st.stage with
  | detachBand => exact ⟨∅, _, Opt1Step.detach hs⟩
  | cutAbove =>
      obtain ⟨fin, hreach, hnil⟩ := hup (st.remaining ∩ C.above)
      exact ⟨_, _, Opt1Step.above hs hreach hnil⟩
  | cutBelow =>
      obtain ⟨fin, hreach, hnil⟩ := hdown (st.remaining ∩ C.below)
      exact ⟨_, _, Opt1Step.below hs hreach hnil⟩
  | cutOutside =>
      obtain ⟨fin, hreach, hnil⟩ := hup (st.remaining ∩ C.outside)
      exact ⟨_, _, Opt1Step.outside hs hreach hnil⟩
  | sweep =>
      by_cases hex : ∃ n ∈ st.remaining, M.degreeIn st.remaining n = 2
      · obtain ⟨n, hn, hdeg⟩ := hex
        exact ⟨{n}, _, Opt1Step.sweepCut hs hn hdeg⟩
      · exact ⟨∅, _, Opt1Step.sweepStop hs
          fun n hn hdeg => hex ⟨n, hn, hdeg⟩⟩
  | cutIsolated =>
      obtain ⟨fin, hreach, hnil⟩ := hdown (st.remaining ∩ C.isolated)
      exact ⟨_, _, Opt1Step.isolated hs hreach hnil⟩
  | closingSweep =>
      by_cases hex : ∃ n ∈ st.remaining, M.degreeIn st.remaining n = 2
      · obtain ⟨n, hn, hdeg⟩ := hex
        exact ⟨{n}, _, Opt1Step.closingCut hs hn hdeg⟩
      · exact ⟨∅, _, Opt1Step.closingStop hs
          fun n hn hdeg => hex ⟨n, hn, hdeg⟩⟩
  | finished => exact absurd hs hstage

/-! ## Termination -/

/-- **Definition 12.14, Option 1, terminates.**  From any configuration a
legal execution of Option 1 reaches a configuration whose stage is the last,
that is, the whole printed cutting sequence has been performed. -/
theorem opt1_exists_terminal_run (M : RawIncidence) (hacyclic : M.ParentAcyclic)
    (C : M.Opt1Setup) (st : Opt1State M) :
    ∃ fin : Opt1State M, M.Opt1Reaches C st fin ∧ fin.stage = .finished := by
  classical
  generalize hmeasure : M.opt1Measure st = fuel
  induction fuel using Nat.strong_induction_on generalizing st with
  | _ fuel ih =>
      by_cases hfin : st.stage = .finished
      · exact ⟨st, Relation.ReflTransGen.refl, hfin⟩
      · obtain ⟨A, st', hstep⟩ := M.opt1_exists_step hacyclic C st hfin
        have hlt : M.opt1Measure st' < fuel := by
          rw [← hmeasure]
          exact hstep.opt1Measure_lt
        obtain ⟨fin, hreach, hfin'⟩ := ih (M.opt1Measure st') hlt st' rfl
        exact ⟨fin, Relation.ReflTransGen.head ⟨A, hstep⟩ hreach, hfin'⟩

/-- The initial configuration of Option 1: nothing has been cut, and the
first clause of Definition 12.14, Option 1(i) comes next. -/
def opt1Start (C : M.Opt1Setup) : Opt1State M :=
  ⟨C.refinement.survivors, .detachBand⟩

/-- **Definition 12.14, Option 1, applied to the refined molecule.**  Option 1
has a legal execution that performs its whole printed cutting sequence. -/
theorem opt1_exists_terminal_run_initial (M : RawIncidence)
    (hacyclic : M.ParentAcyclic) (C : M.Opt1Setup) :
    ∃ fin : Opt1State M, M.Opt1Reaches C (opt1Start C) fin ∧
      fin.stage = .finished :=
  M.opt1_exists_terminal_run hacyclic C _

/-! ## What each stage has already cut -/

namespace Opt1Setup

/-- The union of the named sets that the printed steps of Option 1 before the
given stage have cut away.  The two deg-2 loops cut further atoms, so the
surviving set is only contained in the complement of this union. -/
noncomputable def cutSoFar (C : M.Opt1Setup) : Opt1Stage → Finset M.Atom
  | .detachBand => ∅
  | .cutAbove => ∅
  | .cutBelow => C.above
  | .cutOutside => C.above ∪ C.below
  | .sweep => C.above ∪ C.below ∪ C.outside
  | .cutIsolated => C.above ∪ C.below ∪ C.outside
  | .closingSweep => C.above ∪ C.below ∪ C.outside ∪ C.isolated
  | .finished => C.above ∪ C.below ∪ C.outside ∪ C.isolated

end Opt1Setup

/-! ## The band `M~_{zetaU} u M~_{zetaD} u Y` -/

/-- **Definition 12.14, Option 1**: what steps (i) and (ii) leave of the
refined molecule.  An atom that survives the layer refining and is cut neither
by `M~_{>zetaU}`, nor by `M~_{<zetaD}`, nor with the components of
`M~_{(zetaD:zetaU)}` outside `Y`, lies in `M~_{zetaU} u M~_{zetaD} u Y`. -/
theorem opt1_mem_band (C : M.Opt1Setup) {a : M.Atom}
    (hsurv : a ∈ C.refinement.survivors) (hAbove : a ∉ C.above)
    (hBelow : a ∉ C.below) (hOutside : a ∉ C.outside) : a ∈ C.band := by
  classical
  rw [C.refinement.mem_survivors] at hsurv
  rw [Opt1Setup.above, C.refinement.mem_atomsThinIoi, not_and] at hAbove
  rw [Opt1Setup.below, C.refinement.mem_atomsThinIio, not_and] at hBelow
  have hupper : (C.refinement.thinLayer a).Le C.zetaU :=
    (ThinLayer.not_lt_iff_le C.zetaU (C.refinement.thinLayer a)).mp
      (hAbove hsurv)
  have hlower : C.zetaD.Le (C.refinement.thinLayer a) :=
    (ThinLayer.not_lt_iff_le (C.refinement.thinLayer a) C.zetaD).mp
      (hBelow hsurv)
  have hupper' : (C.refinement.thinLayer a).Lt C.zetaU ∨
      C.refinement.thinLayer a = C.zetaU := by
    rcases ThinLayer.lt_trichotomy (C.refinement.thinLayer a) C.zetaU with
      h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h
        ((ThinLayer.not_lt_iff_le C.zetaU (C.refinement.thinLayer a)).mpr
          hupper)
  have hlower' : C.zetaD.Lt (C.refinement.thinLayer a) ∨
      C.refinement.thinLayer a = C.zetaD := by
    rcases ThinLayer.lt_trichotomy C.zetaD (C.refinement.thinLayer a) with
      h | h | h
    · exact Or.inl h
    · exact Or.inr h.symm
    · exact absurd h
        ((ThinLayer.not_lt_iff_le (C.refinement.thinLayer a) C.zetaD).mpr
          hlower)
  rw [Opt1Setup.band]
  rcases hupper' with hup | hup
  · rcases hlower' with hlow | hlow
    · have hIoo : a ∈ C.refinement.atomsThinIoo C.zetaD C.zetaU := by
        rw [C.refinement.mem_atomsThinIoo]
        exact ⟨hsurv, hlow, hup⟩
      have hY : a ∈ C.Ycomp := by
        by_contra hnot
        exact hOutside (by
          rw [Opt1Setup.outside, Finset.mem_sdiff]
          exact ⟨hIoo, hnot⟩)
      exact Finset.mem_union_right _ hY
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      rw [C.refinement.mem_atomsAtThin]
      exact ⟨hsurv, hlow⟩
  · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
    rw [C.refinement.mem_atomsAtThin]
    exact ⟨hsurv, hup⟩

/-- Every set of surviving atoms that avoids the three sets cut by Option 1(i)
and Option 1(ii) lies in the band `M~_{zetaU} u M~_{zetaD} u Y`. -/
theorem opt1_subset_band (C : M.Opt1Setup) {S : Finset M.Atom}
    (hS : S ⊆ C.refinement.survivors \ (C.above ∪ C.below ∪ C.outside)) :
    S ⊆ C.band := by
  classical
  intro a ha
  have h := hS ha
  rw [Finset.mem_sdiff] at h
  simp only [Finset.mem_union, not_or] at h
  exact opt1_mem_band C h.1 h.2.1.1 h.2.1.2 h.2.2

/-! ## The invariant of the execution -/

/-- The bookkeeping invariant of a configuration of Option 1: only atoms that
survived the layer refining are left, none of the sets already cut is left,
and at the last stage the deg-2 loop has been run to exhaustion. -/
structure Opt1Invariant (C : M.Opt1Setup) (st : Opt1State M) : Prop where
  /-- Nothing outside the refined molecule, and nothing already cut, is
  left. -/
  subset : st.remaining ⊆ C.refinement.survivors \ C.cutSoFar st.stage
  /-- At the last stage the printed loop "repeat until there is no deg 2
  atom" has been run to exhaustion. -/
  noDegTwo : st.stage = .finished →
    ∀ n ∈ st.remaining, M.degreeIn st.remaining n ≠ 2

/-- Legal steps of Option 1 preserve the bookkeeping invariant. -/
theorem Opt1Step.opt1Invariant {C : M.Opt1Setup} {st : Opt1State M}
    {A : Finset M.Atom} {st' : Opt1State M} (hstep : M.Opt1Step C st A st')
    (hinv : M.Opt1Invariant C st) : M.Opt1Invariant C st' := by
  classical
  have hsub := hinv.subset
  cases hstep with
  | detach hstage =>
      rw [hstage] at hsub
      refine ⟨hsub, fun hf => Opt1Stage.noConfusion hf⟩
  | above hstage _ _ =>
      rw [hstage] at hsub
      simp only [Opt1Setup.cutSoFar, Finset.sdiff_empty] at hsub
      refine ⟨?_, fun hf => Opt1Stage.noConfusion hf⟩
      show st.remaining \ C.above ⊆
        C.refinement.survivors \ C.cutSoFar Opt1Stage.cutBelow
      simp only [Opt1Setup.cutSoFar]
      intro x hx
      rw [Finset.mem_sdiff] at hx ⊢
      exact ⟨hsub hx.1, hx.2⟩
  | below hstage _ _ =>
      rw [hstage] at hsub
      simp only [Opt1Setup.cutSoFar] at hsub
      refine ⟨?_, fun hf => Opt1Stage.noConfusion hf⟩
      show st.remaining \ C.below ⊆
        C.refinement.survivors \ C.cutSoFar Opt1Stage.cutOutside
      simp only [Opt1Setup.cutSoFar]
      intro x hx
      rw [Finset.mem_sdiff] at hx
      have h := hsub hx.1
      rw [Finset.mem_sdiff] at h ⊢
      simp only [Finset.mem_union, not_or]
      exact ⟨h.1, h.2, hx.2⟩
  | outside hstage _ _ =>
      rw [hstage] at hsub
      simp only [Opt1Setup.cutSoFar] at hsub
      refine ⟨?_, fun hf => Opt1Stage.noConfusion hf⟩
      show st.remaining \ C.outside ⊆
        C.refinement.survivors \ C.cutSoFar Opt1Stage.sweep
      simp only [Opt1Setup.cutSoFar]
      intro x hx
      rw [Finset.mem_sdiff] at hx
      have h := hsub hx.1
      rw [Finset.mem_sdiff] at h ⊢
      simp only [Finset.mem_union, not_or] at h ⊢
      exact ⟨h.1, ⟨h.2, hx.2⟩⟩
  | @sweepCut n hstage _ _ =>
      rw [hstage] at hsub
      refine ⟨?_, fun hf => Opt1Stage.noConfusion hf⟩
      show st.remaining.erase n ⊆
        C.refinement.survivors \ C.cutSoFar Opt1Stage.sweep
      exact fun x hx => hsub (Finset.mem_of_mem_erase hx)
  | sweepStop hstage _ =>
      rw [hstage] at hsub
      refine ⟨hsub, fun hf => Opt1Stage.noConfusion hf⟩
  | isolated hstage _ _ =>
      rw [hstage] at hsub
      simp only [Opt1Setup.cutSoFar] at hsub
      refine ⟨?_, fun hf => Opt1Stage.noConfusion hf⟩
      show st.remaining \ C.isolated ⊆
        C.refinement.survivors \ C.cutSoFar Opt1Stage.closingSweep
      simp only [Opt1Setup.cutSoFar]
      intro x hx
      rw [Finset.mem_sdiff] at hx
      have h := hsub hx.1
      rw [Finset.mem_sdiff] at h ⊢
      simp only [Finset.mem_union, not_or] at h ⊢
      exact ⟨h.1, h.2, hx.2⟩
  | @closingCut n hstage _ _ =>
      rw [hstage] at hsub
      refine ⟨?_, fun hf => Opt1Stage.noConfusion hf⟩
      show st.remaining.erase n ⊆
        C.refinement.survivors \ C.cutSoFar Opt1Stage.closingSweep
      exact fun x hx => hsub (Finset.mem_of_mem_erase hx)
  | closingStop hstage hdeg =>
      rw [hstage] at hsub
      exact ⟨hsub, fun _ => hdeg⟩

/-- The initial configuration of Option 1 satisfies the invariant. -/
theorem opt1_invariant_start (C : M.Opt1Setup) :
    M.Opt1Invariant C (opt1Start C) := by
  classical
  refine ⟨?_, fun hf => Opt1Stage.noConfusion hf⟩
  show C.refinement.survivors ⊆
    C.refinement.survivors \ C.cutSoFar Opt1Stage.detachBand
  simp only [Opt1Setup.cutSoFar, Finset.sdiff_empty]
  exact Finset.Subset.refl _

/-- The invariant travels along an execution of Option 1. -/
theorem opt1_invariant_of_reaches {C : M.Opt1Setup} {st fin : Opt1State M}
    (hreach : M.Opt1Reaches C st fin) (hinv : M.Opt1Invariant C st) :
    M.Opt1Invariant C fin := by
  induction hreach with
  | refl => exact hinv
  | tail _ hstep ih =>
      obtain ⟨A, hA⟩ := hstep
      exact hA.opt1Invariant ih

/-! ## The two zones of Proposition 12.15(3a) avoid every set Option 1 cuts -/

/-- Nothing in `Y u M~_{zetaU}` is cut by one of the four named sets of
Option 1. -/
theorem opt1_upZone_not_mem_cuts (C : M.Opt1Setup) (hgeom : M.Opt1Geometry C)
    {a : M.Atom} (ha : a ∈ C.upZone) :
    a ∉ C.above ∧ a ∉ C.below ∧ a ∉ C.outside ∧ a ∉ C.isolated := by
  classical
  rw [Opt1Setup.upZone, Finset.mem_union] at ha
  have hcase : C.refinement.thinLayer a = C.zetaU ∨
      (C.zetaD.Lt (C.refinement.thinLayer a) ∧
        (C.refinement.thinLayer a).Lt C.zetaU) := by
    rcases ha with hY | hU
    · have hIoo := hgeom.ycomp_subset hY
      rw [C.refinement.mem_atomsThinIoo] at hIoo
      exact Or.inr ⟨hIoo.2.1, hIoo.2.2⟩
    · rw [C.refinement.mem_atomsAtThin] at hU
      exact Or.inl hU.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Opt1Setup.above, C.refinement.mem_atomsThinIoi]
    rintro ⟨-, hlt⟩
    rcases hcase with h | h
    · rw [h] at hlt
      exact ThinLayer.lt_irrefl _ hlt
    · exact ThinLayer.lt_irrefl _ (ThinLayer.lt_trans hlt h.2)
  · rw [Opt1Setup.below, C.refinement.mem_atomsThinIio]
    rintro ⟨-, hlt⟩
    rcases hcase with h | h
    · rw [h] at hlt
      exact ThinLayer.lt_irrefl _ (ThinLayer.lt_trans hgeom.zeta_lt hlt)
    · exact ThinLayer.lt_irrefl _ (ThinLayer.lt_trans h.1 hlt)
  · rw [Opt1Setup.outside, Finset.mem_sdiff]
    rintro ⟨hIoo, hnY⟩
    rcases ha with hY | hU
    · exact hnY hY
    · rw [C.refinement.mem_atomsAtThin] at hU
      rw [C.refinement.mem_atomsThinIoo, hU.2] at hIoo
      exact ThinLayer.lt_irrefl _ hIoo.2.2
  · rw [Opt1Setup.isolated, Finset.mem_sdiff, C.refinement.mem_atomsAtThin]
    rintro ⟨⟨-, hEq⟩, -⟩
    rcases hcase with h | h
    · rw [hEq] at h
      exact ThinLayer.lt_irrefl _ (h ▸ hgeom.zeta_lt)
    · rw [hEq] at h
      exact ThinLayer.lt_irrefl _ h.1

/-- Nothing in `Y u V` is cut by one of the four named sets of Option 1. -/
theorem opt1_downZone_not_mem_cuts (C : M.Opt1Setup)
    (hgeom : M.Opt1Geometry C) {a : M.Atom} (ha : a ∈ C.downZone) :
    a ∉ C.above ∧ a ∉ C.below ∧ a ∉ C.outside ∧ a ∉ C.isolated := by
  classical
  rw [Opt1Setup.downZone, Finset.mem_union] at ha
  have hV : a ∈ C.bandV → C.refinement.thinLayer a = C.zetaD := by
    intro hmem
    have := M.ud_definition1214LayerV_subset C.hbond C.refinement C.zetaD
      C.zetaU C.Ycomp hmem
    rw [C.refinement.mem_atomsAtThin] at this
    exact this.2
  have hcase : C.refinement.thinLayer a = C.zetaD ∨
      (C.zetaD.Lt (C.refinement.thinLayer a) ∧
        (C.refinement.thinLayer a).Lt C.zetaU) := by
    rcases ha with hY | hVmem
    · have hIoo := hgeom.ycomp_subset hY
      rw [C.refinement.mem_atomsThinIoo] at hIoo
      exact Or.inr ⟨hIoo.2.1, hIoo.2.2⟩
    · exact Or.inl (hV hVmem)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Opt1Setup.above, C.refinement.mem_atomsThinIoi]
    rintro ⟨-, hlt⟩
    rcases hcase with h | h
    · rw [h] at hlt
      exact ThinLayer.lt_irrefl _ (ThinLayer.lt_trans hlt hgeom.zeta_lt)
    · exact ThinLayer.lt_irrefl _ (ThinLayer.lt_trans hlt h.2)
  · rw [Opt1Setup.below, C.refinement.mem_atomsThinIio]
    rintro ⟨-, hlt⟩
    rcases hcase with h | h
    · rw [h] at hlt
      exact ThinLayer.lt_irrefl _ hlt
    · exact ThinLayer.lt_irrefl _ (ThinLayer.lt_trans h.1 hlt)
  · rw [Opt1Setup.outside, Finset.mem_sdiff]
    rintro ⟨hIoo, hnY⟩
    rcases ha with hY | hVmem
    · exact hnY hY
    · rw [C.refinement.mem_atomsThinIoo, hV hVmem] at hIoo
      exact ThinLayer.lt_irrefl _ hIoo.2.1
  · rw [Opt1Setup.isolated, Finset.mem_sdiff]
    rintro ⟨hthin, hnV⟩
    rcases ha with hY | hVmem
    · have hIoo := hgeom.ycomp_subset hY
      rw [C.refinement.mem_atomsAtThin] at hthin
      rw [C.refinement.mem_atomsThinIoo, hthin.2] at hIoo
      exact ThinLayer.lt_irrefl _ hIoo.2.1
    · exact hnV hVmem

/-! ## Cutting outside a segment-closed zone creates no fixed end in it -/

/-- If every maximal ov-segment at a top port of `X` stays inside `X`, and the
cut keeps every atom of `X`, then no C-top fixed end appears in `X`.

This is the printed parenthesis "of course, cutting any atom in
`M~_{(zetaD:zetaU)}` also does not create any C-top fixed end in
`M~_{zetaU}`": by Definition 8.3(2b) a new end at a port comes from an atom of
that port's maximal ov-segment being cut. -/
theorem opt1NoCTop_off_zone (M : RawIncidence) (hpath : M.LinePathWellFormed)
    {S T X : Finset M.Atom} (hsub : T ⊆ S)
    (hseg : ∀ p : M.Port, M.portAtom p ∈ X → M.portSide p = .top →
      M.segmentAtoms (M.portEdge p) ⊆ X)
    (hkeep : ∀ b ∈ X, b ∈ S → b ∈ T)
    (hmono : M.NoCTopFixedEndIn S (S ∩ X)) :
    M.NoCTopFixedEndIn T (T ∩ X) := by
  classical
  intro p hmem hC hside hfix
  rw [Finset.mem_inter] at hmem
  have hold : M.portForm S p ≠ .nonemptyEnd .fixed :=
    hmono p (Finset.mem_inter.mpr ⟨hsub hmem.1, hmem.2⟩) hC hside
  obtain ⟨b, hbS, hbT, -, -, hb, -⟩ :=
    M.exists_cut_ovParent_of_newlyFixed_top hpath hsub hC hside hmem.1 hold
      hfix
  exact hbT (hkeep b (hseg p hmem.2 hside hb) hbS)

/-- The dual of `opt1NoCTop_off_zone`: no C-bottom fixed end appears in a
zone whose bottom ov-segments stay inside it and none of whose atoms is
cut. -/
theorem opt1NoCBottom_off_zone (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {S T X : Finset M.Atom} (hsub : T ⊆ S)
    (hseg : ∀ p : M.Port, M.portAtom p ∈ X → M.portSide p = .bottom →
      M.segmentAtoms (M.portEdge p) ⊆ X)
    (hkeep : ∀ b ∈ X, b ∈ S → b ∈ T)
    (hmono : M.NoCBottomFixedEndIn S (S ∩ X)) :
    M.NoCBottomFixedEndIn T (T ∩ X) := by
  classical
  intro p hmem hC hside hfix
  rw [Finset.mem_inter] at hmem
  have hold : M.portForm S p ≠ .nonemptyEnd .fixed :=
    hmono p (Finset.mem_inter.mpr ⟨hsub hmem.1, hmem.2⟩) hC hside
  obtain ⟨b, hbS, hbT, -, -, hb, -⟩ :=
    M.exists_cut_ovChild_of_newlyFixed_bottom hpath hsub hC hside hmem.1 hold
      hfix
  exact hbT (hkeep b (hseg p hmem.2 hside hb) hbS)

/-! ## Cutting a deg-2 atom of the zone creates no fixed end in the zone -/

/-- **The printed reason for the C-top clause of Proposition 12.15(3a)**,
localised to a zone: "cutting as free any deg 2 atom in `M~_{zetaU}` ... does
not generate any C-top ... fixed end in `M~_{zetaU}` ... if there is none
initially".

This is `noCTopFixedEndIn_erase_of_degreeIn_two` with the second atom set
allowed to be a subset `X` of the state rather than the whole state: the
printed argument only ever reads the state at the C-atom under consideration
and at the deg-2 atom being cut, and both lie in `X`. -/
theorem opt1NoCTopFixedEndIn_erase (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {S X : Finset M.Atom} {n : M.Atom}
    (hXS : X ⊆ S) (hnX : n ∈ X) (hdeg : M.degreeIn S n = 2)
    (hmono : M.NoCTopFixedEndIn S X) :
    M.NoCTopFixedEndIn (S.erase n) (X.erase n) := by
  classical
  intro p hmem hC hside hfix
  have haX : M.portAtom p ∈ X := Finset.mem_of_mem_erase hmem
  have hmemS : M.portAtom p ∈ S.erase n :=
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hmem).1, hXS haX⟩
  have hold : M.portForm S p ≠ .nonemptyEnd .fixed := hmono p haX hC hside
  obtain ⟨b, hbS, hbT, -, hintact, hb, -⟩ :=
    M.exists_cut_ovParent_of_newlyFixed_top hpath (Finset.erase_subset n S)
      hC hside hmemS hold hfix
  have hbn : b = n := by
    by_contra hne
    exact hbT (Finset.mem_erase.mpr ⟨hne, hbS⟩)
  subst hbn
  have hane : b ≠ M.portAtom p := by
    intro hEq
    exact (Finset.mem_erase.mp hmem).1 hEq.symm
  obtain ⟨r, hratom, hrsame⟩ := (M.mem_segmentAtoms _ _).mp hb
  have hrnonfix : M.portForm S r ≠ .nonemptyEnd .fixed :=
    M.portForm_ne_fixed_on_segment hpath hreg hintact
      (M.portAtom_mem_segmentAtoms p) hb (Ne.symm hane) hrsame
  cases hkind : M.atomKind b with
  | C =>
      have hrbottom : M.portSide r = .bottom := by
        cases hsr : M.portSide r with
        | bottom => rfl
        | top =>
            exfalso
            have hincA :
                M.EdgeAtAtomOnSide (M.portAtom p) .top (M.portEdge p) :=
              (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, hside, rfl⟩
            have hincN : M.EdgeAtAtomOnSide b .top (M.portEdge r) :=
              (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨r, hratom, hsr, rfl⟩
            by_cases hEq : M.portEdge p = M.portEdge r
            · rw [hEq] at hincA
              exact hane (hpath.eq_atom_of_edgeAtAtomOnSide hincN hincA)
            · have h1 := M.reflTransGen_oSerialNext_of_cAtom_top hpath hincA
                hC hrsame
              have h2 := M.reflTransGen_oSerialNext_of_cAtom_top hpath hincN
                (hratom ▸ hkind) (M.sameMaximalOvSegment_symm hrsame)
              exact hpath.edgePrecedes_asymm
                (M.edgePrecedes_of_reflTransGen_oSerialNext h1 hEq)
                (M.edgePrecedes_of_reflTransGen_oSerialNext h2 (Ne.symm hEq))
      have hcard : (M.fixedPortsIn S b).card = 2 := by
        have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom S b
        omega
      have hsubports : M.fixedPortsIn S b ⊆ M.bottomPortsAt b := by
        intro x hx
        rw [mem_fixedPortsIn] at hx
        refine (M.mem_bottomPortsAt b x).mpr ⟨hx.1, ?_⟩
        cases hsx : M.portSide x with
        | bottom => rfl
        | top =>
            exact absurd hx.2 (hmono x (hx.1 ▸ hnX) (hx.1 ▸ hkind) hsx)
      have heqports : M.fixedPortsIn S b = M.bottomPortsAt b := by
        refine Finset.eq_of_subset_of_card_le hsubports ?_
        rw [hcard, M.card_bottomPortsAt hbottom b]
      have hrmem : r ∈ M.bottomPortsAt b :=
        (M.mem_bottomPortsAt b r).mpr ⟨hratom, hrbottom⟩
      rw [← heqports, mem_fixedPortsIn] at hrmem
      exact hrnonfix hrmem.2
  | O =>
      obtain ⟨q, hqserial, hqfix⟩ :=
        M.serialPartner_fixed_of_degreeIn_two hpath hacyclic hreg htop hbottom
          hbS hkind (by rw [← hdeg]) hratom hrnonfix
      have hqsame : M.SameMaximalOvSegment (M.portEdge r) (M.portEdge q) :=
        M.sameMaximalOvSegment_of_serialPortsAt (hratom ▸ hkind) hqserial
      exact M.portForm_ne_fixed_on_segment hpath hreg hintact
        (M.portAtom_mem_segmentAtoms p) hb (Ne.symm hane)
        (hrsame.trans hqsame) hqfix

/-- The dual of `opt1NoCTopFixedEndIn_erase`: cutting as free a deg 2 atom of
a zone with no C-bottom fixed end leaves the zone with no C-bottom fixed
end. -/
theorem opt1NoCBottomFixedEndIn_erase (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {S X : Finset M.Atom} {n : M.Atom}
    (hXS : X ⊆ S) (hnX : n ∈ X) (hdeg : M.degreeIn S n = 2)
    (hmono : M.NoCBottomFixedEndIn S X) :
    M.NoCBottomFixedEndIn (S.erase n) (X.erase n) := by
  classical
  intro p hmem hC hside hfix
  have haX : M.portAtom p ∈ X := Finset.mem_of_mem_erase hmem
  have hmemS : M.portAtom p ∈ S.erase n :=
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hmem).1, hXS haX⟩
  have hold : M.portForm S p ≠ .nonemptyEnd .fixed := hmono p haX hC hside
  obtain ⟨b, hbS, hbT, -, hintact, hb, -⟩ :=
    M.exists_cut_ovChild_of_newlyFixed_bottom hpath (Finset.erase_subset n S)
      hC hside hmemS hold hfix
  have hbn : b = n := by
    by_contra hne
    exact hbT (Finset.mem_erase.mpr ⟨hne, hbS⟩)
  subst hbn
  have hane : b ≠ M.portAtom p := by
    intro hEq
    exact (Finset.mem_erase.mp hmem).1 hEq.symm
  obtain ⟨r, hratom, hrsame⟩ := (M.mem_segmentAtoms _ _).mp hb
  have hrnonfix : M.portForm S r ≠ .nonemptyEnd .fixed :=
    M.portForm_ne_fixed_on_segment hpath hreg hintact
      (M.portAtom_mem_segmentAtoms p) hb (Ne.symm hane) hrsame
  cases hkind : M.atomKind b with
  | C =>
      have hrtop : M.portSide r = .top := by
        cases hsr : M.portSide r with
        | top => rfl
        | bottom =>
            exfalso
            have hincA :
                M.EdgeAtAtomOnSide (M.portAtom p) .bottom (M.portEdge p) :=
              (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, hside, rfl⟩
            have hincN : M.EdgeAtAtomOnSide b .bottom (M.portEdge r) :=
              (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨r, hratom, hsr, rfl⟩
            by_cases hEq : M.portEdge p = M.portEdge r
            · rw [hEq] at hincA
              exact hane (hpath.eq_atom_of_edgeAtAtomOnSide hincN hincA)
            · have h1 := M.reflTransGen_oSerialNext_of_cAtom_bottom hpath
                hincA hC hrsame
              have h2 := M.reflTransGen_oSerialNext_of_cAtom_bottom hpath
                hincN (hratom ▸ hkind) (M.sameMaximalOvSegment_symm hrsame)
              exact hpath.edgePrecedes_asymm
                (M.edgePrecedes_of_reflTransGen_oSerialNext h1 (Ne.symm hEq))
                (M.edgePrecedes_of_reflTransGen_oSerialNext h2 hEq)
      have hcard : (M.fixedPortsIn S b).card = 2 := by
        have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom S b
        omega
      have hsubports : M.fixedPortsIn S b ⊆ M.topPortsAt b := by
        intro x hx
        rw [mem_fixedPortsIn] at hx
        refine (M.mem_topPortsAt b x).mpr ⟨hx.1, ?_⟩
        cases hsx : M.portSide x with
        | top => rfl
        | bottom =>
            exact absurd hx.2 (hmono x (hx.1 ▸ hnX) (hx.1 ▸ hkind) hsx)
      have heqports : M.fixedPortsIn S b = M.topPortsAt b := by
        refine Finset.eq_of_subset_of_card_le hsubports ?_
        rw [hcard, M.card_topPortsAt htop b]
      have hrmem : r ∈ M.topPortsAt b :=
        (M.mem_topPortsAt b r).mpr ⟨hratom, hrtop⟩
      rw [← heqports, mem_fixedPortsIn] at hrmem
      exact hrnonfix hrmem.2
  | O =>
      obtain ⟨q, hqserial, hqfix⟩ :=
        M.serialPartner_fixed_of_degreeIn_two hpath hacyclic hreg htop hbottom
          hbS hkind (by rw [← hdeg]) hratom hrnonfix
      have hqsame : M.SameMaximalOvSegment (M.portEdge r) (M.portEdge q) :=
        M.sameMaximalOvSegment_of_serialPortsAt (hratom ▸ hkind) hqserial
      exact M.portForm_ne_fixed_on_segment hpath hreg hintact
        (M.portAtom_mem_segmentAtoms p) hb (Ne.symm hane)
        (hrsame.trans hqsame) hqfix

/-! ## The fixed-end invariant of the execution -/

/-- The two fixed-end clauses of Proposition 12.15(3a), carried along the
execution: `Y u M~_{zetaU}` has no C-top fixed end and `Y u V` has no C-bottom
fixed end, both read in the current state. -/
structure Opt1MonoInvariant (C : M.Opt1Setup) (st : Opt1State M) : Prop where
  /-- "`M_U` ... has no C-top ... fixed end", for the surviving part of
  `Y u M~_{zetaU}`. -/
  noTop : M.NoCTopFixedEndIn st.remaining (st.remaining ∩ C.upZone)
  /-- "`M_D` ... has no ... C-bottom fixed end", for the surviving part of
  `Y u V`. -/
  noBottom : M.NoCBottomFixedEndIn st.remaining (st.remaining ∩ C.downZone)

/-- **The printed proof of the fixed-end clauses of Proposition 12.15(3a).**
Every legal step of Option 1 preserves the fixed-end invariant: the four bulk
cuts because their atoms lie off the two zones, whose maximal ov-segments stay
inside them, and the deg-2 loops by the printed argument "cutting as free any
deg 2 atom in `M~_{zetaU}` (resp. `M~_{zetaD}`) does not generate any C-top
(resp. C-bottom) fixed end ... if there is none initially". -/
theorem Opt1Step.opt1MonoInvariant (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {C : M.Opt1Setup}
    (hgeom : M.Opt1Geometry C) {st : Opt1State M} {A : Finset M.Atom}
    {st' : Opt1State M} (hstep : M.Opt1Step C st A st')
    (hmono : M.Opt1MonoInvariant C st) : M.Opt1MonoInvariant C st' := by
  classical
  have hbulk : ∀ Acut : Finset M.Atom, (∀ a ∈ C.upZone, a ∉ Acut) →
      (∀ a ∈ C.downZone, a ∉ Acut) →
      M.NoCTopFixedEndIn (st.remaining \ Acut)
          ((st.remaining \ Acut) ∩ C.upZone) ∧
        M.NoCBottomFixedEndIn (st.remaining \ Acut)
          ((st.remaining \ Acut) ∩ C.downZone) := by
    intro Acut hup hdown
    refine ⟨M.opt1NoCTop_off_zone hpath Finset.sdiff_subset
        hgeom.topSegment ?_ hmono.noTop,
      M.opt1NoCBottom_off_zone hpath Finset.sdiff_subset
        hgeom.bottomSegment ?_ hmono.noBottom⟩
    · exact fun b hb hbS => Finset.mem_sdiff.mpr ⟨hbS, hup b hb⟩
    · exact fun b hb hbS => Finset.mem_sdiff.mpr ⟨hbS, hdown b hb⟩
  have herase : ∀ n : M.Atom, n ∈ st.remaining →
      M.degreeIn st.remaining n = 2 →
      M.NoCTopFixedEndIn (st.remaining.erase n)
          ((st.remaining.erase n) ∩ C.upZone) ∧
        M.NoCBottomFixedEndIn (st.remaining.erase n)
          ((st.remaining.erase n) ∩ C.downZone) := by
    intro n hn hdeg
    constructor
    · by_cases hz : n ∈ C.upZone
      · refine (M.opt1NoCTopFixedEndIn_erase hpath hacyclic hreg htop hbottom
          (X := st.remaining ∩ C.upZone) Finset.inter_subset_left
          (Finset.mem_inter.mpr ⟨hn, hz⟩) hdeg hmono.noTop).mono ?_
        intro x hx
        rw [Finset.mem_inter, Finset.mem_erase] at hx
        exact Finset.mem_erase.mpr
          ⟨hx.1.1, Finset.mem_inter.mpr ⟨hx.1.2, hx.2⟩⟩
      · refine M.opt1NoCTop_off_zone hpath (Finset.erase_subset n st.remaining)
          hgeom.topSegment ?_ hmono.noTop
        exact fun b hb hbS =>
          Finset.mem_erase.mpr ⟨fun hEq => hz (hEq ▸ hb), hbS⟩
    · by_cases hz : n ∈ C.downZone
      · refine (M.opt1NoCBottomFixedEndIn_erase hpath hacyclic hreg htop
          hbottom (X := st.remaining ∩ C.downZone) Finset.inter_subset_left
          (Finset.mem_inter.mpr ⟨hn, hz⟩) hdeg hmono.noBottom).mono ?_
        intro x hx
        rw [Finset.mem_inter, Finset.mem_erase] at hx
        exact Finset.mem_erase.mpr
          ⟨hx.1.1, Finset.mem_inter.mpr ⟨hx.1.2, hx.2⟩⟩
      · refine M.opt1NoCBottom_off_zone hpath
          (Finset.erase_subset n st.remaining) hgeom.bottomSegment ?_
          hmono.noBottom
        exact fun b hb hbS =>
          Finset.mem_erase.mpr ⟨fun hEq => hz (hEq ▸ hb), hbS⟩
  cases hstep with
  | detach _ => exact ⟨hmono.noTop, hmono.noBottom⟩
  | above _ _ _ =>
      have h := hbulk C.above
        (fun a ha => (opt1_upZone_not_mem_cuts C hgeom ha).1)
        (fun a ha => (opt1_downZone_not_mem_cuts C hgeom ha).1)
      exact ⟨h.1, h.2⟩
  | below _ _ _ =>
      have h := hbulk C.below
        (fun a ha => (opt1_upZone_not_mem_cuts C hgeom ha).2.1)
        (fun a ha => (opt1_downZone_not_mem_cuts C hgeom ha).2.1)
      exact ⟨h.1, h.2⟩
  | outside _ _ _ =>
      have h := hbulk C.outside
        (fun a ha => (opt1_upZone_not_mem_cuts C hgeom ha).2.2.1)
        (fun a ha => (opt1_downZone_not_mem_cuts C hgeom ha).2.2.1)
      exact ⟨h.1, h.2⟩
  | @sweepCut n _ hn hdeg =>
      have h := herase n hn hdeg
      exact ⟨h.1, h.2⟩
  | sweepStop _ _ => exact ⟨hmono.noTop, hmono.noBottom⟩
  | isolated _ _ _ =>
      have h := hbulk C.isolated
        (fun a ha => (opt1_upZone_not_mem_cuts C hgeom ha).2.2.2)
        (fun a ha => (opt1_downZone_not_mem_cuts C hgeom ha).2.2.2)
      exact ⟨h.1, h.2⟩
  | @closingCut n _ hn hdeg =>
      have h := herase n hn hdeg
      exact ⟨h.1, h.2⟩
  | closingStop _ _ => exact ⟨hmono.noTop, hmono.noBottom⟩

/-- The fixed-end invariant travels along an execution of Option 1. -/
theorem opt1_monoInvariant_of_reaches (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {C : M.Opt1Setup}
    (hgeom : M.Opt1Geometry C) {st fin : Opt1State M}
    (hreach : M.Opt1Reaches C st fin) (hmono : M.Opt1MonoInvariant C st) :
    M.Opt1MonoInvariant C fin := by
  induction hreach with
  | refl => exact hmono
  | tail _ hstep ih =>
      obtain ⟨A, hA⟩ := hstep
      exact Opt1Step.opt1MonoInvariant M hpath hacyclic hreg htop hbottom
        hgeom hA ih

/-! ## What Option 1 leaves behind -/

/-- From the deg-2 loop of Option 1(ii) onwards, everything that Option 1(i)
and the first clause of Option 1(ii) cut has already been cut. -/
theorem opt1_cuts_subset_cutSoFar (C : M.Opt1Setup) {s : Opt1Stage}
    (hs : s = .sweep ∨ s = .cutIsolated ∨ s = .closingSweep ∨
      s = .finished) :
    C.above ∪ C.below ∪ C.outside ⊆ C.cutSoFar s := by
  classical
  rcases hs with h | h | h | h <;> subst h <;> simp only [Opt1Setup.cutSoFar]
  · exact Finset.Subset.refl _
  · exact Finset.Subset.refl _
  · exact Finset.subset_union_left
  · exact Finset.subset_union_left

/-- **Definition 12.14, Option 1**: from the deg-2 loop of (ii) onwards the
surviving molecule is contained in `M~_{zetaU} u M~_{zetaD} u Y`. -/
theorem opt1_remaining_subset_band (C : M.Opt1Setup) {st : Opt1State M}
    (hinv : M.Opt1Invariant C st)
    (hs : st.stage = .sweep ∨ st.stage = .cutIsolated ∨
      st.stage = .closingSweep ∨ st.stage = .finished) :
    st.remaining ⊆ C.band := by
  classical
  refine opt1_subset_band C fun a ha => ?_
  have h := hinv.subset ha
  rw [Finset.mem_sdiff] at h ⊢
  exact ⟨h.1, fun hc => h.2 (opt1_cuts_subset_cutSoFar C hs hc)⟩

/-- **Proposition 12.15(3), first sentence**, printed page 147, verbatim:

> "If `zetaD` exists, then after Option 1, the molecule `M_UD` consists of
> parts of `M~_{zetaU}`, parts of `M~_{zetaD}`, and `Y`."

The molecule that the execution of Option 1 leaves behind is exactly the union
of the surviving parts of `M~_{zetaU}`, of `M~_{zetaD}` and of `Y`. -/
theorem opt1_terminal_remaining_eq (C : M.Opt1Setup) {st : Opt1State M}
    (hinv : M.Opt1Invariant C st) (hs : st.stage = .finished) :
    st.remaining =
      st.remaining ∩ C.refinement.atomsAtThin C.zetaU ∪
        st.remaining ∩ C.refinement.atomsAtThin C.zetaD ∪
        st.remaining ∩ C.Ycomp := by
  classical
  have hband := opt1_remaining_subset_band C hinv
    (Or.inr (Or.inr (Or.inr hs)))
  ext a
  constructor
  · intro ha
    have h := hband ha
    rw [Opt1Setup.band, Finset.mem_union, Finset.mem_union] at h
    rcases h with (h | h) | h
    · exact Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨ha, h⟩))
    · exact Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨ha, h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨ha, h⟩)
  · intro ha
    rw [Finset.mem_union, Finset.mem_union] at ha
    rcases ha with (h | h) | h <;> exact (Finset.mem_inter.mp h).1

/-- **Definition 12.14, Option 1, run to the end.**  There is a legal
execution of Option 1 from the whole refined molecule whose final
configuration has performed the whole printed cutting sequence, carries the
bookkeeping invariant and, given that the two zones carried no relevant fixed
end before Option 1 started, carries the fixed-end invariant as well. -/
theorem opt1_exists_terminal_state (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {C : M.Opt1Setup}
    (hgeom : M.Opt1Geometry C)
    (hTopInit : M.NoCTopFixedEndIn C.refinement.survivors
      (C.refinement.survivors ∩ C.upZone))
    (hBottomInit : M.NoCBottomFixedEndIn C.refinement.survivors
      (C.refinement.survivors ∩ C.downZone)) :
    ∃ fin : Opt1State M, M.Opt1Reaches C (opt1Start C) fin ∧
      fin.stage = .finished ∧ M.Opt1Invariant C fin ∧
      M.Opt1MonoInvariant C fin := by
  obtain ⟨fin, hreach, hstage⟩ :=
    M.opt1_exists_terminal_run_initial hacyclic C
  refine ⟨fin, hreach, hstage, opt1_invariant_of_reaches hreach
    (opt1_invariant_start C), ?_⟩
  exact opt1_monoInvariant_of_reaches M hpath hacyclic hreg htop hbottom hgeom
    hreach ⟨hTopInit, hBottomInit⟩

/-! ## A union of components of a forest is a forest -/

/-- A set closed under bonds inside `A` is a union of components of `A`:
connectivity inside `A` cannot leave it. -/
theorem opt1_mem_of_sameBondComponent (M : RawIncidence)
    {A S : Finset M.Atom}
    (hclosed : ∀ a ∈ S, ∀ b ∈ A, M.BondAdjacent a b → b ∈ S)
    {x y : M.AtomIn A} (h : M.SameBondComponentWithin A x y) :
    (x.1 ∈ S ↔ y.1 ∈ S) := by
  induction h with
  | rel a b hab =>
      exact ⟨fun ha => hclosed a.1 ha b.1 b.2 hab,
        fun hb => hclosed b.1 hb a.1 a.2 (M.bondAdjacent_symm hab)⟩
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Inside a set closed under bonds, connectivity within `A` is already
connectivity within the set. -/
theorem opt1_sameBondComponent_restrict (M : RawIncidence)
    {A S : Finset M.Atom}
    (hclosed : ∀ a ∈ S, ∀ b ∈ A, M.BondAdjacent a b → b ∈ S)
    {x y : M.AtomIn A} (h : M.SameBondComponentWithin A x y) :
    ∀ (hx : x.1 ∈ S) (hy : y.1 ∈ S),
      M.SameBondComponentWithin S ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
  induction h with
  | rel _ _ hab => exact fun _ _ => Relation.EqvGen.rel _ _ hab
  | refl _ => exact fun _ _ => Relation.EqvGen.refl _
  | symm _ _ _ ih => exact fun hx hy => Relation.EqvGen.symm _ _ (ih hy hx)
  | trans _ b _ hab _ ih₁ ih₂ =>
      intro hx hy
      have hb : b.1 ∈ S :=
        (M.opt1_mem_of_sameBondComponent hclosed hab).mp hx
      exact Relation.EqvGen.trans _ _ _ (ih₁ hx hb) (ih₂ hb hy)

/-- Splitting a set along a union of its components splits the component
count. -/
theorem opt1_componentNumber_add_le (M : RawIncidence) {A S : Finset M.Atom}
    (hSA : S ⊆ A)
    (hclosed : ∀ a ∈ S, ∀ b ∈ A, M.BondAdjacent a b → b ∈ S) :
    M.bondComponentNumber S + M.bondComponentNumber (A \ S) ≤
      M.bondComponentNumber A := by
  classical
  have hkey : ∀ (X : Finset M.Atom) (hXA : X ⊆ A) (c : M.BondComponent X),
      M.forestUnionInclComponent hXA c =
        M.atomBondComponent A
          ⟨(M.bondComponentRepresentative X c).1,
            hXA (M.bondComponentRepresentative X c).2⟩ := fun _ _ _ => rfl
  have hrep : ∀ (X : Finset M.Atom) (c : M.BondComponent X),
      M.atomBondComponent X (M.bondComponentRepresentative X c) = c :=
    fun X c => Quotient.out_eq c
  have hinj : Function.Injective
      (fun c : M.BondComponent S ⊕ M.BondComponent (A \ S) =>
        match c with
        | Sum.inl cS => M.forestUnionInclComponent hSA cS
        | Sum.inr cT => M.forestUnionInclComponent Finset.sdiff_subset cT) := by
    have hcross : ∀ (cS : M.BondComponent S) (cT : M.BondComponent (A \ S)),
        M.forestUnionInclComponent hSA cS ≠
          M.forestUnionInclComponent (Finset.sdiff_subset (s := A) (t := S))
            cT := by
      intro cS cT hEq
      rw [hkey, hkey] at hEq
      have hsame := (M.bondComponentMk_eq_iff A _ _).mp hEq
      have hmem := (M.opt1_mem_of_sameBondComponent hclosed hsame).mp
        (M.bondComponentRepresentative S cS).2
      exact (Finset.mem_sdiff.mp
        (M.bondComponentRepresentative (A \ S) cT).2).2 hmem
    intro c c' hEq
    match c, c' with
    | Sum.inl cS, Sum.inl cS' =>
        simp only at hEq
        rw [hkey, hkey] at hEq
        have hsame := (M.bondComponentMk_eq_iff A _ _).mp hEq
        have hres := M.opt1_sameBondComponent_restrict hclosed hsame
          (M.bondComponentRepresentative S cS).2
          (M.bondComponentRepresentative S cS').2
        refine congrArg Sum.inl ?_
        calc cS
            = M.atomBondComponent S (M.bondComponentRepresentative S cS) :=
              (hrep S cS).symm
          _ = M.atomBondComponent S (M.bondComponentRepresentative S cS') :=
              (M.bondComponentMk_eq_iff S _ _).mpr hres
          _ = cS' := hrep S cS'
    | Sum.inl cS, Sum.inr cT => exact absurd hEq (hcross cS cT)
    | Sum.inr cT, Sum.inl cS => exact absurd hEq.symm (hcross cS cT)
    | Sum.inr cT, Sum.inr cT' =>
        simp only at hEq
        rw [hkey, hkey] at hEq
        have hsame := (M.bondComponentMk_eq_iff A _ _).mp hEq
        have hclosed' : ∀ a ∈ A \ S, ∀ b ∈ A, M.BondAdjacent a b →
            b ∈ A \ S := by
          intro a ha b hb hab
          refine Finset.mem_sdiff.mpr ⟨hb, fun hbS => ?_⟩
          exact (Finset.mem_sdiff.mp ha).2
            (hclosed b hbS a (Finset.mem_sdiff.mp ha).1
              (M.bondAdjacent_symm hab))
        have hres := M.opt1_sameBondComponent_restrict hclosed' hsame
          (M.bondComponentRepresentative (A \ S) cT).2
          (M.bondComponentRepresentative (A \ S) cT').2
        refine congrArg Sum.inr ?_
        calc cT
            = M.atomBondComponent (A \ S)
                (M.bondComponentRepresentative (A \ S) cT) := (hrep _ cT).symm
          _ = M.atomBondComponent (A \ S)
                (M.bondComponentRepresentative (A \ S) cT') :=
              (M.bondComponentMk_eq_iff (A \ S) _ _).mpr hres
          _ = cT' := hrep _ cT'
  have hle := Nat.card_le_card_of_injective _ hinj
  have hsum : Nat.card (M.BondComponent S ⊕ M.BondComponent (A \ S)) =
      Nat.card (M.BondComponent S) + Nat.card (M.BondComponent (A \ S)) :=
    Nat.card_sum
  have hS : M.bondComponentNumber S = Nat.card (M.BondComponent S) := by
    rw [bondComponentNumber, Nat.card_eq_fintype_card]
  have hT : M.bondComponentNumber (A \ S) =
      Nat.card (M.BondComponent (A \ S)) := by
    rw [bondComponentNumber, Nat.card_eq_fintype_card]
  have hAcard : M.bondComponentNumber A = Nat.card (M.BondComponent A) := by
    rw [bondComponentNumber, Nat.card_eq_fintype_card]
  omega

/-- **A union of components of a forest is a forest.**  This is the printed
"each component of `M~_{zetaD}` is also a tree" in the form it is used: both
the components added to `M_U` and the components left in `M_D` are forests
because `M~_{zetaD}` is. -/
theorem opt1_isForestIn_of_componentClosed (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A S : Finset M.Atom} (hSA : S ⊆ A)
    (hclosed : ∀ a ∈ S, ∀ b ∈ A, M.BondAdjacent a b → b ∈ S)
    (hA : M.IsForestIn hbond A) : M.IsForestIn hbond S := by
  classical
  have hdisj : Disjoint S (A \ S) := Finset.disjoint_sdiff
  have hunion : S ∪ A \ S = A := Finset.union_sdiff_of_subset hSA
  have hcross : M.forestUnionCrossing hbond S (A \ S) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    rw [M.forestUnion_mem_crossing_iff hbond hdisj] at he
    rcases he with ⟨hp, hc⟩ | ⟨hp, hc⟩
    · exact (Finset.mem_sdiff.mp hc).2
        (hclosed _ hp _ (Finset.mem_sdiff.mp hc).1
          (Or.inl ⟨e.1, hbond.parentVia_endpoints e⟩))
    · exact (Finset.mem_sdiff.mp hp).2
        (hclosed _ hc _ (Finset.mem_sdiff.mp hp).1
          (Or.inr ⟨e.1, hbond.parentVia_endpoints e⟩))
  have hid := M.forestUnion_recollisionNumber_eq hbond hdisj
  rw [hunion, hcross, Finset.card_empty] at hid
  have hcomp := M.opt1_componentNumber_add_le hSA hclosed
  have h1 := M.recollisionNumber_nonneg hbond S
  have h2 := M.recollisionNumber_nonneg hbond (A \ S)
  rw [IsForestIn] at hA ⊢
  push_cast at hid
  omega

/-! ## The sets `M_U` and `M_D` of Proposition 12.15(3) -/

namespace Opt1Setup

/-- The surviving part of `M~_{zetaD}`. -/
def downPart (C : M.Opt1Setup) (state : Finset M.Atom) : Finset M.Atom :=
  state ∩ C.refinement.atomsAtThin C.zetaD

/-- The printed `M~_{zetaU} u Y`. -/
def upTarget (C : M.Opt1Setup) : Finset M.Atom :=
  C.refinement.atomsAtThin C.zetaU ∪ C.Ycomp

/-- "all the components in `M~_{zetaD}` that are full (after Option 1) and
have exactly one bond connecting to `M~_{zetaU} u Y`". -/
noncomputable def addedPart (C : M.Opt1Setup) (state : Finset M.Atom) :
    Finset M.Atom :=
  M.udFullOneBondPart C.hbond (C.downPart state) C.upTarget state

/-- **Proposition 12.15(3)**: the set `M_U`. -/
noncomputable def upSet (C : M.Opt1Setup) (state : Finset M.Atom) :
    Finset M.Atom :=
  M.udUpSet C.hbond C.refinement C.zetaD C.zetaU C.Ycomp state

/-- **Proposition 12.15(3)**: the set `M_D := M_UD \ M_U`. -/
noncomputable def downSet (C : M.Opt1Setup) (state : Finset M.Atom) :
    Finset M.Atom :=
  M.udDownSet C.hbond C.refinement C.zetaD C.zetaU C.Ycomp state

end Opt1Setup

/-- `M_U` is the surviving part of `M~_{zetaU} u Y` together with the full
one-bond components of `M~_{zetaD}`. -/
theorem opt1_upSet_eq (C : M.Opt1Setup) (state : Finset M.Atom) :
    C.upSet state = state ∩ C.upTarget ∪ C.addedPart state := rfl

/-- Membership in the set of full one-bond components. -/
theorem opt1_mem_udFullOneBondPart (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (D W state : Finset M.Atom)
    (a : M.Atom) :
    a ∈ M.udFullOneBondPart hbond D W state ↔ ∃ ha : a ∈ D,
      (∀ b ∈ M.componentOfAtomIn D ⟨a, ha⟩, M.degreeIn state b = 4) ∧
        (M.udIntactBondsBetween hbond state (M.componentOfAtomIn D ⟨a, ha⟩)
          W).card = 1 := by
  classical
  simp [udFullOneBondPart]

/-- An atom of a full component has degree four in the cut state. -/
theorem opt1_degreeIn_four_of_mem_fullOneBondPart (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {D W state : Finset M.Atom}
    {a : M.Atom} (ha : a ∈ M.udFullOneBondPart hbond D W state) :
    M.degreeIn state a = 4 := by
  classical
  obtain ⟨haD, hfull, -⟩ :=
    (M.opt1_mem_udFullOneBondPart hbond D W state a).mp ha
  exact hfull a (M.mem_componentOfAtomIn_self D ⟨a, haD⟩)

/-- The set of full one-bond components is a union of components: it contains
every atom connected to one of its atoms. -/
theorem opt1_mem_fullOneBondPart_of_sameComponent (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {D W state : Finset M.Atom}
    {a b : M.Atom} (haD : a ∈ D) (hbD : b ∈ D)
    (ha : a ∈ M.udFullOneBondPart hbond D W state)
    (hsame : M.SameBondComponentWithin D ⟨b, hbD⟩ ⟨a, haD⟩) :
    b ∈ M.udFullOneBondPart hbond D W state := by
  classical
  obtain ⟨haD', hfull, hcard⟩ :=
    (M.opt1_mem_udFullOneBondPart hbond D W state a).mp ha
  have hEq : M.componentOfAtomIn D ⟨b, hbD⟩ =
      M.componentOfAtomIn D ⟨a, haD'⟩ := by
    unfold componentOfAtomIn
    exact congrArg (M.componentOfClass D)
      ((M.bondComponentMk_eq_iff D ⟨b, hbD⟩ ⟨a, haD'⟩).mpr hsame)
  refine (M.opt1_mem_udFullOneBondPart hbond D W state b).mpr ⟨hbD, ?_, ?_⟩
  · rw [hEq]; exact hfull
  · rw [hEq]; exact hcard

/-- The full one-bond components are closed under bonds inside the surviving
part of `M~_{zetaD}`. -/
theorem opt1_fullOneBondPart_componentClosed (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {D W state : Finset M.Atom} :
    ∀ a ∈ M.udFullOneBondPart hbond D W state, ∀ b ∈ D,
      M.BondAdjacent a b → b ∈ M.udFullOneBondPart hbond D W state := by
  intro a ha b hb hadj
  have haD := M.ud_udFullOneBondPart_subset hbond D W state ha
  exact M.opt1_mem_fullOneBondPart_of_sameComponent hbond haD hb ha
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hadj))

/-! ## The two thin layers and `Y` are pairwise disjoint -/

/-- No atom of `Y` lies in `M~_{zetaU}` or in `M~_{zetaD}`. -/
theorem opt1_ycomp_not_mem_thin (C : M.Opt1Setup) (hgeom : M.Opt1Geometry C)
    {a : M.Atom} (ha : a ∈ C.Ycomp) :
    a ∉ C.refinement.atomsAtThin C.zetaU ∧
      a ∉ C.refinement.atomsAtThin C.zetaD := by
  have hIoo := hgeom.ycomp_subset ha
  rw [C.refinement.mem_atomsThinIoo] at hIoo
  constructor <;> rw [C.refinement.mem_atomsAtThin] <;> rintro ⟨-, hEq⟩
  · rw [hEq] at hIoo
    exact ThinLayer.lt_irrefl _ hIoo.2.2
  · rw [hEq] at hIoo
    exact ThinLayer.lt_irrefl _ hIoo.2.1

/-- The two selected thin layers are disjoint. -/
theorem opt1_thin_disjoint (C : M.Opt1Setup) (hgeom : M.Opt1Geometry C)
    {a : M.Atom} (ha : a ∈ C.refinement.atomsAtThin C.zetaD) :
    a ∉ C.refinement.atomsAtThin C.zetaU := by
  rw [C.refinement.mem_atomsAtThin] at ha
  rw [C.refinement.mem_atomsAtThin]
  rintro ⟨-, hEq⟩
  rw [ha.2] at hEq
  exact ThinLayer.lt_irrefl _ (hEq ▸ hgeom.zeta_lt)

/-- An atom of the surviving part of `M~_{zetaD}` is not in
`M~_{zetaU} u Y`. -/
theorem opt1_downPart_not_mem_upTarget (C : M.Opt1Setup)
    (hgeom : M.Opt1Geometry C) {state : Finset M.Atom} {a : M.Atom}
    (ha : a ∈ C.downPart state) : a ∉ C.upTarget := by
  rw [Opt1Setup.downPart, Finset.mem_inter] at ha
  rw [Opt1Setup.upTarget, Finset.mem_union]
  rintro (hU | hY)
  · exact opt1_thin_disjoint C hgeom ha.2 hU
  · exact (opt1_ycomp_not_mem_thin C hgeom hY).2 ha.2

/-- **Proposition 12.15(3)**: `M_D` is exactly the surviving part of
`M~_{zetaD}` with the full one-bond components removed. -/
theorem opt1_downSet_eq (C : M.Opt1Setup) (hgeom : M.Opt1Geometry C)
    {state : Finset M.Atom} (hstate : state ⊆ C.band) :
    C.downSet state = C.downPart state \ C.addedPart state := by
  classical
  ext a
  rw [Opt1Setup.downSet, udDownSet, Finset.mem_sdiff, Finset.mem_sdiff,
    Opt1Setup.downPart, Finset.mem_inter]
  constructor
  · rintro ⟨hstate', hnot⟩
    have hnotU : a ∉ state ∩ C.upTarget := fun h =>
      hnot (Finset.mem_union_left _ h)
    have hnotT : a ∉ C.upTarget := fun h =>
      hnotU (Finset.mem_inter.mpr ⟨hstate', h⟩)
    have hband := hstate hstate'
    rw [Opt1Setup.band, Finset.mem_union, Finset.mem_union] at hband
    refine ⟨⟨hstate', ?_⟩, fun h => hnot (Finset.mem_union_right _ h)⟩
    rcases hband with (h | h) | h
    · exact absurd (Finset.mem_union_left _ h) hnotT
    · exact h
    · exact absurd (Finset.mem_union_right _ h) hnotT
  · rintro ⟨⟨hstate', hthin⟩, hnot⟩
    refine ⟨hstate', ?_⟩
    rw [udUpSet, Finset.mem_union]
    rintro (h | h)
    · exact opt1_downPart_not_mem_upTarget C hgeom
        (Finset.mem_inter.mpr ⟨hstate', hthin⟩) (Finset.mem_inter.mp h).2
    · exact hnot h

/-! ## Proposition 12.15(3a): the forest clauses -/

/-- **A subset of a forest is a forest.**

The circuit rank of Definition 3.13 is monotone under inclusion
(`def128_recollisionNumber_subset_le`) and nonnegative
(`recollisionNumber_nonneg`), both being Remark 3.14, so a subset of a set of
vanishing circuit rank again has vanishing circuit rank.  This is what
carries the printed forest inputs, which are facts about the molecule before
Option 1 runs, to the parts of those sets that the run leaves behind. -/
theorem opt1_isForestIn_of_subset (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A B : Finset M.Atom} (hAB : A ⊆ B)
    (hB : M.IsForestIn hbond B) : M.IsForestIn hbond A := by
  have hmono := M.def128_recollisionNumber_subset_le hbond hAB
  have hnonneg := M.recollisionNumber_nonneg hbond A
  rw [IsForestIn] at hB ⊢
  omega

/-- **Proposition 12.15(3a), the forest clause for `M_U`.**

The printed argument of page 148: "the forest property is preserved because
each component of `Y` is a tree, and each component of `M~_{zetaD}` is also a
tree, and each component of `Y` has exactly one bond connecting to
`M~_{zetaU}`", and, for the second attachment, "adding to `M~_{zetaU} u Y` a
full component in `M~_{zetaD}` that has only one bond connecting to
`M~_{zetaU} u Y`".

`huniqY` and `huniqA` are those two one-bond clauses in the structural form
`ForestUnionUniqueAttachment` of `ForestUnion.lean`: each component of the
attached part carries at most one bond joining it to the part it is attached
to.  Footnote 15 of printed page 148 is what supplies the first of them for
`Y`; it is assumed here, see the gap list in the module header.  The forest
conclusion is `forestUnion_isForestIn`, which proves the printed implication
from that structure; the numeric merge count it yields is not assumed. -/
theorem opt1_upSet_isForestIn (M : RawIncidence) {C : M.Opt1Setup}
    (hgeom : M.Opt1Geometry C) {state : Finset M.Atom}
    (hforestU : M.IsForestIn C.hbond
      (state ∩ C.refinement.atomsAtThin C.zetaU))
    (hforestY : M.IsForestIn C.hbond (state ∩ C.Ycomp))
    (hforestA : M.IsForestIn C.hbond (C.addedPart state))
    (huniqY : M.ForestUnionUniqueAttachment C.hbond (state ∩ C.Ycomp)
      (state ∩ C.refinement.atomsAtThin C.zetaU))
    (huniqA : M.ForestUnionUniqueAttachment C.hbond (C.addedPart state)
      (state ∩ C.refinement.atomsAtThin C.zetaU ∪ state ∩ C.Ycomp)) :
    M.IsForestIn C.hbond (C.upSet state) := by
  classical
  have hdisj1 : Disjoint (state ∩ C.Ycomp)
      (state ∩ C.refinement.atomsAtThin C.zetaU) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    exact (opt1_ycomp_not_mem_thin C hgeom (Finset.mem_inter.mp ha).2).1
      (Finset.mem_inter.mp hb).2
  have hfirst : M.IsForestIn C.hbond
      (state ∩ C.refinement.atomsAtThin C.zetaU ∪ state ∩ C.Ycomp) := by
    rw [Finset.union_comm (state ∩ C.refinement.atomsAtThin C.zetaU)
      (state ∩ C.Ycomp)]
    exact M.forestUnion_isForestIn C.hbond hdisj1 hforestY hforestU huniqY
  have hdisj2 : Disjoint (C.addedPart state)
      (state ∩ C.refinement.atomsAtThin C.zetaU ∪ state ∩ C.Ycomp) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    have haD : a ∈ C.downPart state :=
      M.ud_udFullOneBondPart_subset C.hbond _ _ _ ha
    refine opt1_downPart_not_mem_upTarget C hgeom haD ?_
    rw [Opt1Setup.upTarget, Finset.mem_union]
    rcases Finset.mem_union.mp hb with h | h
    · exact Or.inl (Finset.mem_inter.mp h).2
    · exact Or.inr (Finset.mem_inter.mp h).2
  have hsecond := M.forestUnion_isForestIn C.hbond hdisj2 hforestA hfirst
    huniqA
  rw [opt1_upSet_eq, Opt1Setup.upTarget, Finset.inter_union_distrib_left,
    Finset.union_comm (state ∩ C.refinement.atomsAtThin C.zetaU ∪
      state ∩ C.Ycomp) (C.addedPart state)]
  exact hsecond

/-- **Proposition 12.15(3a), the forest clause for the components added to
`M_U`.**  They are a union of components of the surviving part of
`M~_{zetaD}`, which is a forest. -/
theorem opt1_addedPart_isForestIn (M : RawIncidence) {C : M.Opt1Setup}
    {state : Finset M.Atom}
    (hforestD : M.IsForestIn C.hbond (C.downPart state)) :
    M.IsForestIn C.hbond (C.addedPart state) :=
  M.opt1_isForestIn_of_componentClosed C.hbond
    (M.ud_udFullOneBondPart_subset C.hbond _ _ _)
    (M.opt1_fullOneBondPart_componentClosed C.hbond) hforestD

/-- **Proposition 12.15(3a), the forest clause for `M_D`.**  `M_D` is what is
left of the surviving part of `M~_{zetaD}` after removing a union of its
components, so it is again a union of components of a forest. -/
theorem opt1_downSet_isForestIn (M : RawIncidence) {C : M.Opt1Setup}
    (hgeom : M.Opt1Geometry C) {state : Finset M.Atom}
    (hstate : state ⊆ C.band)
    (hforestD : M.IsForestIn C.hbond (C.downPart state)) :
    M.IsForestIn C.hbond (C.downSet state) := by
  classical
  rw [opt1_downSet_eq C hgeom hstate]
  refine M.opt1_isForestIn_of_componentClosed C.hbond Finset.sdiff_subset
    ?_ hforestD
  intro a ha b hb hadj
  refine Finset.mem_sdiff.mpr ⟨hb, fun hbA => ?_⟩
  exact (Finset.mem_sdiff.mp ha).2
    (M.opt1_fullOneBondPart_componentClosed C.hbond b hbA a
      (Finset.mem_sdiff.mp ha).1 (M.bondAdjacent_symm hadj))

/-! ## Proposition 12.15(3a): the remaining structural clauses -/

/-- An atom of degree four in a cut state carries no fixed end at all. -/
theorem opt1_portForm_ne_fixed_of_degreeIn_four (M : RawIncidence)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S : Finset M.Atom} {a : M.Atom} (hdeg : M.degreeIn S a = 4)
    {p : M.Port} (hp : M.portAtom p = a) :
    M.portForm S p ≠ .nonemptyEnd .fixed := by
  classical
  intro hfix
  have hmem : p ∈ M.fixedPortsIn S a :=
    (M.mem_fixedPortsIn S a p).mpr ⟨hp, hfix⟩
  have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom S a
  have hpos : 0 < (M.fixedPortsIn S a).card := Finset.card_pos.mpr ⟨p, hmem⟩
  omega

/-- `M_U` and `M_D` together are the molecule `M_UD` that Option 1 leaves. -/
theorem opt1_upSet_union_downSet (C : M.Opt1Setup) (state : Finset M.Atom) :
    C.upSet state ∪ C.downSet state = state :=
  M.ud_udUpSet_union_udDownSet C.hbond C.refinement C.zetaD C.zetaU C.Ycomp
    state

/-- **Proposition 12.15(3a)**: "`M_U` ... has no C-top ... fixed end".  At the
atoms of `M~_{zetaU} u Y` this is the fixed-end invariant of the execution; at
the full components of `M~_{zetaD}` added to `M_U` it holds because all their
atoms have degree four. -/
theorem opt1_upSet_noCTopFixedEnd (M : RawIncidence)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {C : M.Opt1Setup} {state : Finset M.Atom}
    (hmono : M.NoCTopFixedEndIn state (state ∩ C.upZone)) :
    M.NoCTopFixedEndIn state (C.upSet state) := by
  classical
  intro p hp hC hside
  rw [opt1_upSet_eq, Finset.mem_union] at hp
  rcases hp with h | h
  · rw [Finset.mem_inter, Opt1Setup.upTarget, Finset.mem_union] at h
    refine hmono p (Finset.mem_inter.mpr ⟨h.1, ?_⟩) hC hside
    rw [Opt1Setup.upZone, Finset.mem_union]
    exact h.2.symm
  · exact M.opt1_portForm_ne_fixed_of_degreeIn_four htop hbottom
      (M.opt1_degreeIn_four_of_mem_fullOneBondPart C.hbond h) rfl

/-- `M_D` is part of the surviving `Y u V`, on which the execution keeps the
C-bottom clause. -/
theorem opt1_downSet_subset_downZone (C : M.Opt1Setup)
    (hgeom : M.Opt1Geometry C) {st : Opt1State M}
    (hinv : M.Opt1Invariant C st) (hs : st.stage = .finished) :
    C.downSet st.remaining ⊆ st.remaining ∩ C.downZone := by
  classical
  have hband := opt1_remaining_subset_band C hinv
    (Or.inr (Or.inr (Or.inr hs)))
  intro a ha
  rw [opt1_downSet_eq C hgeom hband, Finset.mem_sdiff, Opt1Setup.downPart,
    Finset.mem_inter] at ha
  refine Finset.mem_inter.mpr ⟨ha.1.1, ?_⟩
  rw [Opt1Setup.downZone, Finset.mem_union]
  refine Or.inr ?_
  have hcut := hinv.subset ha.1.1
  rw [Finset.mem_sdiff, hs] at hcut
  simp only [Opt1Setup.cutSoFar] at hcut
  have hiso : a ∉ C.isolated := fun h => hcut.2 (Finset.mem_union_right _ h)
  rw [Opt1Setup.isolated, Finset.mem_sdiff, not_and_or, not_not] at hiso
  rcases hiso with h | h
  · exact absurd ha.1.2 h
  · exact h

/-- **Proposition 12.15(3a)**: "`M_D` ... has no ... C-bottom fixed end". -/
theorem opt1_downSet_noCBottomFixedEnd (C : M.Opt1Setup)
    (hgeom : M.Opt1Geometry C) {st : Opt1State M}
    (hinv : M.Opt1Invariant C st) (hmono : M.Opt1MonoInvariant C st)
    (hs : st.stage = .finished) :
    M.NoCBottomFixedEndIn st.remaining (C.downSet st.remaining) :=
  hmono.noBottom.mono (opt1_downSet_subset_downZone C hgeom hinv hs)

/-- **Proposition 12.15(3a)**: "No atom in `M_D` is a parent of any atom in
`M_U`."  For the atoms of `M~_{zetaU} u Y` this is the thin-layer order; for
the components of `M~_{zetaD}` added to `M_U` it is that a bond inside
`M~_{zetaD}` cannot join two different components of it. -/
theorem opt1_downSet_not_parent_upSet (M : RawIncidence) {C : M.Opt1Setup}
    (hgeom : M.Opt1Geometry C) {state : Finset M.Atom}
    (hstate : state ⊆ C.band) :
    ∀ d ∈ C.downSet state, ∀ u ∈ C.upSet state, ¬ M.Parent d u := by
  classical
  intro d hd u hu hparent
  rw [opt1_downSet_eq C hgeom hstate, Finset.mem_sdiff] at hd
  have hdD : d ∈ C.downPart state := hd.1
  have hthinD : C.refinement.thinLayer d = C.zetaD := by
    have h := (Finset.mem_inter.mp hdD).2
    rw [C.refinement.mem_atomsAtThin] at h
    exact h.2
  rw [opt1_upSet_eq, Finset.mem_union] at hu
  rcases hu with h | h
  · rw [Finset.mem_inter, Opt1Setup.upTarget, Finset.mem_union] at h
    have hle := hgeom.parentThin d u hparent
    rw [hthinD] at hle
    rcases h.2 with hU | hY
    · rw [C.refinement.mem_atomsAtThin] at hU
      rw [hU.2] at hle
      exact ThinLayer.lt_irrefl _ (ThinLayer.lt_of_lt_of_le hgeom.zeta_lt hle)
    · have hIoo := hgeom.ycomp_subset hY
      rw [C.refinement.mem_atomsThinIoo] at hIoo
      exact ThinLayer.lt_irrefl _ (ThinLayer.lt_of_lt_of_le hIoo.2.1 hle)
  · exact hd.2 (M.opt1_fullOneBondPart_componentClosed C.hbond u h d hdD
      (Or.inr hparent))

/-! ## Proposition 12.15(3a) for the molecule the execution leaves -/

/-- **Proposition 12.15(3a)**, printed page 147, verbatim:

> "(a) Each of `M_U` and `M_D` is a forest and has no deg 2 atoms.  No atom in
> `M_D` is a parent of any atom in `M_U`, and `M_U` (resp. `M_D`) has no C-top
> (resp. C-bottom) fixed end."

Every clause is discharged for the sets `M_U` and `M_D` that Proposition
12.15(3) defines from the molecule the execution of Option 1 leaves behind:
the no-deg-2 clauses from the terminating deg-2 loop, the two fixed-end
clauses from the fixed-end invariant, the parenthood clause from the
thin-layer order and the forest clauses from `forestUnion_isForestIn`.

The hypotheses are the printed inputs, all of them read on the molecule
BEFORE Option 1 runs: the forest facts "each of `M~_{zetaU}` and `M~_{zetaD}`
is a forest ... by layer refining" and "each component of `Y` is a tree",
from which the forest property of what the run leaves of those sets follows
by `opt1_isForestIn_of_subset`; and the two one-bond clauses of page 148 in
the structural form `ForestUnionUniqueAttachment`, the first of them being
what footnote 15 of that page supplies.  The one-bond clauses are assumed,
not proved; see the gap list in the module header. -/
noncomputable def opt1UDMolecule (M : RawIncidence)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C) {st : Opt1State M}
    (hinv : M.Opt1Invariant C st) (hmono : M.Opt1MonoInvariant C st)
    (hs : st.stage = .finished)
    (hforestU : M.IsForestIn C.hbond (C.refinement.atomsAtThin C.zetaU))
    (hforestY : M.IsForestIn C.hbond C.Ycomp)
    (hforestD : M.IsForestIn C.hbond (C.refinement.atomsAtThin C.zetaD))
    (huniqY : M.ForestUnionUniqueAttachment C.hbond
      (st.remaining ∩ C.Ycomp)
      (st.remaining ∩ C.refinement.atomsAtThin C.zetaU))
    (huniqA : M.ForestUnionUniqueAttachment C.hbond
      (C.addedPart st.remaining)
      (st.remaining ∩ C.refinement.atomsAtThin C.zetaU ∪
        st.remaining ∩ C.Ycomp)) :
    M.UDMolecule C.hbond where
  up := C.upSet st.remaining
  down := C.downSet st.remaining
  disjoint := M.ud_disjoint_udUpSet_udDownSet C.hbond C.refinement C.zetaD
    C.zetaU C.Ycomp st.remaining
  upForest := opt1_upSet_isForestIn M hgeom
    (M.opt1_isForestIn_of_subset C.hbond Finset.inter_subset_right hforestU)
    (M.opt1_isForestIn_of_subset C.hbond Finset.inter_subset_right hforestY)
    (opt1_addedPart_isForestIn M
      (M.opt1_isForestIn_of_subset C.hbond Finset.inter_subset_right
        hforestD))
    huniqY huniqA
  downForest := opt1_downSet_isForestIn M hgeom
    (opt1_remaining_subset_band C hinv (Or.inr (Or.inr (Or.inr hs))))
    (M.opt1_isForestIn_of_subset C.hbond Finset.inter_subset_right hforestD)
  upNoDegreeTwo := by
    rw [opt1_upSet_union_downSet]
    intro a ha
    exact hinv.noDegTwo hs a
      (M.ud_udUpSet_subset C.hbond C.refinement C.zetaD C.zetaU C.Ycomp
        st.remaining ha)
  downNoDegreeTwo := by
    rw [opt1_upSet_union_downSet]
    intro a ha
    exact hinv.noDegTwo hs a (Finset.sdiff_subset ha)
  downNotParentOfUp := opt1_downSet_not_parent_upSet M hgeom
    (opt1_remaining_subset_band C hinv (Or.inr (Or.inr (Or.inr hs))))
  upNoCTopFixedEnd := by
    rw [opt1_upSet_union_downSet]
    exact opt1_upSet_noCTopFixedEnd M htop hbottom hmono.noTop
  downNoCBottomFixedEnd := by
    rw [opt1_upSet_union_downSet]
    exact opt1_downSet_noCBottomFixedEnd C hgeom hinv hmono hs

/-- The carrier of the UD molecule built from the execution is exactly the
molecule `M_UD` that Option 1 leaves behind. -/
theorem opt1_udMolecule_carrier (M : RawIncidence)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C) {st : Opt1State M}
    (hinv : M.Opt1Invariant C st) (hmono : M.Opt1MonoInvariant C st)
    (hs : st.stage = .finished)
    (hforestU : M.IsForestIn C.hbond (C.refinement.atomsAtThin C.zetaU))
    (hforestY : M.IsForestIn C.hbond C.Ycomp)
    (hforestD : M.IsForestIn C.hbond (C.refinement.atomsAtThin C.zetaD))
    (huniqY : M.ForestUnionUniqueAttachment C.hbond
      (st.remaining ∩ C.Ycomp)
      (st.remaining ∩ C.refinement.atomsAtThin C.zetaU))
    (huniqA : M.ForestUnionUniqueAttachment C.hbond
      (C.addedPart st.remaining)
      (st.remaining ∩ C.refinement.atomsAtThin C.zetaU ∪
        st.remaining ∩ C.Ycomp)) :
    (opt1UDMolecule M htop hbottom hgeom hinv hmono hs hforestU hforestY
        hforestD huniqY huniqA).carrier = st.remaining :=
  opt1_upSet_union_downSet C st.remaining

/-! ## Degrees in the molecule left by Option 1 -/

/-- Every atom of a set with no C-bottom fixed end has degree at least two:
at a C-atom the fixed ends all sit on the top side, and at an O-atom each
fixed end is matched by the free end of its serial partner.  This is the
degree bound inside `two_le_degreeIn_of_monoProperty`, with (MONO) replaced by
the single clause that `M_D` satisfies. -/
theorem opt1_two_le_degreeIn (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S X : Finset M.Atom} {a : M.Atom} (ha : a ∈ S) (haX : a ∈ X)
    (hmono : M.NoCBottomFixedEndIn S X) : 2 ≤ M.degreeIn S a := by
  classical
  have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom S a
  have hle : (M.fixedPortsIn S a).card ≤ 2 := by
    cases hkind : M.atomKind a with
    | C =>
        have hsub : M.fixedPortsIn S a ⊆ M.topPortsAt a := by
          intro x hx
          rw [mem_fixedPortsIn] at hx
          refine (M.mem_topPortsAt a x).mpr ⟨hx.1, ?_⟩
          cases hsx : M.portSide x with
          | top => rfl
          | bottom =>
              exact absurd hx.2 (hmono x (hx.1 ▸ haX) (hx.1 ▸ hkind) hsx)
        calc (M.fixedPortsIn S a).card
            ≤ (M.topPortsAt a).card := Finset.card_le_card hsub
          _ = 2 := M.card_topPortsAt htop a
    | O =>
        have himage : (M.fixedPortsIn S a).image (M.serialPartner hpath) ⊆
            M.nonFixedPortsIn S a := by
          intro x hx
          rw [Finset.mem_image] at hx
          obtain ⟨y, hy, rfl⟩ := hx
          rw [mem_fixedPortsIn] at hy
          rw [mem_nonFixedPortsIn]
          refine ⟨?_, ?_⟩
          · exact (M.serialPortsAt_serialPartner hpath y).1.symm.trans hy.1
          · exact M.portForm_serialPartner_ne_fixed hpath hacyclic hreg
              (hy.1 ▸ ha) (hy.1 ▸ hkind) hy.2
        have hcardimage :
            ((M.fixedPortsIn S a).image (M.serialPartner hpath)).card =
              (M.fixedPortsIn S a).card :=
          Finset.card_image_of_injOn fun x _ y _ hEq =>
            M.serialPartner_injective hpath hacyclic hEq
        have hle' : (M.fixedPortsIn S a).card ≤ M.degreeIn S a := by
          rw [← hcardimage]
          exact Finset.card_le_card himage
        omega
  omega

/-! ## Proposition 12.15(3b), second sentence -/

/-- Every atom that Option 1 leaves in `M~_{zetaD}` lies in the set `V` of
Definition 12.14: step (iii) cut everything else. -/
theorem opt1_downPart_subset_bandV (C : M.Opt1Setup) {st : Opt1State M}
    (hinv : M.Opt1Invariant C st) (hs : st.stage = .finished) :
    C.downPart st.remaining ⊆ C.bandV := by
  classical
  intro a ha
  rw [Opt1Setup.downPart, Finset.mem_inter] at ha
  have hcut := hinv.subset ha.1
  rw [Finset.mem_sdiff, hs] at hcut
  simp only [Opt1Setup.cutSoFar] at hcut
  have hiso : a ∉ C.isolated := fun h => hcut.2 (Finset.mem_union_right _ h)
  rw [Opt1Setup.isolated, Finset.mem_sdiff, not_and_or, not_not] at hiso
  rcases hiso with h | h
  · exact absurd ha.2 h
  · exact h

/-- **Proposition 12.15(3b), second sentence, first half**, printed page 148,
verbatim:

> "each component in `M_D` must have at least one bond connecting to `M_U`
> (otherwise it would have been cut in Option 1 (iii))"

The bond meant is the one that Option 1(iii) tests for: a bond of the molecule
joining the component of the atom inside `M~_{zetaD}` to `M~_{zetaU} u Y`.
Every atom of `M_D` survived step (iii), so by the definition of the set `V`
its component carries such a bond. -/
theorem opt1_downSet_bond_to_upTarget (C : M.Opt1Setup)
    (hgeom : M.Opt1Geometry C) {st : Opt1State M}
    (hinv : M.Opt1Invariant C st) (hs : st.stage = .finished) {a : M.Atom}
    (ha : a ∈ C.downSet st.remaining) :
    ∃ hthin : a ∈ C.refinement.atomsAtThin C.zetaD,
      (M.udBondsBetween C.hbond
        (M.componentOfAtomIn (C.refinement.atomsAtThin C.zetaD) ⟨a, hthin⟩)
        C.upTarget).Nonempty := by
  classical
  have hband := opt1_remaining_subset_band C hinv
    (Or.inr (Or.inr (Or.inr hs)))
  have haD : a ∈ C.downPart st.remaining := by
    rw [opt1_downSet_eq C hgeom hband, Finset.mem_sdiff] at ha
    exact ha.1
  have hV := opt1_downPart_subset_bandV C hinv hs haD
  rw [Opt1Setup.bandV, definition1214LayerV,
    M.ud_mem_definition1214V C.hbond] at hV
  exact hV

/-- The component of an atom of `M_D` inside the surviving part of
`M~_{zetaD}` lies entirely in `M_D`. -/
theorem opt1_component_subset_downSet (M : RawIncidence) {C : M.Opt1Setup}
    (hgeom : M.Opt1Geometry C) {state : Finset M.Atom}
    (hstate : state ⊆ C.band) {a : M.Atom} (haD : a ∈ C.downPart state)
    (ha : a ∈ C.downSet state) :
    M.componentOfAtomIn (C.downPart state) ⟨a, haD⟩ ⊆ C.downSet state := by
  classical
  rw [opt1_downSet_eq C hgeom hstate, Finset.mem_sdiff] at ha
  intro b hb
  rw [M.mem_componentOfAtomIn] at hb
  obtain ⟨hbD, hsame⟩ := hb
  rw [opt1_downSet_eq C hgeom hstate, Finset.mem_sdiff]
  refine ⟨hbD, fun hbA => ?_⟩
  exact ha.2 (M.opt1_mem_fullOneBondPart_of_sameComponent C.hbond hbD haD hbA
    (Relation.EqvGen.symm _ _ hsame))

/-- **Proposition 12.15(3b), second sentence, second half**, printed page 148,
verbatim:

> "and it must either have 2 bonds connecting to `M_U`, or contain a deg 3
> atom (otherwise it would have been included in `M_U` by the definition of
> `M_U`)"

The bonds counted are the ones surviving in `M_UD`, as in the definition of
`M_U`.  If a component of `M_D` had exactly one of them and no deg 3 atom then
all its atoms would have degree 4, because the deg-2 loop of Option 1 has
removed every deg 2 atom and, `M_D` having no C-bottom fixed end, no atom of
it has degree below 2; so it would be a full one-bond component and would have
been put into `M_U`. -/
theorem opt1_downComponent_alternative (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {C : M.Opt1Setup}
    (hgeom : M.Opt1Geometry C) {st : Opt1State M}
    (hinv : M.Opt1Invariant C st) (hmono : M.Opt1MonoInvariant C st)
    (hs : st.stage = .finished) {a : M.Atom}
    (ha : a ∈ C.downSet st.remaining)
    (haD : a ∈ C.downPart st.remaining) :
    (M.udIntactBondsBetween C.hbond st.remaining
        (M.componentOfAtomIn (C.downPart st.remaining) ⟨a, haD⟩)
        C.upTarget).card ≠ 1 ∨
      ∃ n ∈ M.componentOfAtomIn (C.downPart st.remaining) ⟨a, haD⟩,
        M.degreeIn st.remaining n = 3 := by
  classical
  have hband := opt1_remaining_subset_band C hinv
    (Or.inr (Or.inr (Or.inr hs)))
  have hnotAdded : a ∉ C.addedPart st.remaining := by
    rw [opt1_downSet_eq C hgeom hband, Finset.mem_sdiff] at ha
    exact ha.2
  rw [Opt1Setup.addedPart,
    M.opt1_mem_udFullOneBondPart C.hbond] at hnotAdded
  push Not at hnotAdded
  have hnot := hnotAdded haD
  by_cases hcard : (M.udIntactBondsBetween C.hbond st.remaining
      (M.componentOfAtomIn (C.downPart st.remaining) ⟨a, haD⟩)
      C.upTarget).card = 1
  · refine Or.inr ?_
    have hexists : ∃ b ∈ M.componentOfAtomIn (C.downPart st.remaining)
        ⟨a, haD⟩, M.degreeIn st.remaining b ≠ 4 := by
      by_contra hcon
      push Not at hcon
      exact absurd hcard (hnot hcon)
    obtain ⟨b, hb, hne4⟩ := hexists
    have hbdown : b ∈ C.downSet st.remaining :=
      M.opt1_component_subset_downSet hgeom hband haD ha hb
    have hbstate : b ∈ st.remaining :=
      (Finset.mem_inter.mp
        (M.componentOfAtomIn_subset (C.downPart st.remaining) ⟨a, haD⟩ hb)).1
    have hbzone : b ∈ st.remaining ∩ C.downZone :=
      opt1_downSet_subset_downZone C hgeom hinv hs hbdown
    have hlow := M.opt1_two_le_degreeIn hpath hacyclic hreg htop hbottom
      hbstate hbzone hmono.noBottom
    have hne2 := hinv.noDegTwo hs b hbstate
    have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom st.remaining b
    exact ⟨b, hb, by omega⟩
  · exact Or.inl hcard

/-! ## The printed sentence "`Y` has no fixed end" -/

/-- No port at an atom of the second set carries a fixed end in the state
given by the first.  This is Definition 3.2's "no fixed end" localised at an
atom set and read in a cut state; `NoCTopFixedEndIn` and `NoCBottomFixedEndIn`
of `Mono.lean` are its two halves at the top and bottom ports of C-atoms, and
the two halves it adds are the ports of O-atoms. -/
def yfeNoFixedEndIn (M : RawIncidence) (S X : Finset M.Atom) : Prop :=
  ∀ p : M.Port, M.portAtom p ∈ X → M.portForm S p ≠ .nonemptyEnd .fixed

/-- An atom of `Y` lies in the zone `Y u M~_{zetaU}`. -/
theorem yfe_mem_upZone (C : M.Opt1Setup) {a : M.Atom} (ha : a ∈ C.Ycomp) :
    a ∈ C.upZone := by
  rw [Opt1Setup.upZone]
  exact Finset.mem_union_left _ ha

/-- An atom of `Y` lies in the zone `Y u V`. -/
theorem yfe_mem_downZone (C : M.Opt1Setup) {a : M.Atom} (ha : a ∈ C.Ycomp) :
    a ∈ C.downZone := by
  rw [Opt1Setup.downZone]
  exact Finset.mem_union_left _ ha

/-- **The maximal ov-segment at a bottom port of an O-atom of `Y` stays inside
`Y`.**

At an O-atom a bottom port and its serial partner carry edges of one maximal
ov-segment (Definition 3.1(4)), so a single segment is at the same time the
segment at a bottom port of `Y u V` and the segment at a top port of
`Y u M~_{zetaU}`.  The two segment clauses of `Opt1Geometry` then trap it in
the intersection of the two zones, and that intersection is `Y` because an
atom of `M~_{zetaU}` and an atom of `V` sit in different thin layers. -/
theorem yfe_segment_subset_ycomp (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {C : M.Opt1Setup}
    (hgeom : M.Opt1Geometry C) {p : M.Port} (hp : M.portAtom p ∈ C.Ycomp)
    (hO : M.atomKind (M.portAtom p) = .O) (hside : M.portSide p = .bottom) :
    M.segmentAtoms (M.portEdge p) ⊆ C.Ycomp := by
  classical
  obtain ⟨q, hq⟩ := M.exists_serialPartner hpath p
  have hqtop : M.portSide q = .top := by
    cases hsq : M.portSide q with
    | top => rfl
    | bottom => exact absurd (hside.trans hsq.symm) hq.2.1
  have hqY : M.portAtom q ∈ C.Ycomp := by
    rw [← hq.1]; exact hp
  have hdown : M.segmentAtoms (M.portEdge p) ⊆ C.downZone :=
    hgeom.bottomSegment p (yfe_mem_downZone C hp) hside
  have hup : M.segmentAtoms (M.portEdge p) ⊆ C.upZone := by
    rw [M.segmentAtoms_congr (M.sameMaximalOvSegment_of_serialPortsAt hO hq)]
    exact hgeom.topSegment q (yfe_mem_upZone C hqY) hqtop
  intro a ha
  have haU := hup ha
  have haD := hdown ha
  rw [Opt1Setup.upZone, Finset.mem_union] at haU
  rw [Opt1Setup.downZone, Finset.mem_union] at haD
  rcases haU with hY | hU
  · exact hY
  · rcases haD with hY | hV
    · exact hY
    · exfalso
      have hVthin := M.ud_definition1214LayerV_subset C.hbond C.refinement
        C.zetaD C.zetaU C.Ycomp hV
      rw [C.refinement.mem_atomsAtThin] at hU hVthin
      have hlt := hgeom.zeta_lt
      rw [hVthin.2.symm.trans hU.2] at hlt
      exact ThinLayer.lt_irrefl _ hlt

/-- An atom carrying no fixed end has degree four: Definition 8.1(2) counts
the non-fixed ports among the four ports of an atom. -/
theorem yfe_degreeIn_four (M : RawIncidence) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {S X : Finset M.Atom}
    (hfree : M.yfeNoFixedEndIn S X) {a : M.Atom} (ha : a ∈ X) :
    M.degreeIn S a = 4 := by
  classical
  have hempty : M.fixedPortsIn S a = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [M.mem_fixedPortsIn] at hp
    exact hfree p (by rw [hp.1]; exact ha) hp.2
  have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom S a
  rw [hempty, Finset.card_empty] at hsum
  omega

/-- **Cutting off the two zones creates no fixed end in `Y`.**  This is the
printed "cutting any atom in `M~_{(zetaD:zetaU)}\Y` ... does not create a
fixed end in `Y`": by Definition 8.3(2b) a new end at a port comes from an
atom of that port's maximal ov-segment being cut, the segment at a top (resp.
bottom) port of `Y` stays inside `Y u M~_{zetaU}` (resp. `Y u V`) by
`Opt1Geometry`, and the cut keeps every atom of those two zones. -/
theorem yfe_noFixedEndIn_off_zones (M : RawIncidence) {C : M.Opt1Setup}
    (hgeom : M.Opt1Geometry C) {S T : Finset M.Atom} (hsub : T ⊆ S)
    (hkeepUp : ∀ b ∈ C.upZone, b ∈ S → b ∈ T)
    (hkeepDown : ∀ b ∈ C.downZone, b ∈ S → b ∈ T)
    (hfree : M.yfeNoFixedEndIn S (S ∩ C.Ycomp)) :
    M.yfeNoFixedEndIn T (T ∩ C.Ycomp) := by
  classical
  intro p hp hfix
  rw [Finset.mem_inter] at hp
  have hold : M.portForm S p ≠ .nonemptyEnd .fixed :=
    hfree p (Finset.mem_inter.mpr ⟨hsub hp.1, hp.2⟩)
  obtain ⟨-, -, b, hb, hbS, hbT⟩ :=
    M.exists_cut_atom_of_mem_newlyFixedPortsAt hsub
      ((M.mem_newlyFixedPortsAt S T (M.portAtom p) p).mpr ⟨rfl, hold, hfix⟩)
  cases hside : M.portSide p with
  | top =>
      exact hbT (hkeepUp b
        (hgeom.topSegment p (yfe_mem_upZone C hp.2) hside hb) hbS)
  | bottom =>
      exact hbT (hkeepDown b
        (hgeom.bottomSegment p (yfe_mem_downZone C hp.2) hside hb) hbS)

/-- **Cutting a deg-2 atom creates no fixed end in `Y`.**  This is the printed
"cutting ... any subsequent deg 2 atom in `M_U` or `M_D` does not create a
fixed end in `Y`", and it splits into four cases by the kind of the atom of
`Y` and the side of the port.

At a C-atom the two clauses of the fixed-end invariant say it, and their
printed reason is Remark 8.7.  At a top port of an O-atom a broken maximal
ov-segment carries the free half of the simple pair of Definition 8.3(2b), so
a fixed end there can only be one the state already had.  At a bottom port of
an O-atom a broken segment does carry a fixed end, and this is the case the
two C-clauses leave open; here `yfe_segment_subset_ycomp` confines the segment
to `Y`, whose surviving atoms all have degree four, so the deg-2 atom being
cut is not on it. -/
theorem yfe_noFixedEndIn_erase (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {C : M.Opt1Setup}
    (hgeom : M.Opt1Geometry C) {S : Finset M.Atom} {n : M.Atom}
    (hdeg : M.degreeIn S n = 2)
    (hTop : M.NoCTopFixedEndIn (S.erase n) (S.erase n ∩ C.upZone))
    (hBottom : M.NoCBottomFixedEndIn (S.erase n) (S.erase n ∩ C.downZone))
    (hfree : M.yfeNoFixedEndIn S (S ∩ C.Ycomp)) :
    M.yfeNoFixedEndIn (S.erase n) (S.erase n ∩ C.Ycomp) := by
  classical
  intro p hp hfix
  rw [Finset.mem_inter] at hp
  cases hkind : M.atomKind (M.portAtom p) with
  | C =>
      cases hside : M.portSide p with
      | top =>
          exact hTop p (Finset.mem_inter.mpr
            ⟨hp.1, yfe_mem_upZone C hp.2⟩) hkind hside hfix
      | bottom =>
          exact hBottom p (Finset.mem_inter.mpr
            ⟨hp.1, yfe_mem_downZone C hp.2⟩) hkind hside hfix
  | O =>
      have hpS : M.portAtom p ∈ S := Finset.mem_of_mem_erase hp.1
      have hold : M.portForm S p ≠ .nonemptyEnd .fixed :=
        hfree p (Finset.mem_inter.mpr ⟨hpS, hp.2⟩)
      cases hside : M.portSide p with
      | top =>
          by_cases hint : M.SegmentIntact (S.erase n) (M.portEdge p)
          · refine hold ?_
            rw [M.portForm_of_intact (hint.mono (Finset.erase_subset n S))]
            rwa [M.portForm_of_intact hint] at hfix
          · rw [M.portForm_of_broken_oAtom_top hint hkind hside] at hfix
            exact EndStatus.noConfusion (EdgeForm.nonemptyEnd.inj hfix)
      | bottom =>
          obtain ⟨-, -, b, hb, hbS, hbT⟩ :=
            M.exists_cut_atom_of_mem_newlyFixedPortsAt
              (Finset.erase_subset n S)
              ((M.mem_newlyFixedPortsAt S (S.erase n) (M.portAtom p) p).mpr
                ⟨rfl, hold, hfix⟩)
          have hbn : b = n := by
            by_contra hcon
            exact hbT (Finset.mem_erase.mpr ⟨hcon, hbS⟩)
          have hbY : b ∈ C.Ycomp :=
            M.yfe_segment_subset_ycomp hpath hgeom hp.2 hkind hside hb
          have h4 := M.yfe_degreeIn_four htop hbottom hfree
            (Finset.mem_inter.mpr ⟨hbS, hbY⟩)
          rw [hbn] at h4
          omega

/-- **The printed sentence "`Y` has no fixed end", one legal step at a time.**
The four bulk cuts of Option 1 miss both zones, and the two deg-2 loops are
the printed "any subsequent deg 2 atom in `M_U` or `M_D`". -/
theorem yfe_step_noFixedEndIn (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {C : M.Opt1Setup}
    (hgeom : M.Opt1Geometry C) {st : Opt1State M} {A : Finset M.Atom}
    {st' : Opt1State M} (hstep : M.Opt1Step C st A st')
    (hmono : M.Opt1MonoInvariant C st)
    (hfree : M.yfeNoFixedEndIn st.remaining (st.remaining ∩ C.Ycomp)) :
    M.yfeNoFixedEndIn st'.remaining (st'.remaining ∩ C.Ycomp) := by
  classical
  have hmono' : M.Opt1MonoInvariant C st' :=
    Opt1Step.opt1MonoInvariant M hpath hacyclic hreg htop hbottom hgeom hstep
      hmono
  have hbulk : ∀ Acut : Finset M.Atom, (∀ a ∈ C.upZone, a ∉ Acut) →
      (∀ a ∈ C.downZone, a ∉ Acut) →
      M.yfeNoFixedEndIn (st.remaining \ Acut)
        ((st.remaining \ Acut) ∩ C.Ycomp) := by
    intro Acut hup hdown
    refine M.yfe_noFixedEndIn_off_zones hgeom Finset.sdiff_subset ?_ ?_ hfree
    · exact fun b hb hbS => Finset.mem_sdiff.mpr ⟨hbS, hup b hb⟩
    · exact fun b hb hbS => Finset.mem_sdiff.mpr ⟨hbS, hdown b hb⟩
  cases hstep with
  | detach _ => exact hfree
  | above _ _ _ =>
      exact hbulk C.above
        (fun a ha => (opt1_upZone_not_mem_cuts C hgeom ha).1)
        (fun a ha => (opt1_downZone_not_mem_cuts C hgeom ha).1)
  | below _ _ _ =>
      exact hbulk C.below
        (fun a ha => (opt1_upZone_not_mem_cuts C hgeom ha).2.1)
        (fun a ha => (opt1_downZone_not_mem_cuts C hgeom ha).2.1)
  | outside _ _ _ =>
      exact hbulk C.outside
        (fun a ha => (opt1_upZone_not_mem_cuts C hgeom ha).2.2.1)
        (fun a ha => (opt1_downZone_not_mem_cuts C hgeom ha).2.2.1)
  | @sweepCut n _ _ hdeg =>
      exact M.yfe_noFixedEndIn_erase hpath htop hbottom hgeom hdeg
        hmono'.noTop hmono'.noBottom hfree
  | sweepStop _ _ => exact hfree
  | isolated _ _ _ =>
      exact hbulk C.isolated
        (fun a ha => (opt1_upZone_not_mem_cuts C hgeom ha).2.2.2)
        (fun a ha => (opt1_downZone_not_mem_cuts C hgeom ha).2.2.2)
  | @closingCut n _ _ hdeg =>
      exact M.yfe_noFixedEndIn_erase hpath htop hbottom hgeom hdeg
        hmono'.noTop hmono'.noBottom hfree
  | closingStop _ _ => exact hfree

/-- The printed sentence travels along an execution of Option 1. -/
theorem yfe_noFixedEndIn_of_reaches (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {C : M.Opt1Setup}
    (hgeom : M.Opt1Geometry C) {st fin : Opt1State M}
    (hreach : M.Opt1Reaches C st fin) (hmono : M.Opt1MonoInvariant C st)
    (hfree : M.yfeNoFixedEndIn st.remaining (st.remaining ∩ C.Ycomp)) :
    M.yfeNoFixedEndIn fin.remaining (fin.remaining ∩ C.Ycomp) := by
  induction hreach with
  | refl => exact hfree
  | tail hreach' hstep ih =>
      obtain ⟨A, hA⟩ := hstep
      exact M.yfe_step_noFixedEndIn hpath hacyclic hreg htop hbottom hgeom hA
        (opt1_monoInvariant_of_reaches M hpath hacyclic hreg htop hbottom
          hgeom hreach' hmono) ih

/-- **`Y` is never cut by Option 1, one legal step at a time.**  The four bulk
cuts of Option 1 miss `Y`, and an atom of `Y` carrying no fixed end has degree
four, so the two deg-2 loops never reach one. -/
theorem yfe_step_ycomp_subset (M : RawIncidence)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C) {st : Opt1State M}
    {A : Finset M.Atom} {st' : Opt1State M} (hstep : M.Opt1Step C st A st')
    (hfree : M.yfeNoFixedEndIn st.remaining (st.remaining ∩ C.Ycomp)) :
    st.remaining ∩ C.Ycomp ⊆ st'.remaining := by
  classical
  have hbulk : ∀ Acut : Finset M.Atom, (∀ a ∈ C.upZone, a ∉ Acut) →
      st.remaining ∩ C.Ycomp ⊆ st.remaining \ Acut := by
    intro Acut hup a ha
    rw [Finset.mem_inter] at ha
    exact Finset.mem_sdiff.mpr ⟨ha.1, hup a (yfe_mem_upZone C ha.2)⟩
  have hsweep : ∀ n : M.Atom, M.degreeIn st.remaining n = 2 →
      st.remaining ∩ C.Ycomp ⊆ st.remaining.erase n := by
    intro n hdeg a ha
    refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_inter.mp ha).1⟩
    intro hEq
    have h4 := M.yfe_degreeIn_four htop hbottom hfree ha
    rw [hEq] at h4
    omega
  cases hstep with
  | detach _ => exact Finset.inter_subset_left
  | above _ _ _ =>
      exact hbulk C.above fun a ha => (opt1_upZone_not_mem_cuts C hgeom ha).1
  | below _ _ _ =>
      exact hbulk C.below fun a ha =>
        (opt1_upZone_not_mem_cuts C hgeom ha).2.1
  | outside _ _ _ =>
      exact hbulk C.outside fun a ha =>
        (opt1_upZone_not_mem_cuts C hgeom ha).2.2.1
  | @sweepCut n _ _ hdeg => exact hsweep n hdeg
  | sweepStop _ _ => exact Finset.inter_subset_left
  | isolated _ _ _ =>
      exact hbulk C.isolated fun a ha =>
        (opt1_upZone_not_mem_cuts C hgeom ha).2.2.2
  | @closingCut n _ _ hdeg => exact hsweep n hdeg
  | closingStop _ _ => exact Finset.inter_subset_left

/-- **`Y` is never cut by Option 1.**  Proposition 12.15(3) says that `M_UD`
consists of parts of `M~_{zetaU}`, parts of `M~_{zetaD}` and `Y`; this is the
printed absence of the word "parts" in front of `Y`. -/
theorem yfe_ycomp_subset_of_reaches (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {C : M.Opt1Setup}
    (hgeom : M.Opt1Geometry C) {st fin : Opt1State M}
    (hreach : M.Opt1Reaches C st fin) (hmono : M.Opt1MonoInvariant C st)
    (hfree : M.yfeNoFixedEndIn st.remaining (st.remaining ∩ C.Ycomp)) :
    st.remaining ∩ C.Ycomp ⊆ fin.remaining := by
  induction hreach with
  | refl => exact Finset.inter_subset_left
  | tail hreach' hstep ih =>
      obtain ⟨A, hA⟩ := hstep
      intro a ha
      refine M.yfe_step_ycomp_subset htop hbottom hgeom hA
        (M.yfe_noFixedEndIn_of_reaches hpath hacyclic hreg htop hbottom hgeom
          hreach' hmono hfree) ?_
      exact Finset.mem_inter.mpr ⟨ih ha, (Finset.mem_inter.mp ha).2⟩

/-- Every atom of `Y` survives the refinement of Definition 12.8. -/
theorem yfe_ycomp_subset_survivors {C : M.Opt1Setup}
    (hgeom : M.Opt1Geometry C) : C.Ycomp ⊆ C.refinement.survivors := by
  intro a ha
  have h := hgeom.ycomp_subset ha
  rw [C.refinement.mem_atomsThinIoo] at h
  rw [C.refinement.mem_survivors]
  exact h.1

/-- Every atom of the zone `Y u M~_{zetaU}` survives the refinement. -/
theorem yfe_upZone_subset_survivors {C : M.Opt1Setup}
    (hgeom : M.Opt1Geometry C) : C.upZone ⊆ C.refinement.survivors := by
  intro a ha
  rw [Opt1Setup.upZone, Finset.mem_union] at ha
  rcases ha with hY | hU
  · exact yfe_ycomp_subset_survivors hgeom hY
  · rw [C.refinement.mem_atomsAtThin] at hU
    rw [C.refinement.mem_survivors]
    exact hU.1

/-- Every atom of the zone `Y u V` survives the refinement. -/
theorem yfe_downZone_subset_survivors {C : M.Opt1Setup}
    (hgeom : M.Opt1Geometry C) : C.downZone ⊆ C.refinement.survivors := by
  intro a ha
  rw [Opt1Setup.downZone, Finset.mem_union] at ha
  rcases ha with hY | hV
  · exact yfe_ycomp_subset_survivors hgeom hY
  · have h := M.ud_definition1214LayerV_subset C.hbond C.refinement C.zetaD
      C.zetaU C.Ycomp hV
    rw [C.refinement.mem_atomsAtThin] at h
    rw [C.refinement.mem_survivors]
    exact h.1

/-- **The printed proviso "if there is none initially", C-top half.**  In a
full molecule (Definition 3.2) the state in which Option 1 starts carries no
C-top fixed end in `Y u M~_{zetaU}`: by `Opt1Geometry` the maximal ov-segment
at a top port of that zone stays inside the zone, and the refinement kept
every atom of the zone, so that segment is intact and the port still carries
the end form it has in `M`. -/
theorem yfe_noCTopFixedEndIn_start (M : RawIncidence) (hfull : M.IsFull)
    {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C) :
    M.NoCTopFixedEndIn C.refinement.survivors
      (C.refinement.survivors ∩ C.upZone) := by
  intro p hp _ hside hfix
  rw [Finset.mem_inter] at hp
  have hint : M.SegmentIntact C.refinement.survivors (M.portEdge p) :=
    fun a ha =>
      yfe_upZone_subset_survivors hgeom (hgeom.topSegment p hp.2 hside ha)
  rw [M.portForm_of_intact hint] at hfix
  exact M.isFull_iff_no_fixedEnd.mp hfull _ hfix

/-- **The printed proviso "if there is none initially", C-bottom half.** -/
theorem yfe_noCBottomFixedEndIn_start (M : RawIncidence) (hfull : M.IsFull)
    {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C) :
    M.NoCBottomFixedEndIn C.refinement.survivors
      (C.refinement.survivors ∩ C.downZone) := by
  intro p hp _ hside hfix
  rw [Finset.mem_inter] at hp
  have hint : M.SegmentIntact C.refinement.survivors (M.portEdge p) :=
    fun a ha =>
      yfe_downZone_subset_survivors hgeom (hgeom.bottomSegment p hp.2 hside ha)
  rw [M.portForm_of_intact hint] at hfix
  exact M.isFull_iff_no_fixedEnd.mp hfull _ hfix

/-- **The printed proviso "if there is none initially" for `Y`.**  In a full
molecule `Y` carries no fixed end at all in the state in which Option 1
starts: every maximal ov-segment at a port of `Y` stays inside one of the two
zones, and the refinement kept every atom of both. -/
theorem yfe_noFixedEndIn_start (M : RawIncidence) (hfull : M.IsFull)
    {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C) :
    M.yfeNoFixedEndIn C.refinement.survivors
      (C.refinement.survivors ∩ C.Ycomp) := by
  intro p hp hfix
  rw [Finset.mem_inter] at hp
  have hint : M.SegmentIntact C.refinement.survivors (M.portEdge p) := by
    cases hside : M.portSide p with
    | top =>
        exact fun a ha => yfe_upZone_subset_survivors hgeom
          (hgeom.topSegment p (yfe_mem_upZone C hp.2) hside ha)
    | bottom =>
        exact fun a ha => yfe_downZone_subset_survivors hgeom
          (hgeom.bottomSegment p (yfe_mem_downZone C hp.2) hside ha)
  rw [M.portForm_of_intact hint] at hfix
  exact M.isFull_iff_no_fixedEnd.mp hfull _ hfix

/-- **Proposition 12.15(3) and the sentence "`Y` has no fixed end" together**,
printed page 148, verbatim:

> "the other properties are easy to prove, where we also note that `Y` has no
> fixed end, because cutting any atom in `M~_{(zetaD:zetaU)}\Y`, or any
> subsequent deg 2 atom in `M_U` or `M_D`, does not create a fixed end in
> `Y`."

The execution of Option 1 produced by `opt1_exists_terminal_state` leaves `Y`
whole and with no fixed end at all -- not only with no C-top and no C-bottom
fixed end.  The hypothesis `hYInit` is the printed proviso "if there is none
initially" that the same page states for the two C-clauses, read for all four
kinds of port; the rest of the input is what those two clauses already use. -/
theorem yfe_exists_terminal_state (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {C : M.Opt1Setup}
    (hgeom : M.Opt1Geometry C)
    (hTopInit : M.NoCTopFixedEndIn C.refinement.survivors
      (C.refinement.survivors ∩ C.upZone))
    (hBottomInit : M.NoCBottomFixedEndIn C.refinement.survivors
      (C.refinement.survivors ∩ C.downZone))
    (hYInit : M.yfeNoFixedEndIn C.refinement.survivors
      (C.refinement.survivors ∩ C.Ycomp)) :
    ∃ fin : Opt1State M, M.Opt1Reaches C (opt1Start C) fin ∧
      fin.stage = .finished ∧ M.Opt1Invariant C fin ∧
      M.Opt1MonoInvariant C fin ∧
      C.refinement.survivors ∩ C.Ycomp ⊆ fin.remaining ∧
      M.yfeNoFixedEndIn fin.remaining (fin.remaining ∩ C.Ycomp) := by
  obtain ⟨fin, hreach, hstage, hinv, hmono⟩ :=
    M.opt1_exists_terminal_state hpath hacyclic hreg htop hbottom hgeom
      hTopInit hBottomInit
  refine ⟨fin, hreach, hstage, hinv, hmono, ?_, ?_⟩
  · exact M.yfe_ycomp_subset_of_reaches hpath hacyclic hreg htop hbottom
      hgeom hreach ⟨hTopInit, hBottomInit⟩ hYInit
  · exact M.yfe_noFixedEndIn_of_reaches hpath hacyclic hreg htop hbottom
      hgeom hreach ⟨hTopInit, hBottomInit⟩ hYInit

/-- **Definition 12.14, Option 1 on a full molecule, and the printed sentence
"`Y` has no fixed end".**  On a full molecule (Definition 3.2) the whole input
of `yfe_exists_terminal_state` is available, so Option 1 has an execution that
performs its whole printed cutting sequence, leaves `Y` whole, and leaves `Y`
with no fixed end at all.  Nothing about the state after the run is assumed:
the fixed-end hypotheses of `yfe_exists_terminal_state` are discharged on the
state the run starts from. -/
theorem yfe_exists_terminal_state_of_isFull (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hfull : M.IsFull)
    {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C) :
    ∃ fin : Opt1State M, M.Opt1Reaches C (opt1Start C) fin ∧
      fin.stage = .finished ∧ M.Opt1Invariant C fin ∧
      M.Opt1MonoInvariant C fin ∧
      C.refinement.survivors ∩ C.Ycomp ⊆ fin.remaining ∧
      M.yfeNoFixedEndIn fin.remaining (fin.remaining ∩ C.Ycomp) :=
  M.yfe_exists_terminal_state hpath hacyclic hreg htop hbottom hgeom
    (M.yfe_noCTopFixedEndIn_start hfull hgeom)
    (M.yfe_noCBottomFixedEndIn_start hfull hgeom)
    (M.yfe_noFixedEndIn_start hfull hgeom)

/-! ## Definition 12.14, Option 2 -/

namespace Opt1Setup

/-- Option 2(ii), last clause: `M~_{zetaU} u M~_{(zetaD:zetaU)}`. -/
def twoMiddle (C : M.Opt1Setup) : Finset M.Atom :=
  C.refinement.atomsAtThin C.zetaU ∪
    C.refinement.atomsThinIoo C.zetaD C.zetaU

/-- Option 2(i), first clause: `M~_{zetaU} u M~_{(zetaD:zetaU)} u V`, cut as
free before anything else. -/
noncomputable def twoFirst (C : M.Opt1Setup) : Finset M.Atom :=
  C.twoMiddle ∪ C.bandV

/-- Option 2(i), third clause: `M~_{<zetaD} u (M~_{zetaD}\V)`, cut into
elementary molecules using DOWN. -/
noncomputable def twoBelow (C : M.Opt1Setup) : Finset M.Atom :=
  C.below ∪ C.isolated

end Opt1Setup

/-- The three named sets of Option 2 are the ones recorded in
`UDMolecule.lean`. -/
theorem opt1_twoFirst_eq (C : M.Opt1Setup) :
    C.twoFirst = M.definition1214Option2CutFirst C.hbond C.refinement
      C.zetaD C.zetaU C.Ycomp := rfl

/-- The set cut with DOWN in Option 2(i) is the one recorded in
`UDMolecule.lean`. -/
theorem opt1_twoBelow_eq (C : M.Opt1Setup) :
    C.twoBelow = M.definition1214Option2CutBelow C.hbond C.refinement
      C.zetaD C.zetaU C.Ycomp := rfl

/-- The numbered steps of Definition 12.14, Option 2, as the stages of a
cutting execution. -/
inductive Opt1OptionTwoStage
  /-- (i), first clause: cut `M~_{zetaU} u M~_{(zetaD:zetaU)} u V` as free. -/
  | detachFirst
  /-- (i), second clause: cut `M~_{>zetaU}` as free and then with UP. -/
  | cutAbove
  /-- (i), third clause: cut `M~_{<zetaD} u (M~_{zetaD}\V)` with DOWN. -/
  | cutBelow
  /-- (ii), first clause: the loop over the components of `V`, each cut as
  fixed or as free and then with DOWN. -/
  | splitV
  /-- (ii), last clause: cut `M~_{zetaU} u M~_{(zetaD:zetaU)}` with UP. -/
  | cutMiddle
  /-- The whole cutting sequence of Option 2 has been performed. -/
  | finished
  deriving DecidableEq

/-- The stage part of the termination measure of Option 2. -/
def opt1OptionTwoStageWeight : Opt1OptionTwoStage → ℕ
  | .detachFirst => 5
  | .cutAbove => 4
  | .cutBelow => 3
  | .splitV => 2
  | .cutMiddle => 1
  | .finished => 0

/-- A configuration of the cutting sequence of Definition 12.14, Option 2. -/
structure Opt1OptionTwoState (M : RawIncidence) where
  /-- The atoms that have not been cut yet. -/
  remaining : Finset M.Atom
  /-- The numbered step of Option 2 that is performed next. -/
  stage : Opt1OptionTwoStage

/-- One legal step of Definition 12.14, Option 2, recording the subset it
cuts.  The two constructors `componentFixed` and `componentFree` are the
printed "If a component of `V` has only one bond connecting to
`M~_{zetaU} u M~_{(zetaD:zetaU)}`, then cut it as fixed, otherwise cut it as
free", with the test `definition1214Option2CutAsFixed` of `UDMolecule.lean`;
each carries the execution of DOWN that then cuts the component into
elementary molecules. -/
inductive Opt1OptionTwoStep (M : RawIncidence) (C : M.Opt1Setup) :
    Opt1OptionTwoState M → Finset M.Atom → Opt1OptionTwoState M → Prop
  | detach {st : Opt1OptionTwoState M} :
      st.stage = .detachFirst →
      Opt1OptionTwoStep M C st ∅ ⟨st.remaining, .cutAbove⟩
  | above {st : Opt1OptionTwoState M} {fin : UpState M} :
      st.stage = .cutAbove →
      M.UpReaches ⟨st.remaining ∩ C.above, ∅, ∅⟩ fin →
      fin.remaining = ∅ →
      Opt1OptionTwoStep M C st (st.remaining ∩ C.above)
        ⟨st.remaining \ C.above, .cutBelow⟩
  | below {st : Opt1OptionTwoState M} {fin : DownState M} :
      st.stage = .cutBelow →
      M.DownReaches ⟨st.remaining ∩ C.twoBelow, ∅, ∅⟩ fin →
      fin.remaining = ∅ →
      Opt1OptionTwoStep M C st (st.remaining ∩ C.twoBelow)
        ⟨st.remaining \ C.twoBelow, .splitV⟩
  | componentFixed {st : Opt1OptionTwoState M} {a : M.Atom}
      {ha : a ∈ C.bandV} {fin : DownState M} :
      st.stage = .splitV → a ∈ st.remaining →
      M.definition1214Option2CutAsFixed C.hbond C.refinement C.zetaD C.zetaU
        C.Ycomp (M.atomBondComponent C.bandV ⟨a, ha⟩) →
      M.DownReaches
        ⟨st.remaining ∩ M.componentOfAtomIn C.bandV ⟨a, ha⟩, ∅, ∅⟩ fin →
      fin.remaining = ∅ →
      Opt1OptionTwoStep M C st
        (st.remaining ∩ M.componentOfAtomIn C.bandV ⟨a, ha⟩)
        ⟨st.remaining \ M.componentOfAtomIn C.bandV ⟨a, ha⟩, .splitV⟩
  | componentFree {st : Opt1OptionTwoState M} {a : M.Atom}
      {ha : a ∈ C.bandV} {fin : DownState M} :
      st.stage = .splitV → a ∈ st.remaining →
      ¬ M.definition1214Option2CutAsFixed C.hbond C.refinement C.zetaD C.zetaU
        C.Ycomp (M.atomBondComponent C.bandV ⟨a, ha⟩) →
      M.DownReaches
        ⟨st.remaining ∩ M.componentOfAtomIn C.bandV ⟨a, ha⟩, ∅, ∅⟩ fin →
      fin.remaining = ∅ →
      Opt1OptionTwoStep M C st
        (st.remaining ∩ M.componentOfAtomIn C.bandV ⟨a, ha⟩)
        ⟨st.remaining \ M.componentOfAtomIn C.bandV ⟨a, ha⟩, .splitV⟩
  | splitDone {st : Opt1OptionTwoState M} :
      st.stage = .splitV → (∀ a ∈ st.remaining, a ∉ C.bandV) →
      Opt1OptionTwoStep M C st ∅ ⟨st.remaining, .cutMiddle⟩
  | middle {st : Opt1OptionTwoState M} {fin : UpState M} :
      st.stage = .cutMiddle →
      M.UpReaches ⟨st.remaining ∩ C.twoMiddle, ∅, ∅⟩ fin →
      fin.remaining = ∅ →
      Opt1OptionTwoStep M C st (st.remaining ∩ C.twoMiddle)
        ⟨st.remaining \ C.twoMiddle, .finished⟩

/-- The one-step reachability relation of Definition 12.14, Option 2. -/
def Opt1OptionTwoNext (M : RawIncidence) (C : M.Opt1Setup)
    (st st' : Opt1OptionTwoState M) : Prop :=
  ∃ A : Finset M.Atom, M.Opt1OptionTwoStep C st A st'

/-- Reachability along legal steps of Definition 12.14, Option 2. -/
def Opt1OptionTwoReaches (M : RawIncidence) (C : M.Opt1Setup) :
    Opt1OptionTwoState M → Opt1OptionTwoState M → Prop :=
  Relation.ReflTransGen (M.Opt1OptionTwoNext C)

/-- The measure that every legal step of Option 2 strictly decreases. -/
def opt1OptionTwoMeasure (M : RawIncidence) (st : Opt1OptionTwoState M) : ℕ :=
  6 * st.remaining.card + opt1OptionTwoStageWeight st.stage

/-- Every legal step of Option 2 strictly decreases the measure; in
particular the loop over the components of `V` terminates. -/
theorem Opt1OptionTwoStep.opt1OptionTwoMeasure_lt {C : M.Opt1Setup}
    {st : Opt1OptionTwoState M} {A : Finset M.Atom}
    {st' : Opt1OptionTwoState M} (hstep : M.Opt1OptionTwoStep C st A st') :
    M.opt1OptionTwoMeasure st' < M.opt1OptionTwoMeasure st := by
  classical
  have hcut : ∀ (X : Finset M.Atom) (a : M.Atom), a ∈ st.remaining → a ∈ X →
      (st.remaining \ X).card < st.remaining.card := by
    intro X a hmem hX
    refine Finset.card_lt_card ?_
    refine (Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr ⟨a, hmem, ?_⟩
    exact fun h => (Finset.mem_sdiff.mp h).2 hX
  cases hstep with
  | detach hstage =>
      simp only [opt1OptionTwoMeasure, hstage, opt1OptionTwoStageWeight]
      omega
  | above hstage _ _ =>
      have h : (st.remaining \ C.above).card ≤ st.remaining.card :=
        Finset.card_le_card Finset.sdiff_subset
      simp only [opt1OptionTwoMeasure, hstage, opt1OptionTwoStageWeight]
      omega
  | below hstage _ _ =>
      have h : (st.remaining \ C.twoBelow).card ≤ st.remaining.card :=
        Finset.card_le_card Finset.sdiff_subset
      simp only [opt1OptionTwoMeasure, hstage, opt1OptionTwoStageWeight]
      omega
  | @componentFixed a ha _ hstage hmem _ _ _ =>
      have h := hcut (M.componentOfAtomIn C.bandV ⟨a, ha⟩) a hmem
        (M.mem_componentOfAtomIn_self C.bandV ⟨a, ha⟩)
      simp only [opt1OptionTwoMeasure, hstage, opt1OptionTwoStageWeight]
      omega
  | @componentFree a ha _ hstage hmem _ _ _ =>
      have h := hcut (M.componentOfAtomIn C.bandV ⟨a, ha⟩) a hmem
        (M.mem_componentOfAtomIn_self C.bandV ⟨a, ha⟩)
      simp only [opt1OptionTwoMeasure, hstage, opt1OptionTwoStageWeight]
      omega
  | splitDone hstage _ =>
      simp only [opt1OptionTwoMeasure, hstage, opt1OptionTwoStageWeight]
      omega
  | middle hstage _ _ =>
      have h : (st.remaining \ C.twoMiddle).card ≤ st.remaining.card :=
        Finset.card_le_card Finset.sdiff_subset
      simp only [opt1OptionTwoMeasure, hstage, opt1OptionTwoStageWeight]
      omega

/-- Every configuration of Option 2 whose stage is not the last has a legal
step. -/
theorem opt1OptionTwo_exists_step (M : RawIncidence)
    (hacyclic : M.ParentAcyclic) (C : M.Opt1Setup)
    (st : Opt1OptionTwoState M) (hstage : st.stage ≠ .finished) :
    ∃ (A : Finset M.Atom) (st' : Opt1OptionTwoState M),
      M.Opt1OptionTwoStep C st A st' := by
  classical
  have hup : ∀ X : Finset M.Atom, ∃ fin : UpState M,
      M.UpReaches ⟨X, ∅, ∅⟩ fin ∧ fin.remaining = ∅ := fun X =>
    M.exists_terminal_upRun hacyclic ⟨X, ∅, ∅⟩
      ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
        fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩
  have hdown : ∀ X : Finset M.Atom, ∃ fin : DownState M,
      M.DownReaches ⟨X, ∅, ∅⟩ fin ∧ fin.remaining = ∅ := fun X =>
    M.exists_terminal_downRun hacyclic ⟨X, ∅, ∅⟩
      ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
        fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩
  cases hs : st.stage with
  | detachFirst => exact ⟨∅, _, Opt1OptionTwoStep.detach hs⟩
  | cutAbove =>
      obtain ⟨fin, hreach, hnil⟩ := hup (st.remaining ∩ C.above)
      exact ⟨_, _, Opt1OptionTwoStep.above hs hreach hnil⟩
  | cutBelow =>
      obtain ⟨fin, hreach, hnil⟩ := hdown (st.remaining ∩ C.twoBelow)
      exact ⟨_, _, Opt1OptionTwoStep.below hs hreach hnil⟩
  | splitV =>
      by_cases hex : ∃ a ∈ st.remaining, a ∈ C.bandV
      · obtain ⟨a, hmem, ha⟩ := hex
        obtain ⟨fin, hreach, hnil⟩ :=
          hdown (st.remaining ∩ M.componentOfAtomIn C.bandV ⟨a, ha⟩)
        by_cases hfixed : M.definition1214Option2CutAsFixed C.hbond
            C.refinement C.zetaD C.zetaU C.Ycomp
            (M.atomBondComponent C.bandV ⟨a, ha⟩)
        · exact ⟨_, _,
            Opt1OptionTwoStep.componentFixed hs hmem hfixed hreach hnil⟩
        · exact ⟨_, _,
            Opt1OptionTwoStep.componentFree hs hmem hfixed hreach hnil⟩
      · exact ⟨∅, _, Opt1OptionTwoStep.splitDone hs
          fun a hmem ha => hex ⟨a, hmem, ha⟩⟩
  | cutMiddle =>
      obtain ⟨fin, hreach, hnil⟩ := hup (st.remaining ∩ C.twoMiddle)
      exact ⟨_, _, Opt1OptionTwoStep.middle hs hreach hnil⟩
  | finished => exact absurd hs hstage

/-- **Definition 12.14, Option 2, terminates.** -/
theorem opt1OptionTwo_exists_terminal_run (M : RawIncidence)
    (hacyclic : M.ParentAcyclic) (C : M.Opt1Setup)
    (st : Opt1OptionTwoState M) :
    ∃ fin : Opt1OptionTwoState M, M.Opt1OptionTwoReaches C st fin ∧
      fin.stage = .finished := by
  classical
  generalize hmeasure : M.opt1OptionTwoMeasure st = fuel
  induction fuel using Nat.strong_induction_on generalizing st with
  | _ fuel ih =>
      by_cases hfin : st.stage = .finished
      · exact ⟨st, Relation.ReflTransGen.refl, hfin⟩
      · obtain ⟨A, st', hstep⟩ :=
          M.opt1OptionTwo_exists_step hacyclic C st hfin
        have hlt : M.opt1OptionTwoMeasure st' < fuel := by
          rw [← hmeasure]
          exact hstep.opt1OptionTwoMeasure_lt
        obtain ⟨fin, hreach, hfin'⟩ :=
          ih (M.opt1OptionTwoMeasure st') hlt st' rfl
        exact ⟨fin, Relation.ReflTransGen.head ⟨A, hstep⟩ hreach, hfin'⟩

/-- The initial configuration of Option 2. -/
def opt1OptionTwoStart (C : M.Opt1Setup) : Opt1OptionTwoState M :=
  ⟨C.refinement.survivors, .detachFirst⟩

/-- **Definition 12.14, Option 2, applied to the refined molecule.** -/
theorem opt1OptionTwo_exists_terminal_run_initial (M : RawIncidence)
    (hacyclic : M.ParentAcyclic) (C : M.Opt1Setup) :
    ∃ fin : Opt1OptionTwoState M,
      M.Opt1OptionTwoReaches C (opt1OptionTwoStart C) fin ∧
        fin.stage = .finished :=
  M.opt1OptionTwo_exists_terminal_run hacyclic C _

/-! ## Option 2 cuts the molecule completely -/

namespace Opt1Setup

/-- The union of the named sets that the printed steps of Option 2 before the
given stage have cut away. -/
noncomputable def twoCutSoFar (C : M.Opt1Setup) :
    Opt1OptionTwoStage → Finset M.Atom
  | .detachFirst => ∅
  | .cutAbove => ∅
  | .cutBelow => C.above
  | .splitV => C.above ∪ C.twoBelow
  | .cutMiddle => C.above ∪ C.twoBelow
  | .finished => C.above ∪ C.twoBelow ∪ C.twoMiddle

end Opt1Setup

/-- The bookkeeping invariant of a configuration of Option 2. -/
structure Opt1OptionTwoInvariant (C : M.Opt1Setup)
    (st : Opt1OptionTwoState M) : Prop where
  /-- Nothing outside the refined molecule, and nothing already cut, is
  left. -/
  subset : st.remaining ⊆ C.refinement.survivors \ C.twoCutSoFar st.stage
  /-- Once the loop over the components of `V` is finished, nothing of `V` is
  left. -/
  vGone : st.stage = .cutMiddle ∨ st.stage = .finished →
    ∀ a ∈ st.remaining, a ∉ C.bandV

/-- Legal steps of Option 2 preserve the bookkeeping invariant. -/
theorem Opt1OptionTwoStep.opt1OptionTwoInvariant {C : M.Opt1Setup}
    {st : Opt1OptionTwoState M} {A : Finset M.Atom}
    {st' : Opt1OptionTwoState M} (hstep : M.Opt1OptionTwoStep C st A st')
    (hinv : M.Opt1OptionTwoInvariant C st) :
    M.Opt1OptionTwoInvariant C st' := by
  classical
  have hsub := hinv.subset
  have hvac : ∀ s : Opt1OptionTwoStage, s = .cutAbove ∨ s = .cutBelow ∨
      s = .splitV → ¬ (s = Opt1OptionTwoStage.cutMiddle ∨
        s = Opt1OptionTwoStage.finished) := by
    rintro s (rfl | rfl | rfl) <;> rintro (h | h) <;>
      exact Opt1OptionTwoStage.noConfusion h
  cases hstep with
  | detach hstage =>
      rw [hstage] at hsub
      exact ⟨hsub, fun h => absurd h
        (hvac Opt1OptionTwoStage.cutAbove (Or.inl rfl))⟩
  | above hstage _ _ =>
      rw [hstage] at hsub
      simp only [Opt1Setup.twoCutSoFar, Finset.sdiff_empty] at hsub
      refine ⟨?_, fun h => absurd h
        (hvac Opt1OptionTwoStage.cutBelow (Or.inr (Or.inl rfl)))⟩
      show st.remaining \ C.above ⊆
        C.refinement.survivors \ C.twoCutSoFar Opt1OptionTwoStage.cutBelow
      simp only [Opt1Setup.twoCutSoFar]
      intro x hx
      rw [Finset.mem_sdiff] at hx ⊢
      exact ⟨hsub hx.1, hx.2⟩
  | below hstage _ _ =>
      rw [hstage] at hsub
      simp only [Opt1Setup.twoCutSoFar] at hsub
      refine ⟨?_, fun h => absurd h
        (hvac Opt1OptionTwoStage.splitV (Or.inr (Or.inr rfl)))⟩
      show st.remaining \ C.twoBelow ⊆
        C.refinement.survivors \ C.twoCutSoFar Opt1OptionTwoStage.splitV
      simp only [Opt1Setup.twoCutSoFar]
      intro x hx
      rw [Finset.mem_sdiff] at hx
      have h := hsub hx.1
      rw [Finset.mem_sdiff] at h ⊢
      simp only [Finset.mem_union, not_or]
      exact ⟨h.1, h.2, hx.2⟩
  | @componentFixed a ha _ hstage _ _ _ _ =>
      rw [hstage] at hsub
      refine ⟨?_, fun h => absurd h
        (hvac Opt1OptionTwoStage.splitV (Or.inr (Or.inr rfl)))⟩
      show st.remaining \ M.componentOfAtomIn C.bandV ⟨a, ha⟩ ⊆
        C.refinement.survivors \ C.twoCutSoFar Opt1OptionTwoStage.splitV
      exact fun x hx => hsub (Finset.mem_sdiff.mp hx).1
  | @componentFree a ha _ hstage _ _ _ _ =>
      rw [hstage] at hsub
      refine ⟨?_, fun h => absurd h
        (hvac Opt1OptionTwoStage.splitV (Or.inr (Or.inr rfl)))⟩
      show st.remaining \ M.componentOfAtomIn C.bandV ⟨a, ha⟩ ⊆
        C.refinement.survivors \ C.twoCutSoFar Opt1OptionTwoStage.splitV
      exact fun x hx => hsub (Finset.mem_sdiff.mp hx).1
  | splitDone hstage hgone =>
      rw [hstage] at hsub
      exact ⟨hsub, fun _ => hgone⟩
  | middle hstage _ _ =>
      rw [hstage] at hsub
      simp only [Opt1Setup.twoCutSoFar] at hsub
      refine ⟨?_, ?_⟩
      · show st.remaining \ C.twoMiddle ⊆
          C.refinement.survivors \ C.twoCutSoFar Opt1OptionTwoStage.finished
        simp only [Opt1Setup.twoCutSoFar]
        intro x hx
        rw [Finset.mem_sdiff] at hx
        have h := hsub hx.1
        rw [Finset.mem_sdiff] at h ⊢
        simp only [Finset.mem_union, not_or] at h ⊢
        exact ⟨h.1, h.2, hx.2⟩
      · intro _ x hx
        exact hinv.vGone (Or.inl hstage) x (Finset.sdiff_subset hx)

/-- The initial configuration of Option 2 satisfies the invariant. -/
theorem opt1OptionTwo_invariant_start (C : M.Opt1Setup) :
    M.Opt1OptionTwoInvariant C (opt1OptionTwoStart C) := by
  classical
  refine ⟨?_, ?_⟩
  · show C.refinement.survivors ⊆
      C.refinement.survivors \ C.twoCutSoFar Opt1OptionTwoStage.detachFirst
    simp only [Opt1Setup.twoCutSoFar, Finset.sdiff_empty]
    exact Finset.Subset.refl _
  · rintro (h | h) <;> exact Opt1OptionTwoStage.noConfusion h

/-- The invariant travels along an execution of Option 2. -/
theorem opt1OptionTwo_invariant_of_reaches {C : M.Opt1Setup}
    {st fin : Opt1OptionTwoState M} (hreach : M.Opt1OptionTwoReaches C st fin)
    (hinv : M.Opt1OptionTwoInvariant C st) :
    M.Opt1OptionTwoInvariant C fin := by
  induction hreach with
  | refl => exact hinv
  | tail _ hstep ih =>
      obtain ⟨A, hA⟩ := hstep
      exact hA.opt1OptionTwoInvariant ih

/-- **Definition 12.14, Option 2**: "cuts `M` completely into elementary
molecules".  When the execution of Option 2 has performed its whole printed
cutting sequence, no atom of the refined molecule is left. -/
theorem opt1OptionTwo_remaining_eq_empty (C : M.Opt1Setup)
    {st : Opt1OptionTwoState M} (hinv : M.Opt1OptionTwoInvariant C st)
    (hs : st.stage = .finished) : st.remaining = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro a ha
  have hV := hinv.vGone (Or.inr hs) a ha
  have hcut := hinv.subset ha
  rw [Finset.mem_sdiff, hs] at hcut
  simp only [Opt1Setup.twoCutSoFar, Finset.mem_union, not_or] at hcut
  obtain ⟨hsurv, ⟨hAbove, hBelow⟩, hMiddle⟩ := hcut
  rw [C.refinement.mem_survivors] at hsurv
  rw [Opt1Setup.above, C.refinement.mem_atomsThinIoi, not_and] at hAbove
  rw [Opt1Setup.twoBelow, Finset.mem_union, not_or, Opt1Setup.below,
    C.refinement.mem_atomsThinIio, not_and, Opt1Setup.isolated,
    Finset.mem_sdiff, not_and_or, not_not] at hBelow
  rw [Opt1Setup.twoMiddle, Finset.mem_union, not_or,
    C.refinement.mem_atomsAtThin, not_and, C.refinement.mem_atomsThinIoo,
    not_and] at hMiddle
  have hne : C.refinement.thinLayer a ≠ C.zetaU := hMiddle.1 hsurv
  have hltU : (C.refinement.thinLayer a).Lt C.zetaU := by
    rcases ThinLayer.lt_trichotomy (C.refinement.thinLayer a) C.zetaU with
      h | h | h
    · exact h
    · exact absurd h hne
    · exact absurd (hAbove hsurv) (fun hcon => hcon h)
  have hnotIoo := hMiddle.2 hsurv
  rw [not_and] at hnotIoo
  have hnotLow : ¬ C.zetaD.Lt (C.refinement.thinLayer a) := fun h =>
    hnotIoo h hltU
  have hEq : C.refinement.thinLayer a = C.zetaD := by
    rcases ThinLayer.lt_trichotomy C.zetaD (C.refinement.thinLayer a) with
      h | h | h
    · exact absurd h hnotLow
    · exact h.symm
    · exact absurd h (fun hcon => hBelow.1 hsurv hcon)
  rcases hBelow.2 with h | h
  · exact h ((C.refinement.mem_atomsAtThin C.zetaD a).mpr ⟨hsurv, hEq⟩)
  · exact hV h

/-- **Definition 12.14, Option 2, run to the end.**  Option 2 has a legal
execution from the whole refined molecule that performs its whole printed
cutting sequence and leaves nothing behind. -/
theorem opt1OptionTwo_exists_complete_run (M : RawIncidence)
    (hacyclic : M.ParentAcyclic) (C : M.Opt1Setup) :
    ∃ fin : Opt1OptionTwoState M,
      M.Opt1OptionTwoReaches C (opt1OptionTwoStart C) fin ∧
        fin.stage = .finished ∧ fin.remaining = ∅ := by
  obtain ⟨fin, hreach, hstage⟩ :=
    M.opt1OptionTwo_exists_terminal_run_initial hacyclic C
  exact ⟨fin, hreach, hstage, opt1OptionTwo_remaining_eq_empty C
    (opt1OptionTwo_invariant_of_reaches hreach
      (opt1OptionTwo_invariant_start C)) hstage⟩

/-! ## Definition 12.14, Option 1, and Proposition 12.15(3) together -/

/-- **Definition 12.14, Option 1, run from the refined molecule, together with
the first sentence of Proposition 12.15(3).**  Option 1 has a legal execution
that performs its whole printed cutting sequence, and the molecule `M_UD` it
leaves behind is exactly the union of the surviving parts of `M~_{zetaU}`,
`M~_{zetaD}` and `Y`. -/
theorem opt1_exists_run_with_remaining (M : RawIncidence)
    (hacyclic : M.ParentAcyclic) (C : M.Opt1Setup) :
    ∃ fin : Opt1State M, M.Opt1Reaches C (opt1Start C) fin ∧
      fin.stage = .finished ∧
      fin.remaining = fin.remaining ∩ C.refinement.atomsAtThin C.zetaU ∪
        fin.remaining ∩ C.refinement.atomsAtThin C.zetaD ∪
        fin.remaining ∩ C.Ycomp := by
  obtain ⟨fin, hreach, hstage⟩ :=
    M.opt1_exists_terminal_run_initial hacyclic C
  exact ⟨fin, hreach, hstage, opt1_terminal_remaining_eq C
    (opt1_invariant_of_reaches hreach (opt1_invariant_start C)) hstage⟩

end RawIncidence

end Boltzmann.Molecule
