module

public import Boltzmann.Molecule.Cutting.Down
public import Boltzmann.Molecule.Cutting.Prop122DownOne
public import Boltzmann.Molecule.Cutting.RefinedLayers
public import Boltzmann.Molecule.Cutting.TreeCount

/-!
# Definition 12.14 and Proposition 12.15: the UD molecule

Locked source: arXiv:2408.07818v3 (Deng-Hani-Ma), printed pages 146-149.

## Definition 12.12, the inequalities that select the thin layers

Printed pages 142-143, the three displayed formulas, verbatim:

> `s_{l1-1} >= (C7*)^{-(l1-1)} rho;   s_{l'} < (C7*)^{-l'} rho <= (C7*)^{-1}
> s_{l1-1},  for all l1 <= l' <= l,`                              `(12.23)`

> `u*_{gamma-1} >= (C6*)^{-gamma} rho',   u*_gamma < (C6*)^{-gamma-1} rho'
> <= (C6*)^{-1} u*_{gamma-1}.`                                    `(12.24)`

> `v*_{zetaD} >= (C5*)^{-n(zetaD)} rho'',   v*_zeta < (C5*)^{-n(zeta)} rho''
> <= (C5*)^{-1} v*_{zetaD},   for all zetaD < zeta <= zeta0,`      `(12.25)`

> "where `n(zeta)` is the number of thin layers below or equal to `zeta`.
> Define also `v*_{zetaD} := rho'''`.  In the case when `zetaD` is absent, we
> also define `rho''' := rho''`."

## Definition 12.14

Printed page 145, verbatim:

> "Definition 12.14.  Recall the layer selection process in Definition 12.12
> and the definition of `Y` in Proposition 12.13.  Define also the set `V` to
> be the union of all components of `M~_{zetaD}` that are connected to
> `M~_{zetaU} u Y` by a bond, and let `G` be the number of those components of
> `V` that are connected to `M~_{zetaU} u M~_{(zetaD:zetaU)}` by at least two
> bonds.  Below we define two options of cutting sequences to be applied to
> `M`.
>   * Option 1.  We perform the following cutting operations (note that if
>     `zetaD` is absent, then the steps here involving `M~_{zetaD}` and
>     `M~_{<zetaD}` will be skipped); see Figure 52.
>      (i) We cut `M~_{[zetaD:zetaU]}` as free, then cut `M~_{>zetaU}` as free
>          from `M~_{>zetaU} u M~_{<zetaD}` and cut it into elementary
>          molecules using UP, then cut `M~_{<zetaD}` into elementary molecules
>          using DOWN.
>     (ii) We cut as free all the components of `M~_{(zetaD:zetaU)}` (or
>          `M~_{<zetaU}` if `zetaD` is absent) not in `Y`, and cut each of them
>          into elementary molecules using UP.  If any atom in `M~_{zetaU}` or
>          `M~_{zetaD}` becomes deg 2 then we cut it as free, and repeat until
>          there is no deg 2 atom in `M~_{zetaU}` and `M~_{zetaD}`.
>    (iii) We cut as free all components of `M~_{zetaD}` that are not connected
>          to `M~_{zetaU} u Y` by a bond, and cut each of them into elementary
>          molecules using DOWN.
>     After the cutting sequence in Option 1, define the remaining molecule to
>     be `M_UD` (or `M_U` if `zetaD` is absent); it contains parts of
>     `M~_{zetaU}`, `M~_{zetaD}` and `Y` and will be studied in Section 13.
>   * Option 2.  This cutting sequence applies only to the case where `zetaD`
>     exists, and cuts `M` completely into elementary molecules.  We perform
>     the following cutting operations, see Figure 53.
>      (i) With `V` defined as above, we cut
>          `M~_{zetaU} u M~_{(zetaD:zetaU)} u V` as free, then cut
>          `M~_{>zetaU}` as free from
>          `M~_{<zetaD} u M~_{>zetaU} u (M~_{zetaD}\V)` and cut it into
>          elementary molecules using UP, then cut
>          `M~_{<zetaD} u (M~_{zetaD}\V)` into elementary molecules using DOWN.
>     (ii) If a component of `V` has only one bond connecting to
>          `M~_{zetaU} u M~_{(zetaD:zetaU)}`, then cut it as fixed, otherwise
>          cut it as free.  Then cut each component into elementary molecules
>          using DOWN, and then cut `M~_{zetaU} u M~_{(zetaD:zetaU)}` into
>          elementary molecules using UP."

Figure 51, printed page 143, verbatim:

> "Figure 51.  The full layer selection algorithm (Definition 12.12).
> Compared to the toy case (Definition 11.23, Figure 40), we have an extra step
> of layer refining and selecting `zetaU`.  Here the blue particle lines are in
> `r(M_{l1-1})`, but we only care for those in `S` (i.e. those that have atoms
> in the thin layer `M~_{zetaU}` but not in lower thin layers within `M_{l1}`).
> Another difference is that there are exceptional components in
> `M~_{(zetaD:zetaU)}` (the red ones, compared to the green ones in `Y`) that
> contain cycles, or intersect a particle line not in `S`, or intersect two
> particle lines in `S`.  These will be cut in Definition 12.14, Option 1
> below."

Figure 52, printed page 145, verbatim:

> "Figure 52.  The result of Option 1 in Definition 12.14, starting from Figure
> 51.  We cut as free all exceptional components in `M~_{(zetaD:zetaU)}\Y` (red
> components in Figure 51), so we are only left with `Y` (green components).
> We also subsequently cut any atom that becomes deg 2 in `M~_{zetaU}` or
> `M~_{zetaD}` (the ones marked by green star in Figure 51).
>   In the end `M_U` becomes a forest, while `M_D` is still a forest.  The
> number of `{4}` molecules created is bounded using Proposition 12.13; in
> addition, this will create fixed ends in both `M_U` and `M_D`, but only
> bottom fixed ends in the former and only top fixed ends in the latter, which
> is all we need."

Figure 53, printed page 146, verbatim:

> "Figure 53.  Illustration of Option 2 (and Option 1) in Definition 12.14.
> Among the connected components of `M~_{zetaD}`, components 4 ~ 5 do not
> belong to `V` and will be ignored in either option; components 1 ~ 3 belong
> to `V`, but only 1 ~ 2 count in the `G` components (i.e. `G = 2`).  By
> Definition 12.14, in Option 2, components 1 ~ 2 are cut as free, and 3 is cut
> as fixed.  In Option 1, component 3 will be included in `M_U`, and 1 ~ 2
> remain in `M_D`."

## Proposition 12.15

Printed pages 146-147, verbatim:

> "Proposition 12.15.  Recall `G` defined in Definition 12.14.  For Options 1
> and 2 in Definition 12.14, we have the followings.
>   (1) The contribution of cuttings in Option 1 to `#{4}` is at most
>       `100(C5*)^{-1} . rho'''`.  If `zetaD` is absent, then see Figure 54,
>       after Option 1, we can choose at least `(rho'''/2)` particle lines
>       `p in S` such that
>        (a) there exists a subset `T(p)` of `M_U\M~_{zetaU} = Y` which is
>            either empty or a component of `Y`;
>        (b) if `T(p) != empty` then it is a tree and has only one bond
>            connecting to `M~_{zetaU}`, which is along `p`;
>        (c) consider the set `E0` of all bottom free ends `e` at atoms in
>            `T(p)` (or along `p` if `T(p) = empty`) for all the chosen `p`,
>            then for at least `rho'''/4` chosen particle lines `p`, there
>            exist `e in E0` at an atom in `T(p)` or along `p`, such that an
>            initial link exists between `e` and `e'`, where `e' != e` either
>            belongs to `E0` or has an atom in some component already cut in
>            Option 1.
>   (2) If `zetaD` exists, then after Option 2, `M` is cut into elementary
>       molecules with `#{33B} = #{44} = 0`.  We also have
>       `#{4} <= 100(C5*)^{-1} . rho''' + G` (note here `G` equals the number of
>       components of `V` that are cut as free in Option 2 (ii)).  Moreover,
>       each atom in `V` belongs to a `{3}` or `{4}` molecule.
>   (3) If `zetaD` exists, then after Option 1, the molecule `M_UD` consists of
>       parts of `M~_{zetaU}`, parts of `M~_{zetaD}`, and `Y`.  Define `M_U` to
>       be the union of `M~_{zetaU}` and `Y`, and all the components in
>       `M~_{zetaD}` that are full (after Option 1) and have exactly one bond
>       connecting to `M~_{zetaU} u Y`.  Let also `M_D := M_UD\M_U` (which is a
>       subset of `M~_{zetaD}`).  Then we have the following properties for
>       `M_U` and `M_D`:
>        (a) Each of `M_U` and `M_D` is a forest and has no deg 2 atoms.  No
>            atom in `M_D` is a parent of any atom in `M_U`, and `M_U` (resp.
>            `M_D`) has no C-top (resp. C-bottom) fixed end.
>        (b) The number of full (i.e. all deg 4) components of `M_U` is at most
>            `10(C5*)^{-1} . rho'''`.  The number of components of `M_D` is
>            `>= G`.  Each component in `M_D` either has at `>= 2` bonds
>            connecting to `M_U`, or has one bond connecting to `M_U` and one
>            deg 3 atom.
>        (c) Define the set of UD connections to be the set of bonds connecting
>            an atom in `M_U` and an atom in `M_D`.  We say two UD connections
>            are connected via `M_D`, if the `M_D` endpoints of them belong to
>            the same connected component of `M_D`.  Then, there exist at least
>            `(rho'''/4)` many UD connections, such that each UD connection is
>            either connected to another UD connection via `M_D`, or has its
>            `M_D` endpoint belonging to component of `M_D` that contains a
>            deg 3 atom."

Figure 54, printed page 146, verbatim:

> "Figure 54.  Proposition 12.15 (1).  Here `pj in S` are the particle lines in
> Proposition 12.15 (1) colored in red, with the corresponding set `T(pj)` and
> initial links."

Figure 55, printed page 149, verbatim:

> "Figure 55.  Proof of Proposition 12.15 (3c).  Here the two particle lines
> `p` and `p'` are connected via `M~_{zetaD} u Y` but are not connected if
> without `M~_{zetaD}`.  Therefore, the path connecting them must first enter
> `M~_{zetaD}` and then exit `M~_{zetaD}`, which leads to two UD connections
> `e` and `e'` that are connected via `M_D` (so by definition both of them will
> be good).  If `e` is not broken in any subsequent cutting, it is easy to see
> that `e` will remain good (either with connection to `e'`, or with a deg 3
> atom)."

Footnote 15, printed page 148, attached to the proof of Proposition 12.15(3a),
verbatim:

> "This is because, each component of `Y` contains an atom in a particle line
> in `S` (this atom must belong to some layer `M_{l'}` (`l' <= l1 - 1`) by
> definition of `S`).  If it is connected to `M~_{zetaU} subset M_{l1}` by a
> bond, then there must exist such a bond connecting an atom in `M_{l'}`
> (`l' <= l1 - 1`) to an atom in `M_{l1}`; by Proposition 10.4 (5) this
> particle line must belong to `p(M_{l1}) n p(M_{l1-1}) = r(M_{l1-1})`, so by
> definition of `Y` in Proposition 12.13, this particle line (and this bond)
> must be unique."

## What this file contains

*Bonds of the uncut molecule and bonds of a cut molecule.*  `udBondsBetween`
is the set of bonds of `M` joining two atom sets; `udIntactBondsBetween` cuts
that set down to the bonds whose maximal ov-segment is still intact in a given
cut state (Definition 8.3(2)), which is this project's criterion for a bond
surviving a cutting sequence.  Definition 12.14 speaks of the uncut molecule
and uses the first; every clause of Proposition 12.15 that counts bonds of the
molecule left by a cutting sequence uses the second.

*Definition 12.14.*  `definition1214V` and `definition1214G` are the printed
set `V` and number `G`, for abstract atom sets; `definition1214LayerV` and
`definition1214LayerG` specialise them to the thin layers `M~_{zetaD}`,
`M~_{zetaU}` and `M~_{(zetaD:zetaU)}` of Definition 12.8.  The atom sets
removed by each numbered step of the two options are `definition1214Option1...`
and `definition1214Option2...`, and `definition1214Option1Remaining` is the set
`M_UD` surviving Option 1.  Both halves of the printed sentence "it contains
parts of `M~_{zetaU}`, `M~_{zetaD}` and `Y`" are proved:
`ud_definition1214Option1Remaining_subset` places `M_UD` inside
`M~_{zetaU} u M~_{zetaD} u Y`, and `ud_Y_subset_definition1214Option1Remaining`
is the other half, that `Y` survives Option 1 entire, which is what
Proposition 12.15(3) uses when it puts the whole of `Y` into `M_U`.

*The sets `M_U` and `M_D`.*  `udUpSet` and `udDownSet` are Proposition
12.15(3)'s definitions of `M_U` and `M_D` from the molecule `M_UD` left by
Option 1.  That they are disjoint, that they exhaust `M_UD`, and the printed
parenthesis "which is a subset of `M~_{zetaD}`" are proved
(`ud_disjoint_udUpSet_udDownSet`, `ud_udUpSet_union_udDownSet`,
`ud_udDownSet_option1_subset_atomsAtThin`).

*The UD molecule.*  `UDMolecule` is Proposition 12.15(3a) as a structure.  It
has ten fields: the two atom sets `M_U` and `M_D`, which are data; their
disjointness, which comes not from (3a) but from Proposition 12.15(3)'s "Let
also `M_D := M_UD\M_U`"; and the SEVEN clauses of the printed sentence (3a),
namely two forest clauses, two no-deg-2 clauses, the parenthood direction, and
the two distinct fixed-end clauses, one for C-top ends in `M_U` and one for
C-bottom ends in `M_D`.  Nothing in it asserts any conclusion of Proposition
12.15(3b) or (3c).  `udExampleUD` is a UD molecule constructed on explicit
finite incidence data, so the ten fields are proved simultaneously satisfiable
rather than assumed; that witness has no bond and an empty `M_D`, so it says
nothing about the quantitative clauses (gap 11).

*The quantitative clauses.*  `UDMolecule.FullUpComponentBound`,
`UDMolecule.DownComponentCountBound`, `UDMolecule.DownComponentAlternative` and
`UDMolecule.UDConnectionBound` are the four clauses of Proposition 12.15(3b)
and (3c); `UDMolecule.Proposition1215Three` is their conjunction.  A UD
connection (`UDMolecule.IsConnection`) is a bond of `M_UD`, so it carries the
intactness requirement, and `ud_udConnections_eq_udIntactBondsBetween`
identifies the set of UD connections with the surviving bonds joining `M_U` to
`M_D`.  The printed `G` of (3b) enters `DownComponentCountBound` as a bare
natural number (gap 4).  The two implications between the clauses that follow
from the definitions alone are proved:
`ud_isGoodConnection_of_downComponentAlternative` (the alternative of (3b)
makes every UD connection good in the sense of (3c)) and
`ud_downComponentNumber_le_card_udConnections` (each component of `M_D`
contributes its own UD connection).

*Proposition 12.15(1) and (2).*  `udOption1FourBound` and `udOption2FourBound`
are the two `#{4}` bounds; `udOption2NoThirtyThreeBFortyFour` for the parts of
Option 2 cut with UP, `udOption2NoThirtyThreeBFortyFourDown` for the parts cut
with DOWN, and `udOption2AtomIsThreeOrFour` are the remaining sentences of (2).
These three are statements about the elementary molecules that Option 2
actually produces, so each is read off a recorded execution of one of the
algorithms of Definition 12.1: `udUpStepOccursIn` and `udDownStepOccursIn` say
that an execution factors through the step that cuts a given piece,
`fin.remaining = ∅` is the printed "cut it into elementary molecules", and
`ud_exists_upStep_cut` and `ud_exists_downStep_cut` show that every atom the
execution starts from is then cut by one of its steps.  The DOWN half is not
only stated but proved: `ud_downRun_option2NoThirtyThreeBFortyFour` derives it
from Proposition 12.2(1) for DOWN for every execution of DOWN that starts from
a configuration carrying the structural invariant and (MONO), and
`ud_exists_downRun_option2NoThirtyThreeBFortyFour` exhibits an execution that
meets those hypotheses, so the statement is not vacuous.  For (1),
`udProposition1215OneTree` is clauses (a) and (b) for a single chosen particle
line, `udProposition1215ZeroEnds` is the set `E0`, `udProposition1215EndAt` is
the phrase "at an atom in `T(p)` or along `p`", `udProposition1215OneLink` is
the initial-link clause of (c) for one end, and `udProposition1215OneCount`
assembles them into the two printed counting clauses: at least `rho'''/2`
chosen particle lines satisfying (a) and (b), and at least `rho'''/4` of the
chosen lines carrying the initial link of (c).

*What is NOT formalized: the gap list.*

1. The cutting sequences of Definition 12.14 are recorded here by the atom sets
   each numbered step removes (`definition1214Option1...`,
   `definition1214Option2...`), not run as executions of UP and DOWN; the deg-2
   sweep of Option 1(ii) enters `definition1214Option1Remaining` as the
   abstract parameter `degTwoCut`.  Option 1 IS run as a staged execution on
   `M` itself in `Option1Run`, which is downstream of this file; nothing here
   connects the two descriptions.
2. `udOption2NoThirtyThreeBFortyFour` and
   `udOption2NoThirtyThreeBFortyFourDown` take the execution as the parameters
   `st` and `fin`.  Option 2 cuts `M~_{>zetaU}` and the closing
   `M~_{zetaU} u M~_{(zetaD:zetaU)}` with UP, and
   `M~_{<zetaD} u (M~_{zetaD}\V)` and each component of `V` with DOWN, and
   nothing here forces the recorded executions to be those.  The printed
   `#{33B} = #{44} = 0` is moreover a count over the whole cutting SEQUENCE,
   which gap 4 says this development does not have; what the two predicates
   say is that no step of the recorded execution cuts a `{33B}` or a `{44}`
   piece.
3. `udOption2AtomIsThreeOrFour` takes the execution of DOWN as the parameters
   `st` and `fin`.  Nothing here forces `st` to be a component of the set `V`
   of `definition1214LayerV`, nor forces the executions of the several
   components to be the ones Option 2(ii) performs; the caller chooses them.
4. The count `#{4}` of Definition 8.11 over a whole cutting SEQUENCE does not
   exist in this development.  `UpTrace` counts the `{4}` pieces of a single
   execution of UP, but Option 1 and Option 2 are sequences of several
   executions of UP and DOWN on different parts of `M`, so the total enters
   `udOption1FourBound` and `udOption2FourBound` as the parameter `fourCount`,
   and `G` enters `udOption2FourBound` as a bare natural number rather than as
   `definition1214LayerG`.  The printed `G` of clause (3b) enters
   `UDMolecule.DownComponentCountBound` as a bare natural number in the same
   way, so on its own that clause holds of every UD molecule at `G = 0`.  Both
   parameters are instantiated downstream: `Prop1215ThreeB` supplies
   `definition1214LayerG` for clause (3b), and `Prop1215Options` ties the `G`
   of `udOption2FourBound` to the components of `V` that Option 2(ii) does not
   cut as fixed.
5. The initial-link matching of Definition 3.1 is outside this import closure,
   so it enters Proposition 12.15(1)(c) as the parameter `initialLink`.
6. In `udProposition1215OneCount` the cut state `state`, the set `Y`, the thin
   layer `upperLayer` and the atoms `alreadyCut` of the components already cut
   are parameters.  Nothing in the predicate ties `state` to the molecule left
   by Option 1, `Y` to Proposition 12.13's `Y`, or `alreadyCut` to the atoms
   Option 1 removes; in particular the printed identification
   `M_U \ M~_{zetaU} = Y` of clause (1a) is not expressed.  For EVERY `Y` the
   assignment `T := fun _ => ∅` satisfies clauses (a) and (b), by the left
   disjunct of `udProposition1215OneTree`, so those two clauses carry no force
   on their own; the paper permits this ("the case `l1 = 1` is similar, in
   which case each `T(p)` will be empty", page 147), so the predicate is
   faithful, but the content of (1) sits in the two counting clauses.
7. Connected components of `M_U` and `M_D` (`bondComponentNumber`,
   `componentOfClass`, `SameDownComponent`) and the forest clauses
   (`IsForestIn`) are read with the bonds of `M` lying inside the set, not with
   the bonds surviving in `M_UD`; a state-relative component theory does not
   exist in this development, and Proposition 12.17 reads components the same
   way.
8. With one exception no clause of Proposition 12.15 is proved here: the
   printed proofs rest on Definition 12.12, Propositions 12.9, 12.13, 10.4 and
   Remark 10.6, which are not available in this import closure.  The exception
   is the `{33B}`/`{44}` sentence of (2) for the parts of Option 2 cut with
   DOWN, which `ud_downRun_option2NoThirtyThreeBFortyFour` derives from
   Proposition 12.2(1) for DOWN (`Boltzmann.Molecule.Cutting.Prop122DownOne`);
   the UP half is proved the same way in `Prop1215Options`, downstream of this
   file.
9. `definition1214Option1CutMiddle` is the naive set difference
   `M~_{(zetaD:zetaU)} \ Y`, whereas Option 1(ii) cuts "all the components of
   `M~_{(zetaD:zetaU)}` ... not in `Y`".  The two agree when `Y` is a union of
   components of `M~_{(zetaD:zetaU)}`, which is how Proposition 12.13 produces
   `Y` but which no hypothesis on the bare parameter `Y` records;
   `ud_definition1214Option1CutMiddle_component_closed` proves the agreement
   from that hypothesis.  The sibling `definition1214Option1CutIsolated` needs
   no such hypothesis, since the set it subtracts is a union of components by
   the construction of `definition1214V`.
10. Nothing in the structure `UDMolecule` ties `up` to `udUpSet`, `down` to
   `udDownSet`, or `carrier` to `definition1214Option1Remaining`; that
   identification is made downstream, by `opt1UDMolecule` in `Option1Run`.
   Within the structure, `downNotParentOfUp` is the one field read in the
   UNCUT molecule, since `M.Parent` quantifies over all bond edges of `M` and
   not only over those intact in `M_U u M_D`.  That makes the field stronger
   than the printed "after Option 1" reading, which is the direction a
   hypothesis can afford; page 148 argues the clause in `M` itself ("clear
   from properties of the thin layers").
11. `udExampleUD` witnesses only the ten fields of `UDMolecule`.  It has no
   bond and its `M_D` is empty, so it carries no UD connection, no deg 3 atom
   and no component of `M_D`; `UDConnectionBound rhoThird` holds of it only
   for `rhoThird <= 0`, and the clauses of (3b) and (3c) are not shown
   non-vacuously satisfiable anywhere in this file.
12. The parenthesis of Proposition 12.15(2), "note here `G` equals the number
   of components of `V` that are cut as free in Option 2 (ii)", is not stated.
   Both sides are present (`definition1214G` and
   `definition1214Option2CutAsFixed`), but the identity needs the
   correspondence between the components of `V` and the components of
   `M~_{zetaD}` lying inside `V`, which is not developed here.
13. `udInequality1223`, `udInequality1224` and `udInequality1225` transcribe
   (12.23)-(12.25) of Definition 12.12 for the record and have no consumer:
   the development's working form of those inequalities is the field list of
   `Definition1212Upper` and `Definition1212` in `LayerSelection`, which is
   not in this import closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## Bonds joining two atom sets -/

/-- The bond identities of the UNCUT molecule with one endpoint in `X` and the
other in `W`.

Definition 12.14 counts "bonds connecting" one atom set to another before any
cutting has taken place; the endpoints of a bond are the two atoms selected by
the orientation certificate, so this is a set of bond identities and parallel
bonds are counted separately.  Every clause of Proposition 12.15 that speaks of
the bonds of a CUT molecule uses `udIntactBondsBetween` instead. -/
noncomputable def udBondsBetween (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (X W : Finset M.Atom) :
    Finset M.BondEdge := by
  classical
  exact Finset.univ.filter fun e =>
    (hbond.parentAtom e ∈ X ∧ hbond.childAtom e ∈ W) ∨
      (hbond.parentAtom e ∈ W ∧ hbond.childAtom e ∈ X)

/-- Membership in the set of bonds joining two atom sets. -/
theorem ud_mem_udBondsBetween (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (X W : Finset M.Atom)
    (e : M.BondEdge) :
    e ∈ M.udBondsBetween hbond X W ↔
      (hbond.parentAtom e ∈ X ∧ hbond.childAtom e ∈ W) ∨
        (hbond.parentAtom e ∈ W ∧ hbond.childAtom e ∈ X) := by
  classical
  simp [udBondsBetween]

/-- "Connected by a bond" is symmetric in the two atom sets. -/
theorem ud_udBondsBetween_comm (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (X W : Finset M.Atom) :
    M.udBondsBetween hbond X W = M.udBondsBetween hbond W X := by
  ext e
  rw [M.ud_mem_udBondsBetween, M.ud_mem_udBondsBetween]
  tauto

/-- Enlarging either atom set can only add joining bonds. -/
theorem ud_udBondsBetween_subset (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {X W X' W' : Finset M.Atom}
    (hX : X ⊆ X') (hW : W ⊆ W') :
    M.udBondsBetween hbond X W ⊆ M.udBondsBetween hbond X' W' := by
  intro e he
  rw [M.ud_mem_udBondsBetween] at he ⊢
  rcases he with ⟨hp, hc⟩ | ⟨hp, hc⟩
  · exact Or.inl ⟨hX hp, hW hc⟩
  · exact Or.inr ⟨hW hp, hX hc⟩

/-- A joining bond really joins an atom of one set to an atom of the other. -/
theorem ud_bondBetween_of_mem_udBondsBetween (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {X W : Finset M.Atom}
    {e : M.BondEdge} (he : e ∈ M.udBondsBetween hbond X W) :
    ∃ a ∈ X, ∃ b ∈ W, M.BondBetween e.1 a b := by
  have hvia := hbond.parentVia_endpoints e
  rw [M.ud_mem_udBondsBetween] at he
  rcases he with ⟨hp, hc⟩ | ⟨hp, hc⟩
  · exact ⟨_, hp, _, hc, Or.inl hvia⟩
  · exact ⟨_, hc, _, hp, Or.inr hvia⟩

/-! ## Bonds that survive a cut -/

/-- The bonds joining `X` to `W` that are still bonds in the cut state
`state`.

Definition 8.3(2) destroys a bond exactly when some atom of its maximal
ov-segment is cut away, so a bond of `M` is still a bond of the cut state
`state` precisely when `M.SegmentIntact state` holds of it.  Every conclusion
of Proposition 12.15 that counts "bonds connecting" two atom sets OF THE CUT
MOLECULE is read with this set rather than with `udBondsBetween`, which reads
the bonds of the uncut `M`. -/
noncomputable def udIntactBondsBetween (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (state X W : Finset M.Atom) :
    Finset M.BondEdge := by
  classical
  exact (M.udBondsBetween hbond X W).filter fun e => M.SegmentIntact state e.1

/-- Membership in the set of surviving bonds joining two atom sets. -/
theorem ud_mem_udIntactBondsBetween (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (state X W : Finset M.Atom)
    (e : M.BondEdge) :
    e ∈ M.udIntactBondsBetween hbond state X W ↔
      ((hbond.parentAtom e ∈ X ∧ hbond.childAtom e ∈ W) ∨
          (hbond.parentAtom e ∈ W ∧ hbond.childAtom e ∈ X)) ∧
        M.SegmentIntact state e.1 := by
  classical
  rw [udIntactBondsBetween, Finset.mem_filter, M.ud_mem_udBondsBetween]

/-- A surviving joining bond is in particular a joining bond. -/
theorem ud_udIntactBondsBetween_subset (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (state X W : Finset M.Atom) :
    M.udIntactBondsBetween hbond state X W ⊆ M.udBondsBetween hbond X W := by
  classical
  exact Finset.filter_subset _ _

/-- "Connected by a surviving bond" is symmetric in the two atom sets. -/
theorem ud_udIntactBondsBetween_comm (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (state X W : Finset M.Atom) :
    M.udIntactBondsBetween hbond state X W =
      M.udIntactBondsBetween hbond state W X := by
  classical
  rw [udIntactBondsBetween, udIntactBondsBetween, M.ud_udBondsBetween_comm]

/-- A surviving joining bond really joins an atom of one set to an atom of the
other. -/
theorem ud_bondBetween_of_mem_udIntactBondsBetween (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {state X W : Finset M.Atom}
    {e : M.BondEdge} (he : e ∈ M.udIntactBondsBetween hbond state X W) :
    ∃ a ∈ X, ∃ b ∈ W, M.BondBetween e.1 a b :=
  M.ud_bondBetween_of_mem_udBondsBetween hbond
    (M.ud_udIntactBondsBetween_subset hbond state X W he)

/-! ## Definition 12.14: the set `V` and the number `G` -/

/-- **Definition 12.14.**  "the set `V` ... the union of all components of
`M~_{zetaD}` that are connected to `M~_{zetaU} u Y` by a bond".

`D` is the printed `M~_{zetaD}` and `W` the printed `M~_{zetaU} u Y`. -/
noncomputable def definition1214V (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (D W : Finset M.Atom) :
    Finset M.Atom := by
  classical
  exact D.filter fun a => ∃ ha : a ∈ D,
    (M.udBondsBetween hbond (M.componentOfAtomIn D ⟨a, ha⟩) W).Nonempty

/-- Membership in the set `V`: the component of the atom inside `M~_{zetaD}`
is joined to `M~_{zetaU} u Y` by a bond. -/
theorem ud_mem_definition1214V (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (D W : Finset M.Atom)
    (a : M.Atom) :
    a ∈ M.definition1214V hbond D W ↔ ∃ ha : a ∈ D,
      (M.udBondsBetween hbond (M.componentOfAtomIn D ⟨a, ha⟩) W).Nonempty := by
  classical
  simp [definition1214V]

/-- The set `V` of Definition 12.14 is part of `M~_{zetaD}`. -/
theorem ud_definition1214V_subset (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (D W : Finset M.Atom) :
    M.definition1214V hbond D W ⊆ D := by
  classical
  exact Finset.filter_subset _ _

/-- **Definition 12.14.**  "`G` ... the number of those components of `V` that
are connected to `M~_{zetaU} u M~_{(zetaD:zetaU)}` by at least two bonds".

`D` is `M~_{zetaD}`, `W` is `M~_{zetaU} u Y` (so that the first conjunct says
the component belongs to `V`), and `W'` is
`M~_{zetaU} u M~_{(zetaD:zetaU)}`. -/
noncomputable def definition1214G (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (D W W' : Finset M.Atom) : ℕ := by
  classical
  exact (Finset.univ.filter fun c : M.BondComponent D =>
    (M.udBondsBetween hbond (M.componentOfClass D c) W).Nonempty ∧
      2 ≤ (M.udBondsBetween hbond (M.componentOfClass D c) W').card).card

/-- `G` never exceeds the number of components of `M~_{zetaD}`. -/
theorem ud_definition1214G_le (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (D W W' : Finset M.Atom) :
    M.definition1214G hbond D W W' ≤ M.bondComponentNumber D := by
  classical
  unfold definition1214G bondComponentNumber
  refine le_trans (Finset.card_filter_le _ _) ?_
  rw [Finset.card_univ]

/-! ## Definition 12.14 for the thin layers of Definition 12.8 -/

/-- Definition 12.14's set `V`, read off the thin layers `M~_{zetaD}`,
`M~_{zetaU}` and the set `Y` of Proposition 12.13. -/
noncomputable def definition1214LayerV (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {data : LayerData M}
    (R : data.Refinement) (zetaD zetaU : ThinLayer data.bounds)
    (Y : Finset M.Atom) : Finset M.Atom :=
  M.definition1214V hbond (R.atomsAtThin zetaD) (R.atomsAtThin zetaU ∪ Y)

/-- Definition 12.14's number `G`, read off the thin layers. -/
noncomputable def definition1214LayerG (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {data : LayerData M}
    (R : data.Refinement) (zetaD zetaU : ThinLayer data.bounds)
    (Y : Finset M.Atom) : ℕ :=
  M.definition1214G hbond (R.atomsAtThin zetaD) (R.atomsAtThin zetaU ∪ Y)
    (R.atomsAtThin zetaU ∪ R.atomsThinIoo zetaD zetaU)

/-- `V` is part of the thin layer `M~_{zetaD}`. -/
theorem ud_definition1214LayerV_subset (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {data : LayerData M}
    (R : data.Refinement) (zetaD zetaU : ThinLayer data.bounds)
    (Y : Finset M.Atom) :
    M.definition1214LayerV hbond R zetaD zetaU Y ⊆ R.atomsAtThin zetaD :=
  M.ud_definition1214V_subset hbond _ _

/-! ## Definition 12.14, Option 1: the atoms removed by each step -/

/-- Option 1(i): the atoms of `M~_{>zetaU}`, cut as free and then cut into
elementary molecules using UP. -/
def definition1214Option1CutAbove {data : LayerData M} (R : data.Refinement)
    (zetaU : ThinLayer data.bounds) : Finset M.Atom :=
  R.atomsThinIoi zetaU

/-- Option 1(i): the atoms of `M~_{<zetaD}`, cut into elementary molecules
using DOWN. -/
def definition1214Option1CutBelow {data : LayerData M} (R : data.Refinement)
    (zetaD : ThinLayer data.bounds) : Finset M.Atom :=
  R.atomsThinIio zetaD

/-- Option 1(ii): "all the components of `M~_{(zetaD:zetaU)}` (or `M~_{<zetaU}`
if `zetaD` is absent) not in `Y`", cut as free and then cut into elementary
molecules using UP.

SHORTFALL.  What is subtracted is the bare parameter `Y`, so this is the naive
set difference and not literally a union of components.  The two agree when `Y`
is a union of components of `M~_{(zetaD:zetaU)}`, which is how Proposition
12.13 produces `Y` but which nothing here forces;
`ud_definition1214Option1CutMiddle_component_closed` records the agreement
under that hypothesis.  The sibling `definition1214Option1CutIsolated` needs no
such hypothesis, because the set it subtracts is a union of components by the
construction of `definition1214V`. -/
def definition1214Option1CutMiddle {data : LayerData M} (R : data.Refinement)
    (zetaD zetaU : ThinLayer data.bounds) (Y : Finset M.Atom) :
    Finset M.Atom :=
  R.atomsThinIoo zetaD zetaU \ Y

/-- **Option 1(ii) removes whole components, when `Y` is a union of
components.**  If `Y` contains, with every one of its atoms of
`M~_{(zetaD:zetaU)}`, the whole component of that atom, then the atom set
Option 1(ii) cuts is again a union of components of `M~_{(zetaD:zetaU)}`, which
is what the printed step "all the components of `M~_{(zetaD:zetaU)}` ... not in
`Y`" cuts. -/
theorem ud_definition1214Option1CutMiddle_component_closed (M : RawIncidence)
    {data : LayerData M} (R : data.Refinement)
    (zetaD zetaU : ThinLayer data.bounds) (Y : Finset M.Atom)
    (hY : ∀ b : M.Atom, b ∈ Y → ∀ hb : b ∈ R.atomsThinIoo zetaD zetaU,
      M.componentOfAtomIn (R.atomsThinIoo zetaD zetaU) ⟨b, hb⟩ ⊆ Y)
    {a : M.Atom} (ha : a ∈ R.atomsThinIoo zetaD zetaU)
    (hcut : a ∈ definition1214Option1CutMiddle R zetaD zetaU Y) :
    M.componentOfAtomIn (R.atomsThinIoo zetaD zetaU) ⟨a, ha⟩ ⊆
      definition1214Option1CutMiddle R zetaD zetaU Y := by
  classical
  rw [definition1214Option1CutMiddle, Finset.mem_sdiff] at hcut
  intro b hb
  obtain ⟨hbIoo, hsame⟩ :=
    (M.mem_componentOfAtomIn (R.atomsThinIoo zetaD zetaU) ⟨a, ha⟩ b).mp hb
  rw [definition1214Option1CutMiddle, Finset.mem_sdiff]
  refine ⟨hbIoo, fun hbY => ?_⟩
  refine hcut.2 (hY b hbY hbIoo ?_)
  rw [M.mem_componentOfAtomIn]
  exact ⟨ha, Relation.EqvGen.symm _ _ hsame⟩

/-- Option 1(iii): the atoms of the components of `M~_{zetaD}` that are not
connected to `M~_{zetaU} u Y` by a bond, cut as free and then cut into
elementary molecules using DOWN.  These are exactly the atoms of `M~_{zetaD}`
outside the set `V` of Definition 12.14. -/
noncomputable def definition1214Option1CutIsolated (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {data : LayerData M}
    (R : data.Refinement) (zetaD zetaU : ThinLayer data.bounds)
    (Y : Finset M.Atom) : Finset M.Atom :=
  R.atomsAtThin zetaD \ M.definition1214LayerV hbond R zetaD zetaU Y

/-- **Definition 12.14, Option 1.**  The molecule `M_UD` remaining after the
whole cutting sequence.

The sweep "if any atom in `M~_{zetaU}` or `M~_{zetaD}` becomes deg 2 then we
cut it as free, and repeat until there is no deg 2 atom" is a nondeterministic
iteration whose execution is not modelled here; the set of atoms it removes
enters as the parameter `degTwoCut`. -/
noncomputable def definition1214Option1Remaining (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {data : LayerData M}
    (R : data.Refinement) (zetaD zetaU : ThinLayer data.bounds)
    (Y degTwoCut : Finset M.Atom) : Finset M.Atom :=
  R.survivors \ (definition1214Option1CutAbove R zetaU ∪
    definition1214Option1CutBelow R zetaD ∪
    definition1214Option1CutMiddle R zetaD zetaU Y ∪
    M.definition1214Option1CutIsolated hbond R zetaD zetaU Y ∪ degTwoCut)

/-- **Definition 12.14, Option 1**: `M_UD` lies inside
`M~_{zetaU} u M~_{zetaD} u Y`.

This is one half of Proposition 12.15(3)'s opening sentence "the molecule
`M_UD` consists of parts of `M~_{zetaU}`, parts of `M~_{zetaD}`, and `Y`", and
it is proved from the definition of the cut sets, not assumed.  The other half
is that `Y` survives entire, which is what the printed sentence says by writing
"parts of" only for the two thin layers; that half is
`ud_Y_subset_definition1214Option1Remaining`. -/
theorem ud_definition1214Option1Remaining_subset (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {data : LayerData M}
    (R : data.Refinement) (zetaD zetaU : ThinLayer data.bounds)
    (Y degTwoCut : Finset M.Atom) :
    M.definition1214Option1Remaining hbond R zetaD zetaU Y degTwoCut ⊆
      R.atomsAtThin zetaU ∪ R.atomsAtThin zetaD ∪ Y := by
  classical
  intro a ha
  rw [definition1214Option1Remaining, Finset.mem_sdiff] at ha
  obtain ⟨hsurv, hcut⟩ := ha
  rw [R.mem_survivors] at hsurv
  simp only [Finset.mem_union, not_or] at hcut
  obtain ⟨⟨⟨⟨hAbove, hBelow⟩, hMiddle⟩, _⟩, _⟩ := hcut
  rw [definition1214Option1CutAbove, R.mem_atomsThinIoi, not_and] at hAbove
  rw [definition1214Option1CutBelow, R.mem_atomsThinIio, not_and] at hBelow
  have hupper : (R.thinLayer a).Le zetaU :=
    (ThinLayer.not_lt_iff_le zetaU (R.thinLayer a)).mp (hAbove hsurv)
  have hlower : zetaD.Le (R.thinLayer a) :=
    (ThinLayer.not_lt_iff_le (R.thinLayer a) zetaD).mp (hBelow hsurv)
  have hupper' : (R.thinLayer a).Lt zetaU ∨ R.thinLayer a = zetaU := by
    rcases ThinLayer.lt_trichotomy (R.thinLayer a) zetaU with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h
        ((ThinLayer.not_lt_iff_le zetaU (R.thinLayer a)).mpr hupper)
  have hlower' : zetaD.Lt (R.thinLayer a) ∨ R.thinLayer a = zetaD := by
    rcases ThinLayer.lt_trichotomy zetaD (R.thinLayer a) with h | h | h
    · exact Or.inl h
    · exact Or.inr h.symm
    · exact absurd h
        ((ThinLayer.not_lt_iff_le (R.thinLayer a) zetaD).mpr hlower)
  rcases hupper' with hup | hup
  · rcases hlower' with hlow | hlow
    · have hIoo : a ∈ R.atomsThinIoo zetaD zetaU := by
        rw [R.mem_atomsThinIoo]
        exact ⟨hsurv, hlow, hup⟩
      have hY : a ∈ Y := by
        by_contra hnot
        exact hMiddle (by
          rw [definition1214Option1CutMiddle, Finset.mem_sdiff]
          exact ⟨hIoo, hnot⟩)
      exact Finset.mem_union_right _ hY
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      rw [R.mem_atomsAtThin]
      exact ⟨hsurv, hlow⟩
  · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
    rw [R.mem_atomsAtThin]
    exact ⟨hsurv, hup⟩

/-- **Definition 12.14, Option 1**: `Y` survives Option 1 entire.

Proposition 12.15(3)'s opening sentence writes "parts of" for `M~_{zetaU}` and
for `M~_{zetaD}` but not for `Y`, and the next sentence uses that at once,
defining `M_U` as "the union of `M~_{zetaU}` and `Y`, and ...".  The two
hypotheses are the printed facts about `Y`: it is a set of components of
`M~_{(zetaD:zetaU)}` (Proposition 12.13), and the deg-2 sweep of Option 1(ii)
cuts only atoms of `M~_{zetaU}` and `M~_{zetaD}`, so it does not touch `Y`. -/
theorem ud_Y_subset_definition1214Option1Remaining (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {data : LayerData M}
    (R : data.Refinement) (zetaD zetaU : ThinLayer data.bounds)
    (Y degTwoCut : Finset M.Atom)
    (hYIoo : Y ⊆ R.atomsThinIoo zetaD zetaU)
    (hYcut : Disjoint Y degTwoCut) :
    Y ⊆ M.definition1214Option1Remaining hbond R zetaD zetaU Y degTwoCut := by
  classical
  intro a ha
  obtain ⟨hdel, hlow, hup⟩ := (R.mem_atomsThinIoo zetaD zetaU a).mp (hYIoo ha)
  rw [definition1214Option1Remaining, Finset.mem_sdiff]
  refine ⟨(R.mem_survivors a).mpr hdel, ?_⟩
  simp only [Finset.mem_union, not_or]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro hmem
    rw [definition1214Option1CutAbove, R.mem_atomsThinIoi] at hmem
    exact ThinLayer.lt_irrefl _ (ThinLayer.lt_trans hup hmem.2)
  · intro hmem
    rw [definition1214Option1CutBelow, R.mem_atomsThinIio] at hmem
    exact ThinLayer.lt_irrefl _ (ThinLayer.lt_trans hlow hmem.2)
  · intro hmem
    rw [definition1214Option1CutMiddle, Finset.mem_sdiff] at hmem
    exact hmem.2 ha
  · intro hmem
    rw [definition1214Option1CutIsolated, Finset.mem_sdiff,
      R.mem_atomsAtThin] at hmem
    rw [hmem.1.2] at hlow
    exact ThinLayer.lt_irrefl zetaD hlow
  · exact Finset.disjoint_left.mp hYcut ha

/-! ## Definition 12.14, Option 2: the atoms removed by each step -/

/-- Option 2(i): the atoms of `M~_{zetaU} u M~_{(zetaD:zetaU)} u V`, cut as
free before anything else. -/
noncomputable def definition1214Option2CutFirst (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {data : LayerData M}
    (R : data.Refinement) (zetaD zetaU : ThinLayer data.bounds)
    (Y : Finset M.Atom) : Finset M.Atom :=
  R.atomsAtThin zetaU ∪ R.atomsThinIoo zetaD zetaU ∪
    M.definition1214LayerV hbond R zetaD zetaU Y

/-- Option 2(i): the atoms of `M~_{>zetaU}`, cut as free from
`M~_{<zetaD} u M~_{>zetaU} u (M~_{zetaD}\V)` and cut into elementary molecules
using UP. -/
def definition1214Option2CutAbove {data : LayerData M} (R : data.Refinement)
    (zetaU : ThinLayer data.bounds) : Finset M.Atom :=
  R.atomsThinIoi zetaU

/-- Option 2(i): the atoms of `M~_{<zetaD} u (M~_{zetaD}\V)`, cut into
elementary molecules using DOWN. -/
noncomputable def definition1214Option2CutBelow (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {data : LayerData M}
    (R : data.Refinement) (zetaD zetaU : ThinLayer data.bounds)
    (Y : Finset M.Atom) : Finset M.Atom :=
  R.atomsThinIio zetaD ∪
    (R.atomsAtThin zetaD \ M.definition1214LayerV hbond R zetaD zetaU Y)

/-- **Definition 12.14, Option 2(ii).**  "If a component of `V` has only one
bond connecting to `M~_{zetaU} u M~_{(zetaD:zetaU)}`, then cut it as fixed,
otherwise cut it as free."

This predicate selects the components cut as FIXED.  The bonds are those of
the uncut molecule, which is correct here: Option 2(i) first cuts the whole of
`M~_{zetaU} u M~_{(zetaD:zetaU)} u V` as free, so at the moment Option 2(ii)
applies, every bond between a component of `V` and
`M~_{zetaU} u M~_{(zetaD:zetaU)}` still lies inside one uncut piece. -/
noncomputable def definition1214Option2CutAsFixed (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {data : LayerData M}
    (R : data.Refinement) (zetaD zetaU : ThinLayer data.bounds)
    (Y : Finset M.Atom)
    (c : M.BondComponent (M.definition1214LayerV hbond R zetaD zetaU Y)) :
    Prop :=
  (M.udBondsBetween hbond
      (M.componentOfClass (M.definition1214LayerV hbond R zetaD zetaU Y) c)
      (R.atomsAtThin zetaU ∪ R.atomsThinIoo zetaD zetaU)).card = 1

/-! ## Proposition 12.15(3): the sets `M_U` and `M_D` -/

/-- The union of the components of `D` that are full in the state `state` and
have exactly one surviving bond connecting to `W`.

This is the second half of Proposition 12.15(3)'s definition of `M_U`: "all the
components in `M~_{zetaD}` that are full (after Option 1) and have exactly one
bond connecting to `M~_{zetaU} u Y`".  The parenthesis "(after Option 1)"
governs the whole clause, so both the degrees and the bond count are read in
the cut state `state`: the bonds counted are those of `state`, i.e. the ones
whose maximal ov-segment is still intact there. -/
noncomputable def udFullOneBondPart (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (D W state : Finset M.Atom) :
    Finset M.Atom := by
  classical
  exact D.filter fun a => ∃ ha : a ∈ D,
    (∀ b ∈ M.componentOfAtomIn D ⟨a, ha⟩, M.degreeIn state b = 4) ∧
      (M.udIntactBondsBetween hbond state
        (M.componentOfAtomIn D ⟨a, ha⟩) W).card = 1

/-- The full one-bond components are part of the set they are taken from. -/
theorem ud_udFullOneBondPart_subset (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (D W state : Finset M.Atom) :
    M.udFullOneBondPart hbond D W state ⊆ D := by
  classical
  exact Finset.filter_subset _ _

/-- **Proposition 12.15(3)**, printed page 147, verbatim:

> "Define `M_U` to be the union of `M~_{zetaU}` and `Y`, and all the components
> in `M~_{zetaD}` that are full (after Option 1) and have exactly one bond
> connecting to `M~_{zetaU} u Y`."

`remaining` is the molecule `M_UD` left by Option 1, so the first two summands
are read inside it, and the full components are components of the surviving
part of `M~_{zetaD}`.  Both halves of "(after Option 1)" are measured in the
state `M_UD`: fullness is degree 4 there, and the single bond connecting the
component to `M~_{zetaU} u Y` is counted among the bonds surviving there. -/
noncomputable def udUpSet (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {data : LayerData M}
    (R : data.Refinement) (zetaD zetaU : ThinLayer data.bounds)
    (Y remaining : Finset M.Atom) : Finset M.Atom :=
  (remaining ∩ (R.atomsAtThin zetaU ∪ Y)) ∪
    M.udFullOneBondPart hbond (remaining ∩ R.atomsAtThin zetaD)
      (R.atomsAtThin zetaU ∪ Y) remaining

/-- **Proposition 12.15(3).**  "Let also `M_D := M_UD\M_U`". -/
noncomputable def udDownSet (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {data : LayerData M}
    (R : data.Refinement) (zetaD zetaU : ThinLayer data.bounds)
    (Y remaining : Finset M.Atom) : Finset M.Atom :=
  remaining \ M.udUpSet hbond R zetaD zetaU Y remaining

/-- `M_U` is part of `M_UD`. -/
theorem ud_udUpSet_subset (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {data : LayerData M}
    (R : data.Refinement) (zetaD zetaU : ThinLayer data.bounds)
    (Y remaining : Finset M.Atom) :
    M.udUpSet hbond R zetaD zetaU Y remaining ⊆ remaining := by
  intro a ha
  rw [udUpSet, Finset.mem_union] at ha
  rcases ha with h | h
  · exact (Finset.mem_inter.mp h).1
  · exact (Finset.mem_inter.mp
      (M.ud_udFullOneBondPart_subset hbond _ _ _ h)).1

/-- `M_U` and `M_D` are disjoint, since `M_D` is defined as a difference. -/
theorem ud_disjoint_udUpSet_udDownSet (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {data : LayerData M}
    (R : data.Refinement) (zetaD zetaU : ThinLayer data.bounds)
    (Y remaining : Finset M.Atom) :
    Disjoint (M.udUpSet hbond R zetaD zetaU Y remaining)
      (M.udDownSet hbond R zetaD zetaU Y remaining) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  rw [udDownSet, Finset.mem_sdiff] at hb
  exact hb.2 ha

/-- `M_U` and `M_D` together are exactly `M_UD`. -/
theorem ud_udUpSet_union_udDownSet (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {data : LayerData M}
    (R : data.Refinement) (zetaD zetaU : ThinLayer data.bounds)
    (Y remaining : Finset M.Atom) :
    M.udUpSet hbond R zetaD zetaU Y remaining ∪
      M.udDownSet hbond R zetaD zetaU Y remaining = remaining := by
  classical
  ext a
  rw [Finset.mem_union, udDownSet, Finset.mem_sdiff]
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact M.ud_udUpSet_subset hbond R zetaD zetaU Y remaining h
    · exact h
  · intro h
    by_cases hup : a ∈ M.udUpSet hbond R zetaD zetaU Y remaining
    · exact Or.inl hup
    · exact Or.inr ⟨h, hup⟩

/-- **Proposition 12.15(3).**  "`M_D := M_UD\M_U` (which is a subset of
`M~_{zetaD}`)."

The parenthesis is proved here from the definitions of `M_U` and `M_D`
together with the shape of `M_UD` established by
`ud_definition1214Option1Remaining_subset`. -/
theorem ud_udDownSet_subset_atomsAtThin (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {data : LayerData M}
    (R : data.Refinement) (zetaD zetaU : ThinLayer data.bounds)
    (Y remaining : Finset M.Atom)
    (hsub : remaining ⊆ R.atomsAtThin zetaU ∪ R.atomsAtThin zetaD ∪ Y) :
    M.udDownSet hbond R zetaD zetaU Y remaining ⊆ R.atomsAtThin zetaD := by
  classical
  intro a ha
  rw [udDownSet, Finset.mem_sdiff] at ha
  obtain ⟨hrem, hnot⟩ := ha
  have hnotFirst : a ∉ remaining ∩ (R.atomsAtThin zetaU ∪ Y) := fun h =>
    hnot (by rw [udUpSet]; exact Finset.mem_union_left _ h)
  have hnotUY : a ∉ R.atomsAtThin zetaU ∪ Y := fun h =>
    hnotFirst (Finset.mem_inter.mpr ⟨hrem, h⟩)
  rcases Finset.mem_union.mp (hsub hrem) with h | h
  · rcases Finset.mem_union.mp h with h' | h'
    · exact absurd (Finset.mem_union_left _ h') hnotUY
    · exact h'
  · exact absurd (Finset.mem_union_right _ h) hnotUY

/-- `M_D` is a subset of `M~_{zetaD}` for the molecule `M_UD` that Option 1 of
Definition 12.14 actually leaves behind. -/
theorem ud_udDownSet_option1_subset_atomsAtThin (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {data : LayerData M}
    (R : data.Refinement) (zetaD zetaU : ThinLayer data.bounds)
    (Y degTwoCut : Finset M.Atom) :
    M.udDownSet hbond R zetaD zetaU Y
        (M.definition1214Option1Remaining hbond R zetaD zetaU Y degTwoCut) ⊆
      R.atomsAtThin zetaD :=
  M.ud_udDownSet_subset_atomsAtThin hbond R zetaD zetaU Y _
    (M.ud_definition1214Option1Remaining_subset hbond R zetaD zetaU Y
      degTwoCut)

/-! ## Proposition 12.15(3a): the UD molecule -/

/-- **Proposition 12.15(3a)**, printed page 147, verbatim:

> "(a) Each of `M_U` and `M_D` is a forest and has no deg 2 atoms.  No atom in
> `M_D` is a parent of any atom in `M_U`, and `M_U` (resp. `M_D`) has no C-top
> (resp. C-bottom) fixed end."

This is the structure of a UD molecule.  The cut state in which degrees and
edge forms are read is the surviving atom set `M_UD = M_U u M_D`, the state
Option 1 of Definition 12.14 is meant to leave; nothing in the structure ties
`up`, `down` or `M_U u M_D` to `udUpSet`, `udDownSet` or
`definition1214Option1Remaining`, and that identification is made downstream,
by `opt1UDMolecule` in `Option1Run` (gap 10).  The ten fields are the two atom
sets, their disjointness — which comes from Proposition 12.15(3)'s
"`M_D := M_UD\M_U`" and not from (3a) — and the seven clauses of the printed
sentence (3a).  Nothing here records any conclusion of Proposition 12.15(3b)
or (3c), which are separate predicates below.  `udExampleUD` constructs an
inhabitant, so the fields are proved consistent. -/
structure UDMolecule (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) where
  /-- The atom set `M_U`. -/
  up : Finset M.Atom
  /-- The atom set `M_D := M_UD \ M_U`. -/
  down : Finset M.Atom
  /-- `M_D` is the complement of `M_U` inside `M_UD`, so the two are
  disjoint. -/
  disjoint : Disjoint up down
  /-- "Each of `M_U` and `M_D` is a forest": `M_U` has circuit rank zero. -/
  upForest : M.IsForestIn hbond up
  /-- "Each of `M_U` and `M_D` is a forest": `M_D` has circuit rank zero. -/
  downForest : M.IsForestIn hbond down
  /-- "and has no deg 2 atoms", for `M_U`, in the state `M_UD`. -/
  upNoDegreeTwo : ∀ a ∈ up, M.degreeIn (up ∪ down) a ≠ 2
  /-- "and has no deg 2 atoms", for `M_D`, in the state `M_UD`. -/
  downNoDegreeTwo : ∀ a ∈ down, M.degreeIn (up ∪ down) a ≠ 2
  /-- "No atom in `M_D` is a parent of any atom in `M_U`."  Unlike every other
  field this one is read in the UNCUT molecule: `M.Parent` quantifies over all
  bond edges of `M`, not only over those intact in `M_U u M_D`.  That makes
  the field stronger than the printed "after Option 1" reading, which is the
  safe direction for a hypothesis; page 148 argues the clause in `M` itself
  ("clear from properties of the thin layers"). -/
  downNotParentOfUp : ∀ d ∈ down, ∀ u ∈ up, ¬ M.Parent d u
  /-- "`M_U` ... has no C-top ... fixed end", in the state `M_UD`. -/
  upNoCTopFixedEnd : M.NoCTopFixedEndIn (up ∪ down) up
  /-- "`M_D` ... has no ... C-bottom fixed end", in the state `M_UD`. -/
  downNoCBottomFixedEnd : M.NoCBottomFixedEndIn (up ∪ down) down

namespace UDMolecule

variable {hbond : M.BondOrientationWellFormed}

/-- The atom set `M_UD = M_U u M_D` surviving Option 1 of Definition 12.14.
It is the cut state in which all degrees and edge forms are read. -/
def carrier (U : M.UDMolecule hbond) : Finset M.Atom :=
  U.up ∪ U.down

/-- `M_U` is part of `M_UD`. -/
theorem up_subset_carrier (U : M.UDMolecule hbond) : U.up ⊆ U.carrier :=
  Finset.subset_union_left

/-- `M_D` is part of `M_UD`. -/
theorem down_subset_carrier (U : M.UDMolecule hbond) : U.down ⊆ U.carrier :=
  Finset.subset_union_right

/-- An atom of `M_U` is not an atom of `M_D`. -/
theorem not_mem_down_of_mem_up (U : M.UDMolecule hbond) {a : M.Atom}
    (ha : a ∈ U.up) : a ∉ U.down :=
  Finset.disjoint_left.mp U.disjoint ha

/-- An atom of `M_D` is not an atom of `M_U`. -/
theorem not_mem_up_of_mem_down (U : M.UDMolecule hbond) {a : M.Atom}
    (ha : a ∈ U.down) : a ∉ U.up :=
  Finset.disjoint_right.mp U.disjoint ha

/-! ### Proposition 12.15(3c): UD connections -/

/-- **Proposition 12.15(3c).**  "the set of UD connections ... the set of bonds
connecting an atom in `M_U` and an atom in `M_D`."

The bonds meant are the bonds of `M_UD`, not of the uncut `M`: a bond of `M`
survives the cutting sequence of Definition 12.14, Option 1 exactly when its
maximal ov-segment is intact in the surviving atom set `M_UD = M_U u M_D`
(Definition 8.3(2)), so `M.SegmentIntact U.carrier` is part of the
definition. -/
def IsConnection (U : M.UDMolecule hbond) (e : M.BondEdge) : Prop :=
  M.SegmentIntact U.carrier e.1 ∧
    ((hbond.parentAtom e ∈ U.up ∧ hbond.childAtom e ∈ U.down) ∨
      (hbond.parentAtom e ∈ U.down ∧ hbond.childAtom e ∈ U.up))

/-- A UD connection is a bond of the cut state `M_UD`. -/
theorem ud_isConnection_segmentIntact {U : M.UDMolecule hbond}
    {e : M.BondEdge} (he : U.IsConnection e) :
    M.SegmentIntact U.carrier e.1 :=
  he.1

/-- A UD connection is oriented downwards: its parent endpoint lies in `M_U`
and its child endpoint lies in `M_D`.  This is the clause "No atom in `M_D` is
a parent of any atom in `M_U`" of Proposition 12.15(3a) in force. -/
theorem ud_isConnection_orientation {U : M.UDMolecule hbond} {e : M.BondEdge}
    (he : U.IsConnection e) :
    hbond.parentAtom e ∈ U.up ∧ hbond.childAtom e ∈ U.down := by
  rcases he.2 with h | h
  · exact h
  · exact absurd ⟨e.1, hbond.parentVia_endpoints e⟩
      (U.downNotParentOfUp _ h.1 _ h.2)

/-- The `M_D` endpoint of a UD connection. -/
theorem ud_downEnd_mem {U : M.UDMolecule hbond} {e : M.BondEdge}
    (he : U.IsConnection e) : hbond.childAtom e ∈ U.down :=
  (ud_isConnection_orientation he).2

/-- The `M_U` endpoint of a UD connection. -/
theorem ud_upEnd_mem {U : M.UDMolecule hbond} {e : M.BondEdge}
    (he : U.IsConnection e) : hbond.parentAtom e ∈ U.up :=
  (ud_isConnection_orientation he).1

/-- The set of UD connections of Proposition 12.15(3c). -/
noncomputable def udConnections (U : M.UDMolecule hbond) :
    Finset M.BondEdge := by
  classical
  exact Finset.univ.filter U.IsConnection

/-- Membership in the set of UD connections. -/
theorem ud_mem_udConnections (U : M.UDMolecule hbond) (e : M.BondEdge) :
    e ∈ U.udConnections ↔ U.IsConnection e := by
  classical
  simp [udConnections]

/-- The surviving bonds joining `M_U` to `M_D` are exactly the UD
connections. -/
theorem ud_udConnections_eq_udIntactBondsBetween (U : M.UDMolecule hbond) :
    U.udConnections = M.udIntactBondsBetween hbond U.carrier U.up U.down := by
  classical
  ext e
  rw [U.ud_mem_udConnections, M.ud_mem_udIntactBondsBetween]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- Every UD connection is a bond of the uncut molecule joining `M_U` to
`M_D`; the converse fails, because a bond of `M` between the two sets may have
been broken by the cutting. -/
theorem ud_udConnections_subset_udBondsBetween (U : M.UDMolecule hbond) :
    U.udConnections ⊆ M.udBondsBetween hbond U.up U.down := by
  classical
  rw [U.ud_udConnections_eq_udIntactBondsBetween]
  exact M.ud_udIntactBondsBetween_subset hbond U.carrier U.up U.down

/-- If the cutting of Definition 12.14, Option 1 broke no bond of `M` joining
`M_U` to `M_D`, then the UD connections are exactly those bonds.

SHORTFALL.  This is a RESTATEMENT and not a strengthening: `IsConnection`
carries `M.SegmentIntact U.carrier` as its first conjunct, so the hypothesis is
equivalent to the conclusion, the converse being
`ud_segmentIntact_of_udConnections_eq_udBondsBetween`.  What is substantive is
the one-sided `ud_udConnections_subset_udBondsBetween`: a bond between two
surviving atoms is lost when some other atom of its maximal ov-segment is cut
away. -/
theorem ud_udConnections_eq_udBondsBetween (U : M.UDMolecule hbond)
    (hint : ∀ e ∈ M.udBondsBetween hbond U.up U.down,
      M.SegmentIntact U.carrier e.1) :
    U.udConnections = M.udBondsBetween hbond U.up U.down := by
  classical
  ext e
  rw [U.ud_mem_udConnections, M.ud_mem_udBondsBetween]
  constructor
  · intro h
    exact h.2
  · intro h
    exact ⟨hint e ((M.ud_mem_udBondsBetween hbond U.up U.down e).mpr h), h⟩

/-- The converse of `ud_udConnections_eq_udBondsBetween`, which is what makes
that theorem a restatement: if the UD connections are all of the bonds of `M`
joining `M_U` to `M_D`, then every such bond is intact in `M_UD`. -/
theorem ud_segmentIntact_of_udConnections_eq_udBondsBetween
    (U : M.UDMolecule hbond)
    (h : U.udConnections = M.udBondsBetween hbond U.up U.down)
    (e : M.BondEdge) (he : e ∈ M.udBondsBetween hbond U.up U.down) :
    M.SegmentIntact U.carrier e.1 := by
  rw [← h] at he
  exact ((U.ud_mem_udConnections e).mp he).1

/-- **Proposition 12.15(3c).**  "the `M_D` endpoints of them belong to the same
connected component of `M_D`", stated for two atoms of `M_D`. -/
def SameDownComponent (U : M.UDMolecule hbond) (a b : M.Atom) : Prop :=
  ∃ ha : a ∈ U.down, ∃ hb : b ∈ U.down,
    M.SameBondComponentWithin U.down ⟨a, ha⟩ ⟨b, hb⟩

/-- Every atom of `M_D` is in its own component of `M_D`. -/
theorem ud_sameDownComponent_refl (U : M.UDMolecule hbond) {a : M.Atom}
    (ha : a ∈ U.down) : U.SameDownComponent a a :=
  ⟨ha, ha, Relation.EqvGen.refl _⟩

/-- Being in the same component of `M_D` is symmetric. -/
theorem ud_sameDownComponent_symm {U : M.UDMolecule hbond} {a b : M.Atom}
    (h : U.SameDownComponent a b) : U.SameDownComponent b a := by
  obtain ⟨ha, hb, hrel⟩ := h
  exact ⟨hb, ha, Relation.EqvGen.symm _ _ hrel⟩

/-- Being in the same component of `M_D` is transitive. -/
theorem ud_sameDownComponent_trans {U : M.UDMolecule hbond} {a b c : M.Atom}
    (hab : U.SameDownComponent a b) (hbc : U.SameDownComponent b c) :
    U.SameDownComponent a c := by
  obtain ⟨ha, _, hrel⟩ := hab
  obtain ⟨_, hc, hrel'⟩ := hbc
  exact ⟨ha, hc, Relation.EqvGen.trans _ _ _ hrel hrel'⟩

/-- Two atoms in one and the same component class of `M_D` are in the same
component of `M_D`. -/
theorem ud_sameDownComponent_of_mem_componentOfClass (U : M.UDMolecule hbond)
    {c : M.BondComponent U.down} {a b : M.Atom}
    (ha : a ∈ M.componentOfClass U.down c)
    (hb : b ∈ M.componentOfClass U.down c) : U.SameDownComponent a b := by
  rw [M.mem_componentOfClass] at ha hb
  obtain ⟨ha', hac⟩ := ha
  obtain ⟨hb', hbc⟩ := hb
  refine ⟨ha', hb', ?_⟩
  exact (M.bondComponentMk_eq_iff U.down ⟨a, ha'⟩ ⟨b, hb'⟩).mp
    (hac.trans hbc.symm)

/-- **Proposition 12.15(3c).**  "two UD connections are connected via `M_D`". -/
def ConnectedViaDown (U : M.UDMolecule hbond) (e e' : M.BondEdge) : Prop :=
  U.SameDownComponent (hbond.childAtom e) (hbond.childAtom e')

/-- **Proposition 12.15(3c).**  A UD connection is good when it "is either
connected to another UD connection via `M_D`, or has its `M_D` endpoint
belonging to component of `M_D` that contains a deg 3 atom". -/
def IsGoodConnection (U : M.UDMolecule hbond) (e : M.BondEdge) : Prop :=
  (∃ e' : M.BondEdge, e' ≠ e ∧ U.IsConnection e' ∧ U.ConnectedViaDown e e') ∨
    (∃ n : M.Atom, M.degreeIn U.carrier n = 3 ∧
      U.SameDownComponent (hbond.childAtom e) n)

/-! ### Proposition 12.15(3b): the quantitative clauses -/

/-- A component of `M_U` is full when all of its atoms have degree 4 in the
state `M_UD`; this is Proposition 12.15(3b)'s "full (i.e. all deg 4)". -/
def IsFullUpComponent (U : M.UDMolecule hbond) (c : M.BondComponent U.up) :
    Prop :=
  ∀ a ∈ M.componentOfClass U.up c, M.degreeIn U.carrier a = 4

/-- The number of full components of `M_U`. -/
noncomputable def fullUpComponentNumber (U : M.UDMolecule hbond) : ℕ := by
  classical
  exact (Finset.univ.filter U.IsFullUpComponent).card

/-- The number of components of `M_D`. -/
noncomputable def downComponentNumber (U : M.UDMolecule hbond) : ℕ :=
  M.bondComponentNumber U.down

/-- There are no more full components of `M_U` than components of `M_U`. -/
theorem ud_fullUpComponentNumber_le (U : M.UDMolecule hbond) :
    U.fullUpComponentNumber ≤ M.bondComponentNumber U.up := by
  classical
  unfold fullUpComponentNumber bondComponentNumber
  refine le_trans (Finset.card_filter_le _ _) ?_
  rw [Finset.card_univ]

/-- **Proposition 12.15(3b), first sentence.**  "The number of full (i.e. all
deg 4) components of `M_U` is at most `10(C5*)^{-1} . rho'''`." -/
def FullUpComponentBound (U : M.UDMolecule hbond) (c5 rhoThird : ℝ) : Prop :=
  (U.fullUpComponentNumber : ℝ) ≤ 10 * c5⁻¹ * rhoThird

/-- **Proposition 12.15(3b), second sentence.**  "The number of components of
`M_D` is `>= G`."

SHORTFALL.  The printed `G` is "the number of those components of `V` that are
connected to `M~_{zetaU} u M~_{(zetaD:zetaU)}` by at least two bonds", which
this file renders as `definition1214G` and `definition1214LayerG`.  Here it
enters as a bare natural number tied to neither, so on its own the clause holds
of every UD molecule at `G = 0` (gap 4); it is `Prop1215ThreeB`, downstream,
that instantiates the parameter with `definition1214LayerG`. -/
def DownComponentCountBound (U : M.UDMolecule hbond) (G : ℕ) : Prop :=
  G ≤ U.downComponentNumber

/-- **Proposition 12.15(3b), third sentence.**  "Each component in `M_D` either
has at `>= 2` bonds connecting to `M_U`, or has one bond connecting to `M_U`
and one deg 3 atom." -/
def DownComponentAlternative (U : M.UDMolecule hbond) : Prop :=
  ∀ c : M.BondComponent U.down,
    2 ≤ (M.udIntactBondsBetween hbond U.carrier
        (M.componentOfClass U.down c) U.up).card ∨
      ((M.udIntactBondsBetween hbond U.carrier
          (M.componentOfClass U.down c) U.up).card = 1 ∧
        ∃ n ∈ M.componentOfClass U.down c, M.degreeIn U.carrier n = 3)

/-- **Proposition 12.15(3c).**  "there exist at least `(rho'''/4)` many UD
connections, such that each UD connection is either connected to another UD
connection via `M_D`, or has its `M_D` endpoint belonging to component of `M_D`
that contains a deg 3 atom." -/
def UDConnectionBound (U : M.UDMolecule hbond) (rhoThird : ℝ) : Prop :=
  ∃ T : Finset M.BondEdge, T ⊆ U.udConnections ∧
    rhoThird / 4 ≤ (T.card : ℝ) ∧ ∀ e ∈ T, U.IsGoodConnection e

/-- **Proposition 12.15(3b) and (3c)** together, for a UD molecule: clause (3a)
is the `UDMolecule` structure itself. -/
def Proposition1215Three (U : M.UDMolecule hbond) (G : ℕ) (c5 rhoThird : ℝ) :
    Prop :=
  U.FullUpComponentBound c5 rhoThird ∧ U.DownComponentCountBound G ∧
    U.DownComponentAlternative ∧ U.UDConnectionBound rhoThird

/-! ### What the definitions alone prove -/

/-- A bond joining a component of `M_D` to `M_U` that survives the cutting is a
UD connection whose `M_D` endpoint lies in that component. -/
theorem ud_connection_of_mem_udBondsBetween {U : M.UDMolecule hbond}
    {c : M.BondComponent U.down} {e : M.BondEdge}
    (he : e ∈ M.udBondsBetween hbond (M.componentOfClass U.down c) U.up)
    (hintact : M.SegmentIntact U.carrier e.1) :
    U.IsConnection e ∧
      hbond.childAtom e ∈ M.componentOfClass U.down c := by
  rw [M.ud_mem_udBondsBetween] at he
  have hsub := M.componentOfClass_subset U.down c
  rcases he with ⟨hp, hc⟩ | ⟨hp, hc⟩
  · have hconn : U.IsConnection e := ⟨hintact, Or.inr ⟨hsub hp, hc⟩⟩
    exact absurd (hsub hp) (U.not_mem_down_of_mem_up (ud_upEnd_mem hconn))
  · exact ⟨⟨hintact, Or.inl ⟨hp, hsub hc⟩⟩, hc⟩

/-- The same, read off membership in the set of surviving joining bonds. -/
theorem ud_connection_of_mem_udIntactBondsBetween {U : M.UDMolecule hbond}
    {c : M.BondComponent U.down} {e : M.BondEdge}
    (he : e ∈ M.udIntactBondsBetween hbond U.carrier
      (M.componentOfClass U.down c) U.up) :
    U.IsConnection e ∧
      hbond.childAtom e ∈ M.componentOfClass U.down c := by
  rw [M.ud_mem_udIntactBondsBetween] at he
  exact ud_connection_of_mem_udBondsBetween
    ((M.ud_mem_udBondsBetween hbond _ _ e).mpr he.1) he.2

/-- Under the alternative of Proposition 12.15(3b), every component of `M_D`
carries at least one UD connection. -/
theorem ud_exists_connection_of_downComponentAlternative
    {U : M.UDMolecule hbond} (halt : U.DownComponentAlternative)
    (c : M.BondComponent U.down) :
    ∃ e : M.BondEdge, U.IsConnection e ∧
      hbond.childAtom e ∈ M.componentOfClass U.down c := by
  classical
  have hpos : 0 < (M.udIntactBondsBetween hbond U.carrier
      (M.componentOfClass U.down c) U.up).card := by
    rcases halt c with h | h
    · omega
    · omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  exact ⟨e, ud_connection_of_mem_udIntactBondsBetween he⟩

/-- **The alternative of Proposition 12.15(3b) implies the goodness property of
Proposition 12.15(3c).**

If each component of `M_D` either has at least two bonds connecting to `M_U`,
or has one such bond and a deg 3 atom, then EVERY UD connection is either
connected to another UD connection via `M_D` or has its `M_D` endpoint in a
component of `M_D` containing a deg 3 atom.  The printed proof of (3b) takes
this step on page 148 for one component `W ⊆ V` ("we conclude that the new
component of `W` containing the `M_D` atom of `e` must either contain another
UD connection or a deg 3 atom"), inside the argument that the number of
components of `M_D` is at least `G`; the statement here is the general form,
which the definitions alone give. -/
theorem ud_isGoodConnection_of_downComponentAlternative
    {U : M.UDMolecule hbond} (halt : U.DownComponentAlternative)
    {e : M.BondEdge} (he : U.IsConnection e) : U.IsGoodConnection e := by
  classical
  have hd : hbond.childAtom e ∈ U.down := ud_downEnd_mem he
  set c : M.BondComponent U.down :=
    M.atomBondComponent U.down ⟨hbond.childAtom e, hd⟩
  have hmem : hbond.childAtom e ∈ M.componentOfClass U.down c := by
    rw [M.mem_componentOfClass]
    exact ⟨hd, rfl⟩
  rcases halt c with hcard | ⟨_, n, hn, hdeg⟩
  · have hone : 1 < (M.udIntactBondsBetween hbond U.carrier
        (M.componentOfClass U.down c) U.up).card := by omega
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp hone
    obtain ⟨hconn₁, hin₁⟩ := ud_connection_of_mem_udIntactBondsBetween he₁
    obtain ⟨hconn₂, hin₂⟩ := ud_connection_of_mem_udIntactBondsBetween he₂
    by_cases hEq : e₁ = e
    · exact Or.inl ⟨e₂, fun h => hne (hEq.trans h.symm), hconn₂,
        U.ud_sameDownComponent_of_mem_componentOfClass hmem hin₂⟩
    · exact Or.inl ⟨e₁, hEq, hconn₁,
        U.ud_sameDownComponent_of_mem_componentOfClass hmem hin₁⟩
  · exact Or.inr ⟨n, hdeg,
      U.ud_sameDownComponent_of_mem_componentOfClass hmem hn⟩

/-- Under the alternative of Proposition 12.15(3b), there are at least as many
UD connections as there are components of `M_D`: distinct components have
distinct `M_D` endpoints, so the connections they carry are distinct. -/
theorem ud_downComponentNumber_le_card_udConnections
    {U : M.UDMolecule hbond} (halt : U.DownComponentAlternative) :
    U.downComponentNumber ≤ U.udConnections.card := by
  classical
  choose f hf hf' using
    fun c => ud_exists_connection_of_downComponentAlternative halt c
  unfold downComponentNumber bondComponentNumber
  rw [← Finset.card_univ]
  refine Finset.card_le_card_of_injOn f (fun c _ => ?_) ?_
  · exact (U.ud_mem_udConnections (f c)).mpr (hf c)
  · intro c _ c' _ hEq
    have h₁ := hf' c
    have h₂ := hf' c'
    rw [hEq] at h₁
    rw [M.mem_componentOfClass] at h₁ h₂
    obtain ⟨_, h₁'⟩ := h₁
    obtain ⟨_, h₂'⟩ := h₂
    exact h₁'.symm.trans h₂'

/-- The counting hypothesis of
`ud_udConnectionBound_of_downComponentAlternative` is equivalent to its
conclusion: a witness for Proposition 12.15(3c) is a subset of the UD
connections, so it never has more elements than they do. -/
theorem ud_card_udConnections_of_udConnectionBound {U : M.UDMolecule hbond}
    {rhoThird : ℝ} (h : U.UDConnectionBound rhoThird) :
    rhoThird / 4 ≤ (U.udConnections.card : ℝ) := by
  obtain ⟨T, hsub, hcard, -⟩ := h
  exact hcard.trans (by exact_mod_cast Finset.card_le_card hsub)

/-- **Every UD connection is good once the alternative of (3b) holds**, so the
set of ALL UD connections witnesses Proposition 12.15(3c) and what remains of
(3c) is the counting `rho'''/4 <= #{UD connections}` alone.

SHORTFALL.  That counting is the hypothesis `hcard`, and by
`ud_card_udConnections_of_udConnectionBound` it is equivalent to the
conclusion, so this theorem proves no part of the printed count; beyond
`ud_isGoodConnection_of_downComponentAlternative` it adds only
`Finset.Subset.refl`.  The printed count is the work of (3c), and it is done
downstream in `Prop1215ThreeC`. -/
theorem ud_udConnectionBound_of_downComponentAlternative
    {U : M.UDMolecule hbond} (halt : U.DownComponentAlternative)
    {rhoThird : ℝ} (hcard : rhoThird / 4 ≤ (U.udConnections.card : ℝ)) :
    U.UDConnectionBound rhoThird :=
  ⟨U.udConnections, Finset.Subset.refl _, hcard, fun e he =>
    ud_isGoodConnection_of_downComponentAlternative halt
      ((U.ud_mem_udConnections e).mp he)⟩

end UDMolecule

/-! ## Definition 12.12: the inequalities (12.23), (12.24) and (12.25) -/

/-- **Inequality (12.23)**, printed page 142, verbatim:

> `s_{l1-1} >= (C7*)^{-(l1-1)} rho;   s_{l'} < (C7*)^{-l'} rho <= (C7*)^{-1}
> s_{l1-1},  for all l1 <= l' <= l.`

Here `s` is the printed `s_{l'} = |r(M_{l'})|`, `c7` is `C7*`, `rho` is `rho`,
`l` is the top layer index and `l1` the chosen index of Definition 12.12(1).
Negative exponents are written as inverses of positive powers. -/
def udInequality1223 (s : ℕ → ℝ) (c7 rho : ℝ) (l l1 : ℕ) : Prop :=
  (c7 ^ (l1 - 1))⁻¹ * rho ≤ s (l1 - 1) ∧
    ∀ l' : ℕ, l1 ≤ l' → l' ≤ l →
      s l' < (c7 ^ l')⁻¹ * rho ∧ (c7 ^ l')⁻¹ * rho ≤ c7⁻¹ * s (l1 - 1)

/-- **Inequality (12.24)**, printed page 143, verbatim:

> `u*_{gamma-1} >= (C6*)^{-gamma} rho',   u*_gamma < (C6*)^{-gamma-1} rho'
> <= (C6*)^{-1} u*_{gamma-1}.`

The printed index runs from `-1`, so `uPrev` is `u*_{gamma-1}` and `uAt` is
`u*_gamma`; `c6` is `C6*` and `rhoPrime` is `rho'`. -/
def udInequality1224 (uPrev uAt rhoPrime c6 : ℝ) (gamma : ℕ) : Prop :=
  (c6 ^ gamma)⁻¹ * rhoPrime ≤ uPrev ∧
    uAt < (c6 ^ (gamma + 1))⁻¹ * rhoPrime ∧
      (c6 ^ (gamma + 1))⁻¹ * rhoPrime ≤ c6⁻¹ * uPrev

/-- **Inequality (12.25)**, printed page 143, verbatim:

> `v*_{zetaD} >= (C5*)^{-n(zetaD)} rho'',   v*_zeta < (C5*)^{-n(zeta)} rho''
> <= (C5*)^{-1} v*_{zetaD},   for all zetaD < zeta <= zeta0,`

> "where `n(zeta)` is the number of thin layers below or equal to `zeta`."

Here `v` is the printed `v*`, `n` the counting function `n(.)`, `c5` is `C5*`,
`rhoSecond` is `rho''`, and `zetaZero` is the highest thin layer `zeta0` below
`zetaU`. -/
def udInequality1225 {bounds : LayerBounds} (v : ThinLayer bounds → ℝ)
    (n : ThinLayer bounds → ℕ) (c5 rhoSecond : ℝ)
    (zetaD zetaZero : ThinLayer bounds) : Prop :=
  (c5 ^ n zetaD)⁻¹ * rhoSecond ≤ v zetaD ∧
    ∀ zeta : ThinLayer bounds, zetaD.Lt zeta → zeta.Le zetaZero →
      v zeta < (c5 ^ n zeta)⁻¹ * rhoSecond ∧
        (c5 ^ n zeta)⁻¹ * rhoSecond ≤ c5⁻¹ * v zetaD

/-! ## Proposition 12.15(1) and (2) -/

/-- **Proposition 12.15(1), first sentence.**  "The contribution of cuttings in
Option 1 to `#{4}` is at most `100(C5*)^{-1} . rho'''`."

`UpTrace` counts the `{4}` molecules of ONE execution of UP, but Option 1 is a
sequence of several executions of UP and DOWN on different parts of `M`, and no
count of `{4}` molecules over such a sequence exists in this development, so
the total enters as the parameter `fourCount` and is tied to nothing. -/
def udOption1FourBound (fourCount c5 rhoThird : ℝ) : Prop :=
  fourCount ≤ 100 * c5⁻¹ * rhoThird

/-- **Proposition 12.15(2), second sentence.**
"`#{4} <= 100(C5*)^{-1} . rho''' + G`".

As in `udOption1FourBound` the total `#{4}` enters as the parameter
`fourCount`; the printed `G`, "the number of components of `V` that are cut as
free in Option 2 (ii)", enters as the bare natural number `G` and is tied to
neither `definition1214LayerG` nor `definition1214Option2CutAsFixed`. -/
def udOption2FourBound (fourCount c5 rhoThird : ℝ) (G : ℕ) : Prop :=
  fourCount ≤ 100 * c5⁻¹ * rhoThird + (G : ℝ)

/-- **Proposition 12.15(1)(a)-(b)**, printed page 146, verbatim:

> "(a) there exists a subset `T(p)` of `M_U\M~_{zetaU} = Y` which is either
> empty or a component of `Y`;
> (b) if `T(p) != empty` then it is a tree and has only one bond connecting to
> `M~_{zetaU}`, which is along `p`."

`Y` is the set of Proposition 12.13, `upperLayer` is `M~_{zetaU}`, `T` is
`T(p)` and `p` is the chosen particle line.  "is a tree" is the forest property
of the connected set `T`.  The clause holds "after Option 1", so the one bond
connecting `T(p)` to `M~_{zetaU}` is counted among the bonds that survive in
the cut state `state`. -/
def udProposition1215OneTree (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed)
    (state Y upperLayer T : Finset M.Atom) (p : M.Line) : Prop :=
  T = ∅ ∨
    ((∃ c : M.BondComponent Y, T = M.componentOfClass Y c) ∧
      M.IsForestIn hbond T ∧
      (M.udIntactBondsBetween hbond state T upperLayer).card = 1 ∧
      ∀ e ∈ M.udIntactBondsBetween hbond state T upperLayer,
        M.lineOfEdge e.1 = p)

/-- **Proposition 12.15(1)(c)**, printed page 146, verbatim:

> "(c) consider the set `E0` of all bottom free ends `e` at atoms in `T(p)` (or
> along `p` if `T(p) = empty`) for all the chosen `p`, then for at least
> `rho'''/4` chosen particle lines `p`, there exist `e in E0` at an atom in
> `T(p)` or along `p`, such that an initial link exists between `e` and `e'`,
> where `e' != e` either belongs to `E0` or has an atom in some component
> already cut in Option 1."

The initial-link matching of Definition 3.1 is not available in this import
closure, so the relation between two ends enters as the parameter
`initialLink`; `alreadyCut` is the set of atoms of components cut in Option 1.
This predicate is the inner clause "there exist `e in E0` ... such that an
initial link exists between `e` and `e'`", for one already chosen end `e`. -/
def udProposition1215OneLink (M : RawIncidence)
    (initialLink : M.Edge → M.Edge → Prop) (endSet : Finset M.Edge)
    (alreadyCut : Finset M.Atom) (e : M.Edge) : Prop :=
  e ∈ endSet ∧ ∃ e' : M.Edge, e' ≠ e ∧ initialLink e e' ∧
    (e' ∈ endSet ∨
      ∃ q : M.Port, M.portEdge q = e' ∧ M.portAtom q ∈ alreadyCut)

/-- **Proposition 12.15(1)(c)**, the location of an end, printed page 146:

> "there exist `e in E0` at an atom in `T(p)` or along `p`".

`Tp` is `T(p)` and `p` the chosen particle line; "at an atom in `T(p)`" means
that `e` has a port whose atom lies in `T(p)`, and "along `p`" means that `e`
is an edge of the particle line `p`. -/
def udProposition1215EndAt (M : RawIncidence) (Tp : Finset M.Atom)
    (p : M.Line) (e : M.Edge) : Prop :=
  (∃ q : M.Port, M.portEdge q = e ∧ M.portAtom q ∈ Tp) ∨ M.lineOfEdge e = p

/-- **Proposition 12.15(1)(c)**, the set `E0`, printed page 146, verbatim:

> "consider the set `E0` of all bottom free ends `e` at atoms in `T(p)` (or
> along `p` if `T(p) = empty`) for all the chosen `p`".

`state` is the cut state in which the form carried by a port is read
(Definition 8.3(2b)) — in the intended reading the molecule left by Option 1,
though nothing here forces that; `chosen` is the set of chosen particle lines
and `T` the assignment `p |-> T(p)`.  A bottom free end is an edge carrying a
free nonempty end on a bottom port in the state `state`. -/
noncomputable def udProposition1215ZeroEnds (M : RawIncidence)
    (state : Finset M.Atom) (chosen : Finset M.Line)
    (T : M.Line → Finset M.Atom) : Finset M.Edge := by
  classical
  exact Finset.univ.filter fun e => ∃ p ∈ chosen, ∃ q : M.Port,
    M.portEdge q = e ∧ M.portSide q = .bottom ∧
      M.portForm state q = .nonemptyEnd .free ∧
      (M.portAtom q ∈ T p ∨ (T p = ∅ ∧ M.lineOfEdge e = p))

/-- Membership in the set `E0` of Proposition 12.15(1)(c). -/
theorem ud_mem_udProposition1215ZeroEnds (M : RawIncidence)
    (state : Finset M.Atom) (chosen : Finset M.Line)
    (T : M.Line → Finset M.Atom) (e : M.Edge) :
    e ∈ M.udProposition1215ZeroEnds state chosen T ↔
      ∃ p ∈ chosen, ∃ q : M.Port,
        M.portEdge q = e ∧ M.portSide q = .bottom ∧
          M.portForm state q = .nonemptyEnd .free ∧
          (M.portAtom q ∈ T p ∨ (T p = ∅ ∧ M.lineOfEdge e = p)) := by
  classical
  simp [udProposition1215ZeroEnds]

/-- **Proposition 12.15(1), the two counting clauses**, printed page 146,
verbatim:

> "after Option 1, we can choose at least `(rho'''/2)` particle lines `p in S`
> such that (a) ... (b) ... (c) consider the set `E0` ... then for at least
> `rho'''/4` chosen particle lines `p`, there exist `e in E0` at an atom in
> `T(p)` or along `p`, such that an initial link exists between `e` and `e'`,
> where `e' != e` either belongs to `E0` or has an atom in some component
> already cut in Option 1."

`S` is the set of particle lines of Definition 12.12(3), `state` the molecule
left by Option 1 when `zetaD` is absent, `Y` the set of Proposition 12.13,
`upperLayer` the thin layer `M~_{zetaU}`, and `alreadyCut` the atoms of the
components already cut in Option 1.  The assignment `p |-> T(p)`, whose
existence is clause (1)(a), is quantified existentially.  Both printed
fractions are recorded: `rho'''/2` bounds the chosen particle lines, and
`rho'''/4` the sub-collection of chosen lines that carry the initial link of
(1)(c).  The initial-link matching of Definition 3.1 is not available in this
import closure, so it enters as the parameter `initialLink`.

SHORTFALL.  `state`, `Y`, `upperLayer` and `alreadyCut` are parameters and
nothing in the predicate ties them to the cutting sequence of Option 1: the
printed identification `M_U \ M~_{zetaU} = Y` of clause (1a) is not expressed.
For EVERY `Y` the assignment `T := fun _ => ∅` satisfies clauses (a) and (b),
by the left disjunct of `udProposition1215OneTree`, so those two clauses carry
no force on their own; the paper permits this ("the case `l1 = 1` is similar,
in which case each `T(p)` will be empty", page 147), so the predicate is
faithful, but the content of (1) sits in the two counting clauses. -/
def udProposition1215OneCount (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed)
    (initialLink : M.Edge → M.Edge → Prop) (S : Finset M.Line)
    (state Y upperLayer alreadyCut : Finset M.Atom) (rhoThird : ℝ) : Prop :=
  ∃ chosen : Finset M.Line, chosen ⊆ S ∧
    rhoThird / 2 ≤ (chosen.card : ℝ) ∧
    ∃ T : M.Line → Finset M.Atom,
      (∀ p ∈ chosen,
        M.udProposition1215OneTree hbond state Y upperLayer (T p) p) ∧
      ∃ linked : Finset M.Line, linked ⊆ chosen ∧
        rhoThird / 4 ≤ (linked.card : ℝ) ∧
        ∀ p ∈ linked, ∃ e : M.Edge, M.udProposition1215EndAt (T p) p e ∧
          M.udProposition1215OneLink initialLink
            (M.udProposition1215ZeroEnds state chosen T) alreadyCut e

/-- The chosen particle lines of Proposition 12.15(1) that carry the initial
link of (1)(c) are among the chosen particle lines themselves, so the two
printed counts are counts of nested sets of particle lines. -/
theorem ud_udProposition1215OneCount_linked_subset (M : RawIncidence)
    {hbond : M.BondOrientationWellFormed}
    {initialLink : M.Edge → M.Edge → Prop} {S : Finset M.Line}
    {state Y upperLayer alreadyCut : Finset M.Atom} {rhoThird : ℝ}
    (h : M.udProposition1215OneCount hbond initialLink S state Y upperLayer
      alreadyCut rhoThird) :
    ∃ chosen linked : Finset M.Line, linked ⊆ chosen ∧ chosen ⊆ S ∧
      rhoThird / 2 ≤ (chosen.card : ℝ) ∧
      rhoThird / 4 ≤ (linked.card : ℝ) := by
  obtain ⟨chosen, hS, hhalf, _, _, linked, hsub, hquarter, _⟩ := h
  exact ⟨chosen, linked, hsub, hS, hhalf, hquarter⟩

/-! ## Proposition 12.15(2): the pieces that Option 2 actually cuts

Both remaining sentences of Proposition 12.15(2) speak of the elementary
molecules that Option 2 produces, so each is read off a recorded execution of
one of the algorithms of Definition 12.1 rather than off an unconstrained
family of atom sets.  An execution is recorded the way `Option1Run` records the
ones inside Definition 12.14: a start configuration, a final configuration
reached along legal steps, and `fin.remaining = ∅` for the printed "cut it into
elementary molecules", which is what makes the execution exhaust its molecule.
A piece is tied to the execution by requiring the execution to factor through
the step that cuts it. -/

/-- **A step of UP occurring inside an execution.**  The execution from `st` to
`fin` factors through the step that carries `st₀` to `st₀'` cutting `A`.

`StepOccursIn` of `Boltzmann.Molecule.Cutting.RunHistory` is the same notion
phrased with the recorded execution relation `UpRun` in place of the plain
reachability `UpReaches`; that module is not in this import closure. -/
def udUpStepOccursIn (M : RawIncidence) (st fin st₀ : UpState M)
    (A : Finset M.Atom) (st₀' : UpState M) : Prop :=
  M.UpReaches st st₀ ∧ M.UpStep st₀ A st₀' ∧ M.UpReaches st₀' fin

/-- **A step of DOWN occurring inside an execution.**  The execution from `st`
to `fin` factors through the step that carries `st₀` to `st₀'` cutting `A`.

This is the same notion as `d122a_DownStepOccursIn` of
`Boltzmann.Molecule.Cutting.Prop122DownOne`, which is in this import closure;
`ud_udDownStepOccursIn_iff_d122a` records that the two agree. -/
def udDownStepOccursIn (M : RawIncidence) (st fin st₀ : DownState M)
    (A : Finset M.Atom) (st₀' : DownState M) : Prop :=
  M.DownReaches st st₀ ∧ M.DownStep st₀ A st₀' ∧ M.DownReaches st₀' fin

/-- The two spellings of "this step occurs in this execution of DOWN" agree:
`udDownStepOccursIn` is `d122a_DownStepOccursIn` under another name. -/
theorem ud_udDownStepOccursIn_iff_d122a (M : RawIncidence)
    (st fin st₀ : DownState M) (A : Finset M.Atom) (st₀' : DownState M) :
    M.udDownStepOccursIn st fin st₀ A st₀' ↔
      M.d122a_DownStepOccursIn st fin st₀ A st₀' :=
  Iff.rfl

/-- An atom that a legal step of UP removes belongs to the piece that the step
cuts off as free. -/
theorem ud_mem_cut_of_upStep (M : RawIncidence) {st : UpState M}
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

/-- **An atom that an execution of UP removes is cut by one of its steps.**
This is what makes `fin.remaining = ∅` say that the execution cuts the whole
molecule into the pieces that its steps produce. -/
theorem ud_exists_upStep_cut (M : RawIncidence) {st fin : UpState M}
    (hrun : M.UpReaches st fin) {a : M.Atom} (hfin : a ∉ fin.remaining) :
    a ∈ st.remaining →
      ∃ (st₀ st₀' : UpState M) (A : Finset M.Atom),
        M.udUpStepOccursIn st fin st₀ A st₀' ∧ a ∈ A := by
  have hrun' : Relation.ReflTransGen M.UpNext st fin := hrun
  clear hrun
  induction hrun' using Relation.ReflTransGen.head_induction_on with
  | refl => intro ha; exact absurd ha hfin
  | @head s c h' hrest ih =>
      intro ha
      by_cases hmem : a ∈ c.remaining
      · obtain ⟨st₀, st₀', A, ⟨hreach, hstep, htail⟩, hA⟩ := ih hmem
        exact ⟨st₀, st₀', A,
          ⟨Relation.ReflTransGen.head h' hreach, hstep, htail⟩, hA⟩
      · obtain ⟨A, hstep⟩ := h'
        exact ⟨s, c, A, ⟨Relation.ReflTransGen.refl, hstep, hrest⟩,
          M.ud_mem_cut_of_upStep hstep ha hmem⟩

/-- **Proposition 12.15(2), first sentence**, printed page 147, verbatim:

> "If `zetaD` exists, then after Option 2, `M` is cut into elementary molecules
> with `#{33B} = #{44} = 0`."

The predicate is about one execution of UP: `st` is the configuration it starts
from, `fin` the configuration it ends in, and `fin.remaining = ∅` is the printed
"cut into elementary molecules" — every atom of `st.remaining` is then cut by
one of the steps, which is `ud_udOption2NoThirtyThreeBFortyFour_cut`.  Every
nonempty piece that the execution cuts is required to be elementary in the
sense of Definition 8.11 and to be neither a `{33B}` nor a `{44}` molecule.

SHORTFALL.  Option 2 cuts `M~_{>zetaU}` and, at the end of Option 2(ii),
`M~_{zetaU} u M~_{(zetaD:zetaU)}` using UP, but it cuts
`M~_{<zetaD} u (M~_{zetaD}\V)` and each component of `V` using DOWN.  This
predicate covers only the parts cut with UP; the parts cut with DOWN are
`udOption2NoThirtyThreeBFortyFourDown`.  In both, `st` and `fin` are the
caller's choice and nothing here ties them to the executions that Option 2
performs. -/
def udOption2NoThirtyThreeBFortyFour (M : RawIncidence)
    (st fin : UpState M) : Prop :=
  M.UpReaches st fin ∧ fin.remaining = ∅ ∧
    ∀ (st₀ st₀' : UpState M) (A : Finset M.Atom),
      M.udUpStepOccursIn st fin st₀ A st₀' → A.Nonempty →
        M.PieceIsElementary st₀.remaining A ∧
          ¬ M.PieceIsThirtyThreeB st₀.remaining A ∧
            ¬ M.PieceIsFortyFour st₀.remaining A

/-- **"`M` is cut into elementary molecules"** for the execution of UP recorded
by `udOption2NoThirtyThreeBFortyFour`: every atom the execution starts from is
cut by one of its steps, inside a piece that is elementary and is neither a
`{33B}` nor a `{44}` molecule. -/
theorem ud_udOption2NoThirtyThreeBFortyFour_cut (M : RawIncidence)
    {st fin : UpState M} (h : M.udOption2NoThirtyThreeBFortyFour st fin)
    {a : M.Atom} (ha : a ∈ st.remaining) :
    ∃ (st₀ st₀' : UpState M) (A : Finset M.Atom),
      M.udUpStepOccursIn st fin st₀ A st₀' ∧ a ∈ A ∧
        M.PieceIsElementary st₀.remaining A ∧
          ¬ M.PieceIsThirtyThreeB st₀.remaining A ∧
            ¬ M.PieceIsFortyFour st₀.remaining A := by
  obtain ⟨hrun, hfin, hpieces⟩ := h
  obtain ⟨st₀, st₀', A, hocc, hA⟩ :=
    M.ud_exists_upStep_cut hrun (a := a)
      (by rw [hfin]; exact Finset.notMem_empty a) ha
  exact ⟨st₀, st₀', A, hocc, hA, hpieces st₀ st₀' A hocc ⟨a, hA⟩⟩

/-- An atom that a legal step of DOWN removes belongs to the piece that the
step cuts off. -/
theorem ud_mem_cut_of_downStep (M : RawIncidence) {st : DownState M}
    {A : Finset M.Atom} {st' : DownState M} (hstep : M.DownStep st A st')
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

/-- **An atom that an execution of DOWN removes is cut by one of its steps.**
This is what makes `fin.remaining = ∅` say that the execution cuts the whole
molecule into the pieces that its steps produce. -/
theorem ud_exists_downStep_cut (M : RawIncidence) {st fin : DownState M}
    (hrun : M.DownReaches st fin) {a : M.Atom} (hfin : a ∉ fin.remaining) :
    a ∈ st.remaining →
      ∃ (st₀ st₀' : DownState M) (A : Finset M.Atom),
        M.udDownStepOccursIn st fin st₀ A st₀' ∧ a ∈ A := by
  have hrun' : Relation.ReflTransGen M.DownNext st fin := hrun
  clear hrun
  induction hrun' using Relation.ReflTransGen.head_induction_on with
  | refl => intro ha; exact absurd ha hfin
  | @head s c h' hrest ih =>
      intro ha
      by_cases hmem : a ∈ c.remaining
      · obtain ⟨st₀, st₀', A, ⟨hreach, hstep, htail⟩, hA⟩ := ih hmem
        exact ⟨st₀, st₀', A,
          ⟨Relation.ReflTransGen.head h' hreach, hstep, htail⟩, hA⟩
      · obtain ⟨A, hstep⟩ := h'
        exact ⟨s, c, A, ⟨Relation.ReflTransGen.refl, hstep, hrest⟩,
          M.ud_mem_cut_of_downStep hstep ha hmem⟩

/-- **Proposition 12.15(2), first sentence, for the parts cut with DOWN**,
printed page 147, verbatim:

> "If `zetaD` exists, then after Option 2, `M` is cut into elementary molecules
> with `#{33B} = #{44} = 0`."

This is the dual of `udOption2NoThirtyThreeBFortyFour`, read off one execution
of DOWN, because Option 2 cuts `M~_{<zetaD} u (M~_{zetaD}\V)` and each
component of `V` with DOWN.  `ud_downRun_option2NoThirtyThreeBFortyFour`
proves it from Proposition 12.2(1) for DOWN.

SHORTFALL.  As in the UP half, `st` and `fin` are the caller's choice, and the
printed `#{33B} = #{44} = 0` is a count over the whole cutting sequence, while
this says that no step of the recorded execution cuts such a piece. -/
def udOption2NoThirtyThreeBFortyFourDown (M : RawIncidence)
    (st fin : DownState M) : Prop :=
  M.DownReaches st fin ∧ fin.remaining = ∅ ∧
    ∀ (st₀ st₀' : DownState M) (A : Finset M.Atom),
      M.udDownStepOccursIn st fin st₀ A st₀' → A.Nonempty →
        M.PieceIsElementary st₀.remaining A ∧
          ¬ M.PieceIsThirtyThreeB st₀.remaining A ∧
            ¬ M.PieceIsFortyFour st₀.remaining A

/-- **"`M` is cut into elementary molecules"** for the execution of DOWN
recorded by `udOption2NoThirtyThreeBFortyFourDown`: every atom the execution
starts from is cut by one of its steps, inside a piece that is elementary and
is neither a `{33B}` nor a `{44}` molecule. -/
theorem ud_udOption2NoThirtyThreeBFortyFourDown_cut (M : RawIncidence)
    {st fin : DownState M}
    (h : M.udOption2NoThirtyThreeBFortyFourDown st fin)
    {a : M.Atom} (ha : a ∈ st.remaining) :
    ∃ (st₀ st₀' : DownState M) (A : Finset M.Atom),
      M.udDownStepOccursIn st fin st₀ A st₀' ∧ a ∈ A ∧
        M.PieceIsElementary st₀.remaining A ∧
          ¬ M.PieceIsThirtyThreeB st₀.remaining A ∧
            ¬ M.PieceIsFortyFour st₀.remaining A := by
  obtain ⟨hrun, hfin, hpieces⟩ := h
  obtain ⟨st₀, st₀', A, hocc, hA⟩ :=
    M.ud_exists_downStep_cut hrun (a := a)
      (by rw [hfin]; exact Finset.notMem_empty a) ha
  exact ⟨st₀, st₀', A, hocc, hA, hpieces st₀ st₀' A hocc ⟨a, hA⟩⟩

/-- **Proposition 12.2(1) for DOWN discharges the DOWN half of Proposition
12.15(2)'s first sentence.**  Every nonempty piece that a legal execution of
DOWN cuts off, starting from a configuration that carries the structural
invariant and the property (MONO) of Definition 12.1, is elementary and is
neither a `{33B}` nor a `{44}` molecule.  At a starting configuration with
empty focus and anchor, (MONO) unfolds to Definition 12.1's printed input
hypothesis that the molecule carries no C-bottom fixed end. -/
theorem ud_downRun_option2NoThirtyThreeBFortyFour (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    {st fin : DownState M} (hinv : M.DownInvariant st)
    (hmono : M.MonoDownProperty st) (hreach : M.DownReaches st fin)
    (hfin : fin.remaining = ∅) :
    M.udOption2NoThirtyThreeBFortyFourDown st fin := by
  refine ⟨hreach, hfin, ?_⟩
  rintro st₀ st₀' A ⟨hpre, hs, -⟩ hne
  obtain ⟨hinv₀, hmono₀⟩ := M.monoDownProperty_downReaches hpath hacyclic hreg
    htop hbottom hpre hinv hmono
  exact ⟨M.d122a_downStep_pieceIsElementary hpath hacyclic hreg htop hbottom
      h104 hs hinv₀ hmono₀ hne,
    M.d122a_downStep_not_pieceIsThirtyThreeB hpath hacyclic hreg htop hbottom
      h104 hs hinv₀ hmono₀ hne,
    M.d122a_downStep_not_pieceIsFortyFour hpath hacyclic hreg htop hbottom
      h104 hs hinv₀ hmono₀ hne⟩

/-- **The hypotheses of `ud_downRun_option2NoThirtyThreeBFortyFour` are met by
a real execution.**  On a molecule with no C-bottom fixed end, which is
Definition 12.1's printed input condition for DOWN, the algorithm has a
complete execution from the initial configuration, and that execution cuts no
`{33B}` and no `{44}` piece.  This is the whole-molecule instance; Option 2
runs DOWN on `M~_{<zetaD} u (M~_{zetaD}\V)` and on the components of `V`
instead (gap 2). -/
theorem ud_exists_downRun_option2NoThirtyThreeBFortyFour (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hcBottom : M.NoCBottomFixedEnd) :
    ∃ fin : DownState M,
      M.udOption2NoThirtyThreeBFortyFourDown (M.initialDownState) fin := by
  obtain ⟨fin, hreach, hfin, -⟩ :=
    M.d122a_proposition122Down_one hpath hacyclic hreg htop hbottom h104
      hcBottom
  refine ⟨fin, M.ud_downRun_option2NoThirtyThreeBFortyFour hpath hacyclic hreg
    htop hbottom h104 ?_ (M.monoDownProperty_initialDownState hcBottom) hreach
    hfin⟩
  exact ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
    fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩

/-- **Proposition 12.15(2), last sentence**, printed page 147, verbatim:

> "Moreover, each atom in `V` belongs to a `{3}` or `{4}` molecule."

and, for the reason, printed page 147 again:

> "Each atom in `V` belongs to a `{3}` or `{4}` molecule, simply because
> `V ⊆ M~_{zetaD}` which is a forest, and each component of `V` cut as fixed
> will have exactly one deg 3 atom, so there will not be any `{2}` or `{33}`
> molecule by Proposition 12.2 (1)."

Option 2(ii) cuts each component of `V` into elementary molecules using DOWN,
so the sentence is about the pieces one execution of DOWN actually produces:
`st` is the configuration it starts from, `fin` the configuration it ends in,
the execution is complete (`fin.remaining = ∅`), `V` is part of what it starts
from, and each atom of `V` is cut by a step of THAT execution inside a piece
that is a `{3}` or a `{4}` molecule.

SHORTFALL.  Nothing here forces `st` to be a component of the set `V` of
`definition1214LayerV`, nor the execution to be the one Option 2(ii) performs;
the caller chooses them. -/
def udOption2AtomIsThreeOrFour (M : RawIncidence) (V : Finset M.Atom)
    (st fin : DownState M) : Prop :=
  V ⊆ st.remaining ∧ M.DownReaches st fin ∧ fin.remaining = ∅ ∧
    ∀ a ∈ V, ∃ (st₀ st₀' : DownState M) (A : Finset M.Atom),
      M.udDownStepOccursIn st fin st₀ A st₀' ∧ a ∈ A ∧
        (M.PieceIsThree st₀.remaining A ∨ M.PieceIsFour st₀.remaining A)

/-- **The content of `udOption2AtomIsThreeOrFour`.**  Each atom of `V` is cut
by a step of the recorded execution of DOWN as a one-atom piece, and its degree
in the configuration that step cuts it from is 3 or 4. -/
theorem ud_udOption2AtomIsThreeOrFour_singleton (M : RawIncidence)
    {V : Finset M.Atom} {st fin : DownState M}
    (h : M.udOption2AtomIsThreeOrFour V st fin) {a : M.Atom} (ha : a ∈ V) :
    ∃ st₀ st₀' : DownState M, M.udDownStepOccursIn st fin st₀ {a} st₀' ∧
      (M.pieceDegree st₀.remaining {a} a = 3 ∨
        M.pieceDegree st₀.remaining {a} a = 4) := by
  obtain ⟨-, -, -, hV⟩ := h
  obtain ⟨st₀, st₀', A, hocc, hmem, hshape⟩ := hV a ha
  rcases hshape with ⟨n, hA, hdeg⟩ | ⟨n, hA, hdeg⟩
  · have han : a = n := Finset.mem_singleton.mp (hA ▸ hmem)
    subst han
    subst hA
    exact ⟨st₀, st₀', hocc, Or.inl hdeg⟩
  · have han : a = n := Finset.mem_singleton.mp (hA ▸ hmem)
    subst han
    subst hA
    exact ⟨st₀, st₀', hocc, Or.inr hdeg⟩

/-! ## A UD molecule exists

Everything below constructs one inhabitant of `UDMolecule`, so that its ten
fields — the two atom sets, their disjointness, and the seven clauses of
Proposition 12.15(3a) — are proved simultaneously satisfiable rather than
assumed.  The witness is a one-atom molecule with no bond and an empty `M_D`,
so it says nothing about the quantitative clauses of (3b) and (3c) (gap 11).
The two general lemmas about the empty atom set are used for its empty
`M_D`. -/

/-- The empty atom set has no bond components. -/
theorem ud_bondComponentNumber_empty (M : RawIncidence) :
    M.bondComponentNumber (∅ : Finset M.Atom) = 0 := by
  classical
  unfold bondComponentNumber
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun q => ?_⟩
  refine Quotient.inductionOn q ?_
  intro a
  exact Finset.notMem_empty _ a.2

/-- The empty atom set contains no bond. -/
theorem ud_bondNumberWithin_empty (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) :
    M.bondNumberWithin hbond (∅ : Finset M.Atom) = 0 := by
  classical
  unfold bondNumberWithin
  rw [Finset.card_eq_zero]
  ext e
  simp [mem_bondsWithin]

/-- The empty atom set is a forest. -/
theorem ud_isForestIn_empty (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) :
    M.IsForestIn hbond (∅ : Finset M.Atom) := by
  unfold IsForestIn recollisionNumber
  rw [M.ud_bondNumberWithin_empty hbond, M.ud_bondComponentNumber_empty,
    Finset.card_empty]
  norm_num

/-- Finite incidence data with one collision atom carrying four free ends, two
at the bottom and two at the top as Definition 3.1(5a) prescribes, distributed
over two particle lines.  There is no bond, so the atom has degree 4. -/
def udExampleIncidence : RawIncidence where
  atomCount := 1
  edgeCount := 4
  portCount := 4
  lineCount := 2
  linkCount := 0
  atomKind := fun _ => .C
  edgeForm := fun _ => .nonemptyEnd .free
  portEdge := fun p => ⟨p.val⟩
  portAtom := fun _ => ⟨⟨0, by omega⟩⟩
  portSide := fun p => if p.val.val < 2 then .bottom else .top
  lineOfEdge := fun e => ⟨⟨e.val.val % 2, by omega⟩⟩

/-- Every edge of the example carries a free nonempty end. -/
theorem udExample_edgeForm (e : udExampleIncidence.Edge) :
    udExampleIncidence.edgeForm e = .nonemptyEnd .free := rfl

/-- The example has no bond. -/
instance udExampleIsEmptyBondEdge : IsEmpty udExampleIncidence.BondEdge :=
  ⟨fun e => EdgeForm.noConfusion ((udExample_edgeForm e.1).symm.trans e.2)⟩

/-- The bond orientation certificate of the example holds vacuously. -/
theorem udExample_bondOrientation :
    udExampleIncidence.BondOrientationWellFormed := by
  refine ⟨fun edge h => ?_, fun edge h => ?_⟩ <;>
    exact EdgeForm.noConfusion ((udExample_edgeForm edge).symm.trans h)

/-- The example has exactly one atom. -/
theorem udExample_atom_eq (a b : udExampleIncidence.Atom) : a = b := by
  cases a with
  | mk av =>
    cases b with
    | mk bv =>
      have h₁ : av.val < 1 := av.isLt
      have h₂ : bv.val < 1 := bv.isLt
      simp only [Identity.mk.injEq]
      exact Fin.val_injective (by omega)

/-- The unique atom of the example. -/
def udExampleAtom : udExampleIncidence.Atom := ⟨⟨0, Nat.zero_lt_one⟩⟩

/-- No bond of the example lies inside any atom set. -/
theorem udExample_bondNumberWithin (A : Finset udExampleIncidence.Atom) :
    udExampleIncidence.bondNumberWithin udExample_bondOrientation A = 0 := by
  classical
  have hempty :
      udExampleIncidence.bondsWithin udExample_bondOrientation A = ∅ := by
    ext e
    exact isEmptyElim e
  unfold bondNumberWithin
  rw [hempty, Finset.card_empty]

/-- The example has exactly one bond component. -/
theorem udExample_bondComponentNumber_univ :
    udExampleIncidence.bondComponentNumber Finset.univ = 1 := by
  classical
  unfold bondComponentNumber
  rw [Fintype.card_eq_one_iff]
  refine ⟨Quotient.mk (udExampleIncidence.bondComponentSetoid Finset.univ)
    ⟨udExampleAtom, Finset.mem_univ _⟩, ?_⟩
  intro q
  refine Quotient.inductionOn q ?_
  intro a
  exact congrArg _ (Subtype.ext (udExample_atom_eq _ _))

/-- The example is a forest: one atom, no bond, one component. -/
theorem udExample_isForestIn_univ :
    udExampleIncidence.IsForestIn udExample_bondOrientation Finset.univ := by
  unfold IsForestIn recollisionNumber
  rw [udExample_bondNumberWithin, udExample_bondComponentNumber_univ,
    Finset.card_univ]
  have hcard : Fintype.card udExampleIncidence.Atom = 1 := Identity.card
  rw [hcard]
  norm_num

/-- No port of the example ever carries a fixed end. -/
theorem udExample_portForm_ne_fixed (p : udExampleIncidence.Port) :
    udExampleIncidence.portForm Finset.univ p ≠ .nonemptyEnd .fixed := by
  rw [portForm_univ, udExample_edgeForm]
  exact fun h => EndStatus.noConfusion (EdgeForm.nonemptyEnd.inj h)

/-- The unique atom of the example has degree 4. -/
theorem udExample_degreeIn (a : udExampleIncidence.Atom) :
    udExampleIncidence.degreeIn Finset.univ a = 4 := by
  classical
  have hports : udExampleIncidence.nonFixedPortsIn Finset.univ a
      = Finset.univ := by
    ext p
    simp only [Finset.mem_univ, iff_true]
    rw [mem_nonFixedPortsIn]
    exact ⟨udExample_atom_eq _ _, udExample_portForm_ne_fixed p⟩
  unfold degreeIn
  rw [hports, Finset.card_univ]
  exact Identity.card

/-- **A UD molecule.**  `M_U` is the whole one-atom molecule and `M_D` is
empty.  All ten fields are discharged, the seven clauses of Proposition
12.15(3a) among them, so the structure `UDMolecule` is consistent.  Having no
bond and an empty `M_D`, this witness carries no UD connection, no deg 3 atom
and no component of `M_D`, so it does not show the quantitative clauses of
(3b) and (3c) non-vacuously satisfiable (gap 11). -/
def udExampleUD :
    udExampleIncidence.UDMolecule udExample_bondOrientation where
  up := Finset.univ
  down := ∅
  disjoint := Finset.disjoint_empty_right _
  upForest := udExample_isForestIn_univ
  downForest := udExampleIncidence.ud_isForestIn_empty _
  upNoDegreeTwo := by
    intro a _
    rw [Finset.union_empty, udExample_degreeIn]
    omega
  downNoDegreeTwo := by
    intro a ha
    exact absurd ha (Finset.notMem_empty a)
  downNotParentOfUp := by
    intro d hd
    exact absurd hd (Finset.notMem_empty d)
  upNoCTopFixedEnd := by
    intro p _ _ _
    rw [Finset.union_empty]
    exact udExample_portForm_ne_fixed p
  downNoCBottomFixedEnd := by
    intro p hp
    exact absurd hp (Finset.notMem_empty _)

/-- The cut state of the constructed UD molecule is the whole atom set. -/
theorem udExample_carrier : udExampleUD.carrier = Finset.univ :=
  Finset.union_empty _

/-- The constructed UD molecule has a nonempty `M_U`, so the inhabitant is not
the empty one. -/
theorem udExample_up_nonempty : (udExampleUD.up).Nonempty :=
  ⟨udExampleAtom, Finset.mem_univ _⟩

/-- Every component of the constructed `M_U` is full in the sense of
Proposition 12.15(3b). -/
theorem udExample_isFullUpComponent
    (c : udExampleIncidence.BondComponent udExampleUD.up) :
    udExampleUD.IsFullUpComponent c := by
  intro a _
  rw [udExample_carrier, udExample_degreeIn]

end RawIncidence

end Boltzmann.Molecule
