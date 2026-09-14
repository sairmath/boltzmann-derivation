# Section 12 cutting reduction: status

Locked source: arXiv:2408.07818v3 (Deng-Hani-Ma), SHA256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

Main integrates only the independently reviewed five-commit prefix of branch
`claude/section12-ud-reduction`, through commit `75af9a0`. Later commits on that
branch are not part of this status or the production tree because their
Section 12 models retain unresolved source-fidelity defects. Every integrated
batch passed, before its commit, a strict
`--trust=0 -DwarningAsError=true -DautoImplicit=false`
compilation of each new module, registration of every new public declaration in
`scripts/AxiomAudit.lean` and `blueprint/lean_decls`, and the full ten-gate
`scripts/verify.sh`. No `sorry`, no project axiom: the axiom audit reports only
`propext`, `Classical.choice` and `Quot.sound`.

## What is proved

All new code lives under `Boltzmann/Molecule/Cutting/` in namespace
`Boltzmann.Molecule.RawIncidence`.

### Section 8.1 foundations

| Paper item | Module | Principal declarations |
| --- | --- | --- |
| Definition 8.1(2), degree | `Cutting/Degree.lean` | `degree`, `degree_le_four`, `forall_degree_eq_four_iff_isFull` |
| Definition 8.2, regular molecules | `Cutting/Regular.lean` | `SimplePairAt`, `IsRegular`, `isRegular_of_isFull` |
| Definition 8.4, ov-notions | `Cutting/OvNotions.lean` | `OvParent`, `OvAdjacent`, `OvConnected`, `ovComponents`, `ovDistance` |
| Ordered ov-segment atoms | `Cutting/SegmentOrder.lean` | `OvSegment.atomsLowToHigh`, `OvSegment.cutAtomsHighToLow` |
| Definition 8.3, cutting | `Cutting/Cut.lean` | `segmentAtoms`, `SegmentIntact`, `portForm`, `degreeIn`, `SeesAtom`, `piecePortForm`, `pieceDegree` |
| Remark 8.7, Remark 8.6(2), degree law | `Cutting/CutEffect.lean` | `segmentAtoms_subset_singleton_of_fixed`, `portForm_fixed_mono`, `degreeIn_add_card_newlyFixedPortsAt`, `exists_cut_atom_of_mem_newlyFixedPortsAt` |
| Lemma 8.5, cutting-as-fixed/free halves; O-deletion remains open | `Cutting/CutRegular.lean` | `isRegularIn`, `isRegularInPiece` |
| Linearity of a maximal ov-segment | `Cutting/SegmentLinear.lean` | `serialAt_unique_of_same_line`, `reflTransGen_oSerialNext_total`, `not_both_sides_on_segment_of_cAtom` |
| Remark 8.6(2), directed | `Cutting/CutDirection.lean` | `seesAtom_of_cAtom_bottom`, `seesAtom_of_cAtom_top`, `OvParentIn` |
| Proposition 10.4(2) consequences | `Cutting/CutSingle.lean` | `NoTwoOvSegments`, `card_newlyFixedPortsAt_erase_le_one`, `degreeIn_erase_bounds` |
| Definition 8.11 | `Cutting/Elementary.lean` | `PieceIsTwoAt`, `PieceIsTwo`, `PieceIsThree`, `PieceIsFour`, `PieceIsThirtyThree`, `PieceIsThirtyThreeA`, `PieceIsThirtyThreeB`, `PieceIsFortyFour`, `PieceIsElementary` |

Cutting is represented by the surviving atom set together with the induced port
decoration. Every atom, port, local side and particle line of the molecule is
preserved verbatim; only the edge form that a port carries changes. The
faithfulness of that reading rests on two proved facts: a destroyed maximal
ov-segment can never be affected again, so a segment is intact exactly when all
of its atoms survive; and every atom of a destroyed segment loses exactly one
unit of degree, on the side that Definition 8.3(2b) prescribes.

### Definition 12.1 and Proposition 12.2

| Paper item | Module | Principal declarations |
| --- | --- | --- |
| Atom anatomy, Remark 8.7(i) | `Cutting/AtomPorts.lean` | `degreeIn_add_card_fixedPortsIn`, `serialPartner`, `serialPartner_unique`, `serialPartner_fixed_of_degreeIn_two` |
| Ov-parent refines the parent order | `Cutting/OvOrder.lean` | `precedes_of_ovParent`, `mem_descendantsIn_of_precedes` |
| Remark 8.7(ii) | `Cutting/DegThree.lean` | `livePortIn_unique_on_side`, `mem_segmentAtoms_of_two_ovParentIn`, `mem_segmentAtoms_of_two_ovChildIn` |
| Definition 12.1, UP | `Cutting/Up.lean` | `UpState`, `UpStep`, `UpInvariant`, `upMeasure`, `exists_upStep`, `exists_terminal_upRun`, `exists_terminal_upRun_initial` |
| Proposition 12.2(1), (MONO) | `Cutting/Mono.lean` | `MonoProperty`, `two_le_degreeIn_of_monoProperty`, `monoProperty_step`, `monoProperty_upReaches`, `monoProperty_of_upReaches_initial` |
| Shape of a cut piece | `Cutting/PieceShape.lean` | `pieceDegree_eq_degreeIn`, `pieceIsTwoAt_of_degreeIn_two`, `pieceShape_singleton`, `pieceShape_pair` |
| Proposition 12.2(1) | `Cutting/Prop122.lean` | `upStep_pieceShape`, `upStep_pieceIsElementary`, `upStep_not_pieceIsFortyFour`, `upStep_not_pieceIsThirtyThreeB` |
| Proposition 12.2(2) | `Cutting/FourCount.lean` | `UpTrace`, `remaining_eq_univ_of_pieceIsFour`, `upTrace_count_le_one`, `isFull_of_pieceIsFour`, `upTrace_count_eq_one_of_isFull` |

UP is formalized as a nondeterministic legal-step relation on configurations,
exactly as Definition 12.1 writes it: "a lowest atom" and "a highest remaining
atom" are choices, not functions. Termination is proved, not assumed:
`upMeasure` strictly decreases at every legal step, `exists_upStep` shows no
configuration with atoms left is stuck, and `exists_terminal_upRun_initial`
constructs a legal execution that cuts the whole molecule.

Proposition 12.2(1) is proved in full. `monoProperty_step` carries (MONO)
through each of the five legal steps, and `upStep_pieceShape` shows every
nonempty cut set is a `{2}`, `{3}`, `{4}` or `{33A}` molecule, so
`#{33B} = #{44} = 0`.

Proposition 12.2(2) is proved in full for ov-connected molecules, which is the
hypothesis the paper states ("We may assume `M` is connected"). `UpTrace`
records an execution together with the number of `{4}` molecules it produces;
`upTrace_count_le_one` bounds that number by one, `isFull_of_pieceIsFour` gives
the forward implication, and `upTrace_count_eq_one_of_isFull` gives the reverse
one for complete executions.

## Remaining gaps

1. **Lemma 8.5, O-deletion half.** The two cutting halves are proved, but the
   separate claim that regularity is preserved after deleting an O-atom is not.
2. **Proposition 12.2(3).** Needs the counting invariant `#bo/fr - 3|M|` of
   identity (12.1) along a run, together with the tree and cycle input.
3. **Proposition 12.2(4).** Needs Definition 9.4 (good, normal and bad
   molecules) and Definition 8.9 splitting, neither of which is formalized
   here.
4. **Deliverables C2, C3, C4 of the handoff.** Section 11.6 and Proposition
   11.24 support, Lemmas 12.6 and 12.7, Definition 12.8 with Proposition 12.9,
   Propositions 12.10, 12.3, 12.5, 12.11, the layer selection of Definition
   12.12 with Proposition 12.13, Definition 12.14 with Proposition 12.15 and
   inequalities (12.23) to (12.25), and Definition 12.16 with Proposition 12.17
   are all untouched.
5. **Definitions 8.9, 8.10, 8.12, 8.16.** Splitting, operation sequences,
   variable transformation and the ordering of components after cutting are not
   formalized. They are needed for Proposition 12.2(4) and for Section 13.
6. **Proposition 10.4(2)** is carried as the named hypothesis
   `NoTwoOvSegments` rather than derived; it belongs to Section 10.

## Verification recipe

```
lake env lean --trust=0 -DwarningAsError=true -DautoImplicit=false <file>
python3 scripts/generate_imports.py
git add -A
./scripts/verify.sh
```
